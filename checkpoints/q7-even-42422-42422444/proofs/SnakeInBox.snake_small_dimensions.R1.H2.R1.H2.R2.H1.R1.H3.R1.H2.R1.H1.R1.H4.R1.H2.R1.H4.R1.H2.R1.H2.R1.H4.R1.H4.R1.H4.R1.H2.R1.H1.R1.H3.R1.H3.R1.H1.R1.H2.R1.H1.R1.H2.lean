import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s27116 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 7379472334386467536924) (lf 1138821) (lf 1138821)) (node (lf 26941055131661) (lf 10805493876) (lf 26941055131661) (lf 26941055131661)) (node (lf 1522266157846528083) (lf 7748308132271480815636) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 15973728446) (lf 7453376411968333201450) (lf 15973728446) (lf 15973728446))) (node (node (lf 43433863553039) (lf 7822338317239982850094) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819292311) (lf 7453376393276635529224) (lf 12819292311) (lf 12819292311)) (node (lf 104576584825608357357961242) (lf 6125057705276382412822) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3506491) (lf 945864781184254022) (lf 3506491) (lf 3506491))) (node (node (lf 119307280507017) (lf 765700456868823054) (lf 119307280507017) (lf 119307280507017)) (node (lf 466977) (lf 1125990074983677964) (lf 466977) (lf 466977)) (node (lf 15638241477) (lf 1125982378402955286) (lf 15638241477) (lf 15638241477)) (lf 3219847)) (node (node (lf 1319065) (lf 90167738400801) (lf 1319065) (lf 1319065)) (node (lf 128106595131529) (lf 6125012664882062114830) (lf 128106595131529) (lf 128106595131529)) (node (lf 1648379043718479918) (lf 891802894092255268) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 7379481334988652527632))) (node (node (node (lf 319503) (lf 756691607138664478) (lf 319503) (lf 319503)) (node (lf 25841409253391) (lf 5682236760618164142088) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311307530437) (lf 6272640663966070390804) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293453) (lf 8781596028473365381162) (lf 3293453) (lf 3293453))) (node (node (lf 927837191354310794) (lf 725162012505718792) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416524441) (lf 945830696458010632) (lf 12416524441) (lf 12416524441)) (node (lf 8191345281055680184474) (lf 9224119716864478986262) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3539273) (lf 9224317903835385970762) (lf 3539273) (lf 3539273))) (node (node (lf 102815008792731) (lf 891794094777704468) (lf 102815008792731) (lf 102815008792731)) (node (lf 1459212463857270853) (lf 945863679390810124) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 62129453998121) (lf 7305793443383040573466) (lf 62129453998121) (lf 62129453998121)) (lf 900827138461597726)) (node (node (lf 1026919682362613892) (lf 882798996258062378) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8634004080183119200394) (lf 738668411999256590) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856946281) (lf 1125990074984333348) (lf 62129856946281) (lf 62129856946281)) (lf 6862891440528599253016))) (node (node (node (lf 110510650499205) (lf 7822257243650597011486) (lf 110510650499205) (lf 110510650499205)) (node (lf 1071961176664260774) (lf 8559964864919107715080) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426781003799) (lf 7453367392674450538516) (lf 65426781003799) (lf 65426781003799)) (node (lf 3162395) (lf 7453376426261984362564) (lf 3162395) (lf 3162395))) (node (node (lf 117108525703317) (lf 1125988426656464904) (lf 117108525703317) (lf 117108525703317)) (node (lf 12550758555) (lf 891790796242665484) (lf 12550758555) (lf 12550758555)) (node (lf 6375989279) (lf 882787998121885718) (lf 6375989279) (lf 6375989279)) (node (lf 3473755) (lf 1044950570190569554) (lf 3473755) (lf 3473755))) (node (node (lf 33537051025421) (lf 909815645481811990) (lf 33537051025421) (lf 33537051025421)) (node (lf 47834058006599) (lf 111058593857548) (lf 47834058006599) (lf 47834058006599)) (node (lf 9150666052578913616040) (lf 1044919783730774042) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 8043465042451602014224)) (node (node (lf 57727112224777) (lf 1062957275004371012) (lf 57727112224777) (lf 57727112224777)) (node (lf 129756131049668) (lf 7305793436785970806798) (lf 129756131049668) (lf 129756131049668)) (node (lf 8389599349) (lf 9224254833649393369126) (lf 8389599349) (lf 8389599349)) (lf 7822131139562495524888))) (node (node (node (lf 13624369291) (lf 927833890537193512) (lf 13624369291) (lf 13624369291)) (node (lf 64324987297813) (lf 8707610875103090622472) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384981) (lf 945837293393559572) (lf 14564384981) (lf 14564384981)) (node (lf 3162407) (lf 1062957271984472132) (lf 3162407) (lf 3162407))) (node (node (lf 3691192343) (lf 111061479538700) (lf 3691192343) (lf 3691192343)) (node (lf 12684992669) (lf 1044917583901540364) (lf 12684992669) (lf 12684992669)) (node (lf 106390194915959185433296928) (lf 8707809041183276679190) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309933) (lf 1071986461606002796) (lf 3309933) (lf 3309933))) (node (node (lf 87421577519247) (lf 84670314455066) (lf 87421577519247) (lf 87421577519247)) (node (lf 57729259987013) (lf 137447141720076) (lf 57729259987013) (lf 57729259987013)) (node (lf 1639371844329504812) (lf 747687705881919524) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 7600770206279531741200)) (node (node (lf 32438747504683) (lf 1062960573539254346) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532717199) (lf 8707809036785230168078) (lf 131405532717199) (lf 131405532717199)) (node (lf 2056315) (lf 1062940779444273190) (lf 2056315) (lf 2056315)) (lf 7896134288639582126104)))) (node (node (node (node (lf 10000343173) (lf 7600842270470639566876) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 738665108095467528) (lf 59926403915789) (lf 59926403915789)) (node (lf 119860996235458) (lf 675621315885056020) (lf 119860996235458) (lf 119860996235458)) (node (lf 3187075) (lf 8781541985277836836906) (lf 3187075) (lf 3187075))) (node (node (lf 87420906365067) (lf 927837189072076846) (lf 87420906365067) (lf 87420906365067)) (node (lf 3825655861) (lf 891787500795248648) (lf 3825655861) (lf 3825655861)) (node (lf 121510733439131) (lf 8560027923010472411158) (lf 121510733439131) (lf 121510733439131)) (node (lf 3440961) (lf 1062958371496099910) (lf 3440961) (lf 3440961))) (node (node (lf 7969822190145161576596) (lf 945844441963970574) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564857) (lf 1062940778772611084) (lf 1564857) (lf 1564857)) (node (lf 15369543845) (lf 6272640667264605274138) (lf 15369543845) (lf 15369543845)) (lf 3441021)) (node (node (lf 160531650773029) (lf 882796797234806822) (lf 160531650773029) (lf 160531650773029)) (node (lf 1044953874296242312) (lf 7748326143371455447054) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507192058063) (lf 8707809048879858073636) (lf 132507192058063) (lf 132507192058063)) (lf 7527172381168909221904))) (node (node (node (lf 581671) (lf 7600833264370896437278) (lf 581671) (lf 581671)) (node (lf 34637770711055) (lf 639585921662042120) (lf 34637770711055) (lf 34637770711055)) (node (lf 117112149942421) (lf 8560036929110215540756) (lf 117112149942421) (lf 117112149942421)) (node (lf 3440913) (lf 1044928579823796266) (lf 3440913) (lf 3440913))) (node (node (lf 10738606222) (lf 765700456466169864) (lf 10738606222) (lf 10738606222)) (node (lf 33539064422427) (lf 1062924286635638792) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241869853) (lf 7748398205363540017174) (lf 6241869853) (lf 6241869853)) (node (lf 3293515) (lf 1044946172144058442) (lf 3293515) (lf 3293515))) (node (node (lf 120409073885339) (lf 945837291111456788) (lf 120409073885339) (lf 120409073885339)) (node (lf 117111747322053) (lf 1126007667169984524) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621361843598065704) (lf 7748524308352129875994) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 5756068777307456864272)) (node (node (lf 1324087980348211239) (lf 945849385739436065) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 59928551710789) (lf 7453232281387094294542) (lf 59928551710789) (lf 59928551710789)) (node (lf 111225898279994892218925104) (lf 7748398214159633039398) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 7822122132363240767512))) (node (node (node (lf 110511187435657) (lf 8043699237328807100446) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288719405) (lf 675614718815289352) (lf 3288719405) (lf 3288719405)) (node (lf 119311441649815) (lf 7453376399873705295892) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293467) (lf 7748542345840383574084) (lf 3293467) (lf 3293467))) (node (node (lf 117108525670533) (lf 88520752545804) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150619963546) (lf 78073244532748) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 7748524306153106620438) (lf 1827035) (lf 1827035)) (node (lf 3342687) (lf 1071972167820623954) (lf 3342687) (lf 3342687))) (node (node (lf 121506572230805) (lf 88520753332246) (lf 121506572230805) (lf 121506572230805)) (node (lf 118211393167559) (lf 1071972167417741324) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726059) (lf 9224434971037418749978) (lf 15906726059) (lf 15906726059)) (lf 6198808649475800924176)) (node (node (lf 128104447402149) (lf 1126007669787672644) (lf 128104447402149) (lf 128104447402149)) (node (lf 61028197556295) (lf 882783600075374606) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852433461) (lf 891803993469665318) (lf 7852433461) (lf 7852433461)) (lf 9150296712871999160344))) (node (node (node (lf 42333143965709) (lf 8043564137036567134252) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416622741) (lf 7231889363602151653384) (lf 12416622741) (lf 12416622741)) (node (lf 14564368585) (lf 9224434967738883866644) (lf 14564368585) (lf 14564368585)) (node (lf 3522857) (lf 107760059318340) (lf 3522857) (lf 3522857))) (node (node (lf 100615985504407) (lf 130852689133580) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228243487) (lf 82471291109388) (lf 4228243487) (lf 4228243487)) (node (lf 1810649) (lf 8707908120375079010326) (lf 1810649) (lf 1810649)) (node (lf 3285391) (lf 130849803501678) (lf 3285391) (lf 3285391))) (node (node (lf 7010483411371519295630) (lf 747687708901818404) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 57729796874309) (lf 7748299121773691174926) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057823949) (lf 7305676355290286866468) (lf 132507057823949) (lf 132507057823949)) (lf 711647914283483152)) (node (node (lf 163831125229611) (lf 111061479882826) (lf 163831125229611) (lf 163831125229611)) (node (lf 999912930287337614) (lf 9224317870850037137422) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 138004481663163) (lf 91267384901670) (lf 138004481663163) (lf 138004481663163)) (lf 6641539521041959993372)))) (node (node (node (node (lf 13221666949) (lf 9150485866255372320796) (lf 13221666949) (lf 13221666949)) (node (lf 130304812884139) (lf 909801896485683208) (lf 130304812884139) (lf 130304812884139)) (node (lf 46734814781461) (lf 8781343814799604269076) (lf 46734814781461) (lf 46734814781461)) (node (lf 3482023) (lf 7748542331546732412970) (lf 3482023) (lf 3482023))) (node (node (lf 113810124972175) (lf 8043699250522946633782) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639513) (lf 8560199052099731406856) (lf 8120639513) (lf 8120639513)) (node (lf 138003676356819) (lf 9224110709665224228886) (lf 138003676356819) (lf 138003676356819)) (node (lf 3178821) (lf 108859570946118) (lf 3178821) (lf 3178821))) (node (node (lf 32437673631771) (lf 88520216444942) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515681) (lf 1125991174495322124) (lf 1515681) (lf 1515681)) (node (lf 15638257831) (lf 8707610884998695272474) (lf 15638257831) (lf 15638257831)) (lf 878285499884830736)) (node (node (lf 95119098552453) (lf 1044926383820439590) (lf 95119098552453) (lf 95119098552453)) (node (lf 181425459003467) (lf 693632415859687438) (lf 181425459003467) (lf 181425459003467)) (node (lf 132507191861423) (lf 9224317882944665042980) (lf 132507191861423) (lf 132507191861423)) (lf 7822338300747308433424))) (node (node (node (lf 4899086345) (lf 7379481342685233922078) (lf 4899086345) (lf 4899086345)) (node (lf 96218744414351) (lf 7748299118475156291592) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117540287063797563540) (lf 9224119715764967358484) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3178773) (lf 1062942978467528746) (lf 3178773) (lf 3178773))) (node (node (lf 29139004497941) (lf 891787501667663880) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107371) (lf 1125974681821544456) (lf 12685107371) (lf 12685107371)) (node (lf 14832853205) (lf 765694407944257558) (lf 14832853205) (lf 14832853205)) (node (lf 3440975) (lf 1071967769774112842) (lf 3440975) (lf 3440975))) (node (node (lf 120409073868939) (lf 738672804677034006) (lf 120409073868939) (lf 120409073868939)) (node (lf 117111747289221) (lf 1071965570347876364) (lf 117111747289221) (lf 117111747289221)) (node (lf 132506789388457) (lf 9224263834251578359834) (lf 132506789388457) (lf 132506789388457)) (lf 6420151563962208682000)) (node (node (lf 100067236446375) (lf 93466273333281) (lf 100067236446375) (lf 100067236446375)) (node (lf 59928551661581) (lf 747675611388231694) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175186152) (lf 765703204037279782) (lf 16175186152) (lf 16175186152)) (lf 6198817661073102192664))) (node (node (node (lf 900803498022609028) (lf 7379481348182792060968) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7583703057) (lf 693629117324804104) (lf 7583703057) (lf 7583703057)) (node (lf 122609976533143) (lf 891794097865015316) (lf 122609976533143) (lf 122609976533143)) (node (lf 3359007) (lf 9224281871739832057924) (lf 3359007) (lf 3359007))) (node (node (lf 954848893111279748) (lf 91262015512588) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 8389107765) (lf 81371645247500) (lf 8389107765) (lf 8389107765)) (node (lf 14967038111) (lf 7748542320551616135190) (lf 14967038111) (lf 14967038111)) (node (lf 3514795) (lf 1126015363751772242) (lf 3514795) (lf 3514795))) (node (node (lf 990879889489084564) (lf 765700457674129434) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486466157489772093634) (lf 127551134302220) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846250187) (lf 1125984577426194458) (lf 16846250187) (lf 16846250187)) (lf 7822122127965194256400)) (node (node (lf 101716168319113) (lf 1044943976006484038) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028197523471) (lf 8781541969884674048014) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727329169461) (lf 909818392113397798) (lf 68727329169461) (lf 68727329169461)) (lf 6420241640352802766872))) (node (node (node (lf 1207006483456327693) (lf 7600977387255553949740) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 101716973625493) (lf 8707628889501600137224) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564270233) (lf 1125981278891311124) (lf 14564270233) (lf 14564270233)) (node (lf 3309867) (lf 8560199086184591867974) (lf 3309867) (lf 3309867))) (node (node (lf 117658348617879) (lf 137449758998540) (lf 117658348617879) (lf 117658348617879)) (node (lf 1564859) (lf 84670314397708) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 8781713111068560949270) (lf 1892581) (lf 1892581)) (lf 3506545)) (node (node (lf 8191210140627843072142) (lf 891802890870751265) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 119310502125765) (lf 6124994650483552600078) (lf 119310502125765) (lf 119310502125765)) (node (lf 1080994218402152620) (lf 7748515306650433257508) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 7527028265980833103888)) (node (node (lf 102816082649227) (lf 115456506216481) (lf 102816082649227) (lf 102816082649227)) (node (lf 5436465225) (lf 78073245368334) (lf 5436465225) (lf 5436465225)) (node (lf 114852675792889672121417788) (lf 7453367404769078444074) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 7822131141761518780444)))) (node (node (node (node (lf 188425) (lf 9150503880653881835548) (lf 188425) (lf 188425)) (node (lf 129754989961386) (lf 74774575415304) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327672045637) (lf 7305649324896429572116) (lf 64327672045637) (lf 64327672045637)) (node (lf 3178765) (lf 909820591002435626) (lf 3178765) (lf 3178765))) (node (node (lf 783713206245908618) (lf 74769005379592) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16711622839) (lf 8560235080896750436360) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 7453232285785140805654) (lf 120410684874907) (lf 120410684874907)) (node (lf 3342661) (lf 8707809069770579001418) (lf 3342661) (lf 3342661))) (node (node (lf 1270064574955225115) (lf 747686058761961492) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1663171) (lf 1071950177184858124) (lf 1663171) (lf 1663171)) (node (lf 1071984270166769830) (lf 7748398207562563272730) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 878288798956634136)) (node (node (lf 125906229502117) (lf 91270270582822) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410282221707) (lf 7453223274187839537166) (lf 120410282221707) (lf 120410282221707)) (node (lf 131407143362735) (lf 1071946879053185060) (lf 131407143362735) (lf 131407143362735)) (lf 6198808653873847435288))) (node (node (node (lf 40134926016521) (lf 7379517371482252951582) (lf 40134926016521) (lf 40134926016521)) (node (lf 131403384971407) (lf 7231799291609604079624) (lf 131403384971407) (lf 131403384971407)) (node (lf 990910679573102740) (lf 7748398204264028389396) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3293461) (lf 9224443987032766529578) (lf 3293461) (lf 3293461))) (node (node (lf 1243022086335823893) (lf 1062938031873163272) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12819325099) (lf 738668406630367244) (lf 12819325099) (lf 12819325099)) (node (lf 14832803997) (lf 7748515298953851863062) (lf 14832803997) (lf 14832803997)) (node (lf 3424597) (lf 1126010965705277514) (lf 3424597) (lf 3424597))) (node (node (lf 981886983818403978) (lf 765700457405693974) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 8412634141899923931268) (lf 945866977925742604) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150666052579048063144) (lf 8707809043382299934746) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 7526956208386795044880)) (node (node (lf 1384489) (lf 909834887673495620) (lf 1384489) (lf 1384489)) (node (lf 130306960629963) (lf 8707628892800135020558) (lf 130306960629963) (lf 130306960629963)) (node (lf 958547) (lf 7748515307749944885286) (lf 958547) (lf 958547)) (lf 6862900447727854010392))) (node (node (node (lf 10403045515) (lf 8043681228427855724584) (lf 10403045515) (lf 10403045515)) (node (lf 1523892) (lf 738665113598590984) (lf 1523892) (lf 1523892)) (node (lf 999917878962077846) (lf 909808496374530068) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3227941) (lf 945863681672626244) (lf 3227941) (lf 3227941))) (node (node (lf 1237015) (lf 107756703195148) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 882787994900283404) (lf 12685107373) (lf 12685107373)) (node (lf 778273) (lf 909809595886157846) (lf 778273) (lf 778273)) (node (lf 3309929) (lf 127551268618344) (lf 3309929) (lf 3309929))) (node (node (lf 52228882915343) (lf 909815645750247450) (lf 52228882915343) (lf 52228882915343)) (node (lf 1035945575865442498) (lf 130849669234700) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1941613) (lf 7305658340891777351716) (lf 1941613) (lf 1941613)) (lf 6641539514444890226704)) (node (node (lf 1044936279962468516) (lf 108862456643654) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 131405532717255) (lf 909805197839646734) (lf 131405532717255) (lf 131405532717255)) (node (lf 113643749955257345633878072) (lf 945847189132427302) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 7379517368183718068248))) (node (node (node (lf 2080514063) (lf 7822347323339725979692) (lf 2080514063) (lf 2080514063)) (node (lf 65424633159703) (lf 7748515291257270468616) (lf 65424633159703) (lf 65424633159703)) (node (lf 67626072694859) (lf 7748326147769501958166) (lf 67626072694859) (lf 67626072694859)) (node (lf 3457327) (lf 909835984299442246) (lf 3457327) (lf 3457327))) (node (node (lf 13745439023113) (lf 738668406630522894) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819226783) (lf 891802890870751244) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 1071939182471790614) (lf 1892547) (lf 1892547)) (lf 3424633)) (node (node (lf 270361) (lf 945846092506480676) (lf 270361) (lf 270361)) (node (lf 119310502125705) (lf 8781325797102559870990) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080994217999302828) (lf 7748524313849688014884) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 7379472327789397770256)) (node (node (lf 1053937981860438154) (lf 1071984265468428392) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7583965201) (lf 6272568606372032331796) (lf 7583965201) (lf 7583965201)) (node (lf 16779165918) (lf 8781532978078582079530) (lf 16779165918) (lf 16779165918)) (lf 711654511353249820))))) (node (node (node (node (node (lf 1597573) (lf 7527046286976412385308) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 137447141703713) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410953392339) (lf 8559964871516177481748) (lf 120410953392339) (lf 120410953392339)) (node (lf 1056893) (lf 7748524317148222898218) (lf 1056893) (lf 1056893))) (node (node (lf 3154370575) (lf 7896134300734210031662) (lf 3154370575) (lf 3154370575)) (node (lf 12282290327) (lf 7748524298456525225992) (lf 12282290327) (lf 12282290327)) (node (lf 104576584816600607743361050) (lf 7231862349700968775702) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3350935) (lf 945864781318471750) (lf 3350935) (lf 3350935))) (node (node (lf 101715094446217) (lf 882794047180668942) (lf 101715094446217) (lf 101715094446217)) (node (lf 401441) (lf 765703198936973324) (lf 401441) (lf 401441)) (node (lf 15638241445) (lf 7748371185964799000602) (lf 15638241445) (lf 15638241445)) (lf 3375485)) (node (node (lf 1319057) (lf 90170758955044) (lf 1319057) (lf 1319057)) (node (lf 1044953874296258756) (lf 6272586617472006963214) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 201218077605934) (lf 909817292467552292) (lf 201218077605934) (lf 201218077605934)) (lf 7527055287578597376016))) (node (node (node (lf 581647) (lf 6420241643651337650206) (lf 581647) (lf 581647)) (node (lf 61026049810471) (lf 6124958618387998687240) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311307530389) (lf 7231871355800711905300) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326221) (lf 945849388021465130) (lf 3326221) (lf 3326221))) (node (node (lf 1187857) (lf 725164211529007112) (lf 1187857) (lf 1187857)) (node (lf 16711622825) (lf 9224317867551502254088) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029675162) (lf 7231889371298733047830) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162443) (lf 8707908148962381332554) (lf 3162443) (lf 3162443))) (node (node (lf 120407194837147) (lf 891801246838079508) (lf 120407194837147) (lf 120407194837147)) (node (lf 178125984563269) (lf 1062957271447273484) (lf 178125984563269) (lf 178125984563269)) (node (lf 66527500509225) (lf 7748515301152875118618) (lf 66527500509225) (lf 66527500509225)) (lf 918841536971112478)) (node (node (lf 1026919682631049348) (lf 891806195512819754) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8634058123378647646346) (lf 738668412133474318) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856946257) (lf 1125990074984349732) (lf 62129856946257) (lf 62129856946257)) (lf 7379400274593406222360))) (node (node (node (lf 92919001325701) (lf 7600959365160463040542) (lf 92919001325701) (lf 92919001325701)) (node (lf 1071952929991475342) (lf 8707538817509052563464) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426780905495) (lf 8707745989688981749780) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195163) (lf 7748524331441874059332) (lf 3195163) (lf 3195163))) (node (node (lf 117108257235077) (lf 88520215609356) (lf 117108257235077) (lf 117108257235077)) (node (lf 16845856939) (lf 945833992576417804) (lf 16845856939) (lf 16845856939)) (node (lf 12913148743045081579550) (lf 882787998256103446) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162463) (lf 9224416987425234813010) (lf 3162463) (lf 3162463))) (node (node (lf 51129237069837) (lf 1062931982679547926) (lf 51129237069837) (lf 51129237069837)) (node (lf 5302198343) (lf 1126010965704917004) (lf 5302198343) (lf 5302198343)) (node (lf 16040960235) (lf 1044919783864991770) (lf 16040960235) (lf 16040960235)) (lf 9150269686876188377104)) (node (node (lf 89464347826477860678582280) (lf 107759924707361) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 129757137707210) (lf 7748515294555805351950) (lf 129757137707210) (lf 129757137707210)) (node (lf 8121131093) (lf 7748524314949199642662) (lf 8121131093) (lf 8121131093)) (lf 7895918115857467949080))) (node (node (node (lf 13624500363) (lf 9150566937645734903848) (lf 13624500363) (lf 13624500363)) (node (lf 11363716799950966136852) (lf 747672312719130632) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14564384969) (lf 945837293527777300) (lf 14564384969) (lf 14564384969)) (node (lf 3211559) (lf 9224434994127162933316) (lf 3211559) (lf 3211559))) (node (node (lf 3691241495) (lf 115454224113676) (lf 3691241495) (lf 3691241495)) (node (lf 851282596235411612) (lf 1062931982679457804) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1827037) (lf 8781596017478249103382) (lf 1827037) (lf 1827037)) (node (lf 3342701) (lf 129750291873900) (lf 3342701) (lf 3342701))) (node (node (lf 122606218076303) (lf 84671053348890) (lf 122606218076303) (lf 122606218076303)) (node (lf 40136939708425) (lf 5682263785514463297550) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639378441399271468) (lf 747687706016137252) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 7822131135164449013776)) (node (node (lf 1342104577880981547) (lf 1071967772794011722) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 122609439662223) (lf 8781596013080202592270) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389615707) (lf 9224434977634488516646) (lf 8389615707) (lf 8389615707)) (lf 6198817663272125448220)))) (node (node (node (node (lf 11074084997) (lf 7822203199355556839452) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307651620) (lf 747672307484426248) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119861130453186) (lf 9224047658170929299476) (lf 119861130453186) (lf 119861130453186)) (node (lf 3252619) (lf 891806192492920874) (lf 3252619) (lf 3252619))) (node (node (lf 96216999387275) (lf 8855392014166615818286) (lf 96216999387275) (lf 96216999387275)) (node (lf 3825655833) (lf 891787500929466376) (lf 3825655833) (lf 3825655833)) (node (lf 138003542139083) (lf 8707601875600417259542) (lf 138003542139083) (lf 138003542139083)) (node (lf 3473729) (lf 1062958371630317638) (lf 3473729) (lf 3473729))) (node (node (lf 7969822190145161576584) (lf 1044923633766301710) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564833) (lf 1071947978161569804) (lf 1564833) (lf 1564833)) (node (lf 1062977070777794724) (lf 7231871359099246788634) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3473789)) (node (node (lf 160532187643941) (lf 891803996489564198) (lf 160532187643941) (lf 160532187643941)) (node (lf 1663051) (lf 8559982882616152113166) (lf 1663051) (lf 1663051)) (node (lf 132507192058031) (lf 8781596025174830497828) (lf 132507192058031) (lf 132507192058031)) (lf 7600959357463881646096))) (node (node (node (lf 9666409167489918418952) (lf 7822194193255813709854) (lf 9666409167489918418952) (lf 9666409167489918418952)) (node (lf 61026049777679) (lf 639585921796259848) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311307415701) (lf 8781397857995132813332) (lf 119311307415701) (lf 119311307415701)) (node (lf 3457297) (lf 1044928579958013994) (lf 3457297) (lf 3457297))) (node (node (lf 87970662170760) (lf 882794046778015752) (lf 87970662170760) (lf 87970662170760)) (node (lf 34638576050203) (lf 1062924286769856520) (lf 34638576050203) (lf 34638576050203)) (node (lf 8389369941) (lf 8560054944608236683286) (lf 8389369941) (lf 8389369941)) (node (lf 3342667) (lf 8781713139655863271498) (lf 3342667) (lf 3342667))) (node (node (lf 102815008776331) (lf 945844442366623764) (lf 102815008776331) (lf 102815008776331)) (node (lf 125907840344261) (lf 909835981346619404) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789404841) (lf 8707755000186771390490) (lf 132506789404841) (lf 132506789404841)) (lf 5829855753602429288464)) (node (node (lf 100617059377319) (lf 945849391041364010) (lf 100617059377319) (lf 100617059377319)) (node (lf 42336231399437) (lf 7748380186566983991310) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192107241) (lf 8707628905994274553894) (lf 132507192107241) (lf 132507192107241)) (lf 7895909108658213191704))) (node (node (node (lf 110512261177481) (lf 7896134291938117009438) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288719401) (lf 9224047651573859532808) (lf 3288719401) (lf 3288719401)) (node (lf 122609976631495) (lf 7748524305053594992660) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326235) (lf 8560199085085080240196) (lf 3326235) (lf 3326235))) (node (node (lf 117110136348821) (lf 84664610144268) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094124085) (lf 675621309442588684) (lf 4094124085) (lf 4094124085)) (node (lf 14967070879) (lf 891795197376643094) (lf 14967070879) (lf 14967070879)) (node (lf 3375457) (lf 1071972167954841682) (lf 3375457) (lf 3375457))) (node (node (lf 121508719730843) (lf 738678859909857306) (lf 121508719730843) (lf 121508719730843)) (node (lf 127007486189767) (lf 115456506216460) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846282987) (lf 1071941381495046170) (lf 16846282987) (lf 16846282987)) (lf 6420169578360718196752)) (node (node (lf 101716168335497) (lf 909835981346619425) (lf 101716168335497) (lf 101716168335497)) (node (lf 43435743043599) (lf 7748524301755060109326) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867093) (lf 891803993603883046) (lf 68727597867093) (lf 68727597867093)) (lf 711652312329994264))) (node (node (node (lf 42334217707533) (lf 783720901484331052) (lf 42334217707533) (lf 42334217707533)) (node (lf 12685058213) (lf 7305676339897124077576) (lf 12685058213) (lf 12685058213)) (node (lf 16711885013) (lf 1071938082960162836) (lf 16711885013) (lf 16711885013)) (node (lf 3162411) (lf 1126007667170377796) (lf 3162411) (lf 3162411))) (node (node (lf 118209782161559) (lf 7784898572) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325111) (lf 1125982378402168844) (lf 12819325111) (lf 12819325111)) (node (lf 1810593) (lf 8781695096670051434518) (lf 1810593) (lf 1810593)) (node (lf 3375473) (lf 1126030756914561134) (lf 3375473) (lf 3375473))) (node (node (lf 8191075032088930599054) (lf 765702107411333156) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57730333745221) (lf 666610817961197582) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507057627309) (lf 7748398213060121411620) (lf 132507057627309) (lf 132507057627309)) (lf 6346436645261274316816)) (node (node (lf 102816082665643) (lf 111061479899210) (lf 102816082665643) (lf 102816082665643)) (node (lf 1071970524325265550) (lf 1044913186661007374) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 138004414546106) (lf 1125991174495961126) (lf 138004414546106) (lf 138004414546106)) (lf 7379409283991684235292)))) (node (node (node (node (lf 13221798021) (lf 7600977378459460927516) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884133) (lf 945830694041518088) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327135158293) (lf 693635714394570772) (lf 64327135158293) (lf 64327135158293)) (node (lf 3514795) (lf 8560199070791429079082) (lf 3514795) (lf 3514795))) (node (node (lf 113811198713999) (lf 8855392030659290234956) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639157) (lf 909801899304763400) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066907) (lf 6272640665065582018582) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195205) (lf 1126008766682005574) (lf 3195205) (lf 3195205))) (node (node (lf 50029859676187) (lf 88520216461326) (lf 50029859676187) (lf 50029859676187)) (node (lf 104466222612640) (lf 891806189405683724) (lf 104466222612640) (lf 104466222612640)) (node (lf 16040911047) (lf 747682208323780634) (lf 16040911047) (lf 16040911047)) (lf 878287698908119056)) (node (node (lf 125905692598437) (lf 1062940782329954342) (lf 125905692598437) (lf 125905692598437)) (node (lf 181425459019851) (lf 6125057700878335901710) (lf 181425459019851) (lf 181425459019851)) (node (lf 131407411798191) (lf 1044925281288912932) (lf 131407411798191) (lf 131407411798191)) (lf 7896134284241535614992))) (node (node (node (lf 4899151881) (lf 7527055295275178770462) (lf 4899151881) (lf 4899151881)) (node (lf 131403384971431) (lf 6051207670890045292552) (lf 131403384971431) (lf 131403384971431)) (node (lf 990910679573217428) (lf 7231889370199221420052) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3195157) (lf 9224434979833511772202) (lf 3195157) (lf 3195157))) (node (node (lf 46731190542357) (lf 909815644542287880) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107355) (lf 1125974681821560840) (lf 12685107355) (lf 12685107355)) (node (lf 14832853197) (lf 9224137731262988501014) (lf 14832853197) (lf 14832853197)) (node (lf 3457359) (lf 1071967769908330570) (lf 3457359) (lf 3457359))) (node (node (lf 837756402579759242) (lf 738678859641421846) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 125907840311429) (lf 108859436351500) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474212521) (lf 909811794909413402) (lf 128108474212521) (lf 128108474212521)) (lf 6641512492847125954576)) (node (node (lf 126455515512999) (lf 93469293838378) (lf 126455515512999) (lf 126455515512999)) (node (lf 100344827939109294114947140) (lf 7231889366900686536718) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175169768) (lf 9224137740059081523238) (lf 16175169768) (lf 16175169768)) (lf 6346391613663047041048))) (node (node (node (lf 900812294115631236) (lf 7600842277067709333544) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12550856885) (lf 6125057697579801018376) (lf 12550856885) (lf 12550856885)) (node (lf 999917878962176198) (lf 891794097999233044) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3490079) (lf 8560235113882099269700) (lf 3490079) (lf 3490079))) (node (node (lf 954862087519273109) (lf 91270269943820) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4094009373) (lf 81371779465228) (lf 4094009373) (lf 4094009373)) (node (lf 1827023) (lf 8560199059796312801302) (lf 1827023) (lf 1827023)) (node (lf 3539297) (lf 1126015363751788626) (lf 3539297) (lf 3539297))) (node (node (lf 8117414157133615939732) (lf 882790193923629082) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 963883583378350274) (lf 127551268519948) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16846250155) (lf 1125984577426210842) (lf 16846250155) (lf 16846250155)) (lf 6198817656675055681552)) (node (node (lf 128105521160357) (lf 1062958370958917665) (lf 128105521160357) (lf 128105521160357)) (node (lf 100949364644900102929465414) (lf 891790799330131982) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8121147447) (lf 9224281855247157641254) (lf 8121147447) (lf 8121147447)) (lf 7527046284777389129752))) (node (node (node (lf 1207006484530069517) (lf 7822338316140471222316) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 103915996881045) (lf 765686711228645384) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711884953) (lf 1125981278891327508) (lf 16711884953) (lf 16711884953)) (node (lf 3326251) (lf 8707773038774536716358) (lf 3326251) (lf 3326251))) (node (node (lf 117659959230615) (lf 725160913396727822) (lf 117659959230615) (lf 117659959230615)) (node (lf 12819292335) (lf 747687700647411724) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 1062931983217033238) (lf 1925349) (lf 1925349)) (lf 3252619)) (node (node (lf 1318945) (lf 891802896977936420) (lf 1318945) (lf 1318945)) (node (lf 128106595147973) (lf 6272568603073497448462) (lf 128106595147973) (lf 128106595147973)) (node (lf 8855504637150434525356) (lf 882795694703280164) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 7600815242275805528080)) (node (node (lf 129205167055019) (lf 115459526410322) (lf 129205167055019) (lf 129205167055019)) (node (lf 7583965263) (lf 1125977980356427790) (lf 7583965263) (lf 7583965263)) (node (lf 114852675792886373586534460) (lf 7748515309948968140842) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 7895918118056491204636)))) (node (node (node (node (lf 319497) (lf 7896161312436369653788) (lf 319497) (lf 319497)) (node (lf 129754989961380) (lf 74774709633032) (lf 129754989961380) (lf 129754989961380)) (node (lf 64327135043605) (lf 7748371182666264117268) (lf 64327135043605) (lf 64327135043605)) (node (lf 3195149) (lf 909820591136653354) (lf 3195149) (lf 3195149))) (node (node (lf 927828394321764490) (lf 88519812939784) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12416622761) (lf 8707809033486695284744) (lf 12416622761) (lf 12416622761)) (node (lf 138003407855771) (lf 7748380190965030502422) (lf 138003407855771) (lf 138003407855771)) (node (lf 3211591) (lf 8781596046065551425610) (lf 3211591) (lf 3211591))) (node (node (lf 10404369013426501156891) (lf 765693303332282388) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1728707) (lf 93466273333260) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 8707628899397204787226) (lf 1908841) (lf 1908841)) (lf 878288799225069596)) (node (node (lf 810742502202318980) (lf 91270270599206) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 120410416439435) (lf 7748371179367729233934) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040714415) (lf 1071946879187402788) (lf 16040714415) (lf 16040714415)) (lf 6346382606463792283672))) (node (node (node (lf 40134926082057) (lf 7527091324072197799966) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015105872015) (lf 7305586267904576503816) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761367) (lf 765693308298412052) (lf 1761367) (lf 1761367)) (node (lf 3326229) (lf 93466408157226) (lf 3326229) (lf 3326229))) (node (node (lf 1243039678521868309) (lf 1071945231127920648) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12819325083) (lf 747675606019325964) (lf 12819325083) (lf 12819325083)) (node (lf 14832738461) (lf 8560172038198548529174) (lf 14832738461) (lf 14832738461)) (node (lf 3473749) (lf 8707908153360427843666) (lf 3473749) (lf 3473749))) (node (node (lf 981886983952621706) (lf 882787994900373526) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8412670170696942895236) (lf 1044946171204288524) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8855486620552901755048) (lf 8781596019677272358938) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 7600743184681767469072)) (node (node (lf 22542605918217) (lf 945863679390810145) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306960629957) (lf 8781415869095107444750) (lf 130306960629957) (lf 130306960629957)) (node (lf 1007735) (lf 8707745999584586399782) (lf 1007735) (lf 1007735)) (lf 7379409281792660979736))) (node (node (node (lf 11476787339) (lf 8855337967672552390696) (lf 11476787339) (lf 11476787339)) (node (lf 1523894) (lf 6272640657369000624136) (lf 1523894) (lf 1523894)) (node (lf 999917328870719638) (lf 8560235087493820203028) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3260709) (lf 945863681806843972) (lf 3260709) (lf 3260709))) (node (node (lf 2080579607) (lf 107762944606220) (lf 2080579607) (lf 2080579607)) (node (lf 12685107357) (lf 891795194289242124) (lf 12685107357) (lf 12685107357)) (node (lf 761889) (lf 909809596020375574) (lf 761889) (lf 761889)) (node (lf 3178861) (lf 1126027458379677800) (lf 3178861) (lf 3178861))) (node (node (lf 86440483642843358226989070) (lf 945844442769276954) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1646665) (lf 130849803452428) (lf 1646665) (lf 1646665)) (node (lf 68727060930605) (lf 7453232293481722200100) (lf 68727060930605) (lf 68727060930605)) (lf 6862900443329807499280)) (node (node (lf 1044936279962468488) (lf 1126008769299300422) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 113813078204559) (lf 909805197973864462) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712007864) (lf 1044926380800540710) (lf 16712007864) (lf 16712007864)) (lf 7527091320773662916632))) (node (node (node (lf 3154255887) (lf 8855392013067104190508) (lf 3154255887) (lf 3154255887)) (node (lf 12416639143) (lf 8707745983091911983112) (lf 12416639143) (lf 12416639143)) (node (lf 50033349713947) (lf 8707556839604143472662) (lf 50033349713947) (lf 50033349713947)) (node (lf 3424565) (lf 8560235114981610897478) (lf 3424565) (lf 3424565))) (node (node (lf 31337759285257) (lf 738678859104550926) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564847) (lf 945846087204503564) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 1071939182606008342) (lf 1925315) (lf 1925315)) (lf 3449251)) (node (node (lf 270353) (lf 1044925284308811812) (lf 270353) (lf 270353)) (node (lf 128106595147913) (lf 675618017215954958) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 8707755005684329529380) (lf 1957999) (lf 1957999)) (lf 7527046280379342618640)) (node (node (lf 1053944578930204810) (lf 129750157590561) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1728595) (lf 7231799298206673846292) (lf 1728595) (lf 1728595)) (node (lf 16779165886) (lf 882798993238163498) (lf 16779165886) (lf 16779165886)) (lf 7379454319987958022172))))) (node (node (node (node (node (lf 1597579) (lf 7822194192156302082076) (lf 1597579) (lf 1597579)) (node (lf 59926403964965) (lf 137449758998646) (lf 59926403964965) (lf 59926403964965)) (node (lf 981902380739748034) (lf 8781325800401094754324) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1056889) (lf 8560181056392919564330) (lf 1056889) (lf 1056889))) (node (node (lf 5301854223) (lf 8043708253324154880046) (lf 5301854223) (lf 5301854223)) (node (lf 105015642742935) (lf 8707754990291166740488) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510733439179) (lf 7453223278585886048278) (lf 121510733439179) (lf 121510733439179)) (node (lf 3375425) (lf 1044943972986585158) (lf 3375425) (lf 3375425))) (node (node (lf 119307280490633) (lf 891801246435426318) (lf 119307280490633) (lf 119307280490633)) (node (lf 96718788214909369626001440) (lf 882796790993436684) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 15906676933) (lf 738675009069023258) (lf 15906676933) (lf 15906676933)) (lf 3391869)) (node (node (lf 1351717) (lf 90170758971428) (lf 1351717) (lf 1351717)) (node (lf 972888033719779464) (lf 7231817309306648477710) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507192090799) (lf 909817292601770020) (lf 132507192090799) (lf 132507192090799)) (lf 7600842263873569800208))) (node (node (node (lf 319511) (lf 7379472335485979164702) (lf 319511) (lf 319511)) (node (lf 61027123585067) (lf 7305550239107557474312) (lf 61027123585067) (lf 61027123585067)) (node (lf 121510330785989) (lf 7305658332095684329492) (lf 121510330785989) (lf 121510330785989)) (node (lf 3375377) (lf 945849388155682858) (lf 3375377) (lf 3375377))) (node (node (lf 9346855575561) (lf 738678858701897736) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622809) (lf 1044909888126124040) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029609626) (lf 7305676347593705472022) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195211) (lf 8781695125257353756746) (lf 3195211) (lf 3195211))) (node (node (lf 102814874558603) (lf 909808493555621908) (lf 102814874558603) (lf 102814874558603)) (node (lf 178126521434181) (lf 107759924707340) (lf 178126521434181) (lf 178126521434181)) (node (lf 1621361844068098120) (lf 882790197145141274) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 954870333990141982)) (node (node (lf 1368103) (lf 909820588183601185) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 9224110705267177717774) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856946225) (lf 7231889380094826070054) (lf 62129856946225) (lf 62129856946225)) (lf 7526974227183351070744))) (node (node (node (lf 110511187370117) (lf 9150485867354883948574) (lf 110511187370117) (lf 110511187370117)) (node (lf 1071961176664260750) (lf 8781325793804024987656) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441748167) (lf 882786898610257940) (lf 119311441748167) (lf 119311441748167)) (node (lf 3244315) (lf 891820486144081988) (lf 3244315) (lf 3244315))) (node (node (lf 117110136316053) (lf 88520618311692) (lf 117110136316053) (lf 117110136316053)) (node (lf 16845856923) (lf 1062927584632881164) (lf 16845856923) (lf 16845856923)) (node (lf 14967070935) (lf 9224254824853300346902) (lf 14967070935) (lf 14967070935)) (node (lf 3293535) (lf 1062964968565866578) (lf 3293535) (lf 3293535))) (node (node (lf 85837127663781805736280084) (lf 1071945232067444758) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5839069255) (lf 1044950569250865164) (lf 5839069255) (lf 5839069255)) (node (lf 16846266603) (lf 1062934182240288794) (lf 16846266603) (lf 16846266603)) (lf 684626316519211024)) (node (node (lf 101716168335525) (lf 107762944999492) (lf 101716168335525) (lf 101716168335525)) (node (lf 129757137707204) (lf 8560172033800502018062) (lf 129757137707204) (lf 129757137707204)) (node (lf 8389566549) (lf 8707755006783841157158) (lf 8389566549) (lf 8389566549)) (lf 8043492068447412797464))) (node (node (node (lf 909820593553129611) (lf 7527055302971760164908) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 93091568025198314593222676) (lf 747672312853348360) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16711885015) (lf 1044916485195890708) (lf 16711885015) (lf 16711885015)) (node (lf 3227943) (lf 1071964471239229508) (lf 3227943) (lf 3227943))) (node (node (lf 5838725143) (lf 115459526115340) (lf 5838725143) (lf 5838725143)) (node (lf 4228341815) (lf 1071939182068416524) (lf 4228341815) (lf 4228341815)) (node (lf 1827033) (lf 945838392905187350) (lf 1827033) (lf 1827033)) (node (lf 3211631) (lf 1126029657402933356) (lf 3211631) (lf 3211631))) (node (node (lf 105014031999119) (lf 1125988427864424474) (lf 105014031999119) (lf 105014031999119)) (node (lf 48933166964745) (lf 6124985643284297842702) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507057873069) (lf 9224119724561060380708) (lf 132507057873069) (lf 132507057873069)) (lf 7895918111459421437968)) (node (node (lf 163830319906859) (lf 1071967770646528074) (lf 163830319906859) (lf 163830319906859)) (node (lf 131405532684431) (lf 945833994858676238) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389615675) (lf 1071947978564812838) (lf 8389615675) (lf 8389615675)) (lf 6346391615862070296604)))) (node (node (node (node (lf 13221568645) (lf 7379517370382741323804) (lf 13221568645) (lf 13221568645)) (node (lf 103915460059301) (lf 765686706262343688) (lf 103915460059301) (lf 103915460059301)) (node (lf 1744981) (lf 7305604288900155785236) (lf 1744981) (lf 1744981)) (node (lf 3350935) (lf 891806192627138602) (lf 3350935) (lf 3350935))) (node (node (lf 113809185431691) (lf 9150539919346505515054) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825639465) (lf 9224263824355973709832) (lf 3825639465) (lf 3825639465)) (node (lf 138003542139035) (lf 738672810045767702) (lf 138003542139035) (lf 138003542139035)) (node (lf 3506497) (lf 1071965570750857286) (lf 3506497) (lf 3506497))) (node (node (lf 7969822190145161560200) (lf 1062938032275816462) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1548473) (lf 91267250044940) (lf 1548473) (lf 1548473)) (node (lf 16040927463) (lf 7305658335394219212826) (lf 16040927463) (lf 16040927463)) (lf 3506557)) (node (node (lf 160532187676709) (lf 909818394999078950) (lf 160532187676709) (lf 160532187676709)) (node (lf 50033081294923) (lf 8781343811501069385742) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194319) (lf 945846089486581796) (lf 16175194319) (lf 16175194319)) (lf 9150485859658302554128))) (node (node (node (lf 1122313) (lf 7895981169550786134046) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122137102) (lf 6124985639985762959368) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510330671253) (lf 747678909788897300) (lf 121510330671253) (lf 121510330671253)) (node (lf 3490065) (lf 8781713122063677227050) (lf 3490065) (lf 3490065))) (node (node (lf 10738606216) (lf 891787497707937800) (lf 10738606216) (lf 10738606216)) (node (lf 67623924883483) (lf 1071931486024613896) (lf 67623924883483) (lf 67623924883483)) (node (lf 6241820701) (lf 8707628897198181531670) (lf 6241820701) (lf 6241820701)) (node (lf 3457357) (lf 1062960570519355466) (lf 3457357) (lf 3457357))) (node (node (lf 120407194820747) (lf 1071945231933227028) (lf 120407194820747) (lf 120407194820747)) (node (lf 125908377215173) (lf 945864778902454284) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608430249) (lf 891797396399898650) (lf 128108608430249) (lf 128108608430249)) (lf 6198790635077291409424)) (node (node (lf 127005875314855) (lf 1062942977795899425) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928551710733) (lf 8707610878401625505806) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507124990184) (lf 8781415882289246978086) (lf 132507124990184) (lf 132507124990184)) (lf 9150287705672744402968))) (node (node (node (lf 110512261243017) (lf 8043708244528061857822) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719377) (lf 7305604282303086018568) (lf 3288719377) (lf 3288719377)) (node (lf 122609976631447) (lf 8707754996888236507156) (lf 122609976631447) (lf 122609976631447)) (node (lf 3375389) (lf 8781560013969997512772) (lf 3375389) (lf 3375389))) (node (node (lf 117110136283269) (lf 88521021014028) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094124061) (lf 909808493555515404) (lf 4094124061) (lf 4094124061)) (node (lf 14967038159) (lf 891795197510860822) (lf 14967038159) (lf 14967038159)) (node (lf 3408225) (lf 9224444009022999085138) (lf 3408225) (lf 3408225))) (node (node (lf 121508719730837) (lf 747686059164614682) (lf 121508719730837) (lf 121508719730837)) (node (lf 127008023060679) (lf 115456640434188) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 1071941381629263898) (lf 16040943819) (lf 16040943819)) (lf 7379400270195359711248)) (node (node (lf 128105521160359) (lf 909835987185123398) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028197556239) (lf 8560181040999756775438) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727597867061) (lf 8560199068592405823526) (lf 68727597867061) (lf 68727597867061)) (lf 6715371531134182948888))) (node (node (node (lf 42334217805837) (lf 7527109346167288709164) (lf 42334217805837) (lf 42334217805837)) (node (lf 12685058197) (lf 7748398197666958622728) (lf 12685058197) (lf 12685058197)) (node (lf 14564368537) (lf 1071938083094380564) (lf 14564368537) (lf 14564368537)) (node (lf 3195179) (lf 1126007667170394180) (lf 3195179) (lf 3195179))) (node (node (lf 118209782210711) (lf 10805477388) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819325103) (lf 945840589646282764) (lf 12819325103) (lf 12819325103)) (node (lf 1777825) (lf 1044917584707518486) (lf 1777825) (lf 1777825)) (node (lf 3457393) (lf 1126030756914577518) (lf 3457393) (lf 3457393))) (node (node (lf 8191210140627843104918) (lf 882795691481792545) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259970569) (lf 5682272792713718054926) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307497500845) (lf 765702104391434276) (lf 130307497500845) (lf 130307497500845)) (lf 6420223621556246741008)) (node (node (lf 129204361732267) (lf 1126010968322555978) (lf 129204361732267) (lf 129204361732267)) (node (lf 1071978770998050958) (lf 1062927585170522126) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727732084845) (lf 1125991174495977510) (lf 68727732084845) (lf 68727732084845)) (lf 7526983236581629083676)))) (node (node (node (node (lf 882795696851320965) (lf 7822338307344378200092) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 103365704237220) (lf 1062924286097981448) (lf 103365704237220) (lf 103365704237220)) (node (lf 64327403610181) (lf 6125057704176870785044) (lf 64327403610181) (lf 64327403610181)) (node (lf 3547567) (lf 8707773023381373927466) (lf 3547567) (lf 3547567))) (node (node (lf 113811198697611) (lf 954875279510765644) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416639145) (lf 909801899438981128) (lf 12416639145) (lf 12416639145)) (node (lf 138003676356811) (lf 7231871356900223533078) (lf 138003676356811) (lf 138003676356811)) (node (lf 3227973) (lf 1126008766682021958) (lf 3227973) (lf 3227973))) (node (node (lf 50031738724379) (lf 1125988427059118094) (lf 50031738724379) (lf 50031738724379)) (node (lf 1614019) (lf 945849385739436044) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 747682208457998362) (lf 16040911015) (lf 16040911015)) (lf 878288798419763216)) (node (node (lf 99517145063557) (lf 1071947981584711718) (lf 99517145063557) (lf 99517145063557)) (node (lf 120410416455883) (lf 6272631653468280750094) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 1062939679798427684) (lf 16040911055) (lf 16040911055)) (lf 8043708236831480463376))) (node (node (node (lf 4899282953) (lf 7822203200455068467230) (lf 4899282953) (lf 4899282953)) (node (lf 105015105904783) (lf 6124994647185017716744) (lf 105015105904783) (lf 105015105904783)) (node (lf 972894631594852500) (lf 7305676346494193844244) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3227925) (lf 1071950177588068394) (lf 3227925) (lf 3227925))) (node (node (lf 46732801155093) (lf 945844441561317384) (lf 46732801155093) (lf 46732801155093)) (node (lf 16845873339) (lf 675618010907656204) (lf 16845873339) (lf 16845873339)) (node (lf 14832853149) (lf 7305793441184017317910) (lf 14832853149) (lf 14832853149)) (node (lf 3162451) (lf 111058594201674) (lf 3162451) (lf 3162451))) (node (node (lf 981871590655615114) (lf 747686058896179222) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8412670172896167502018) (lf 108859570569228) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132506789159081) (lf 909811795043631130) (lf 132506789159081) (lf 132506789159081)) (lf 6862873421732043227152)) (node (node (lf 126456052383911) (lf 93469293854762) (lf 126456052383911) (lf 126456052383911)) (node (lf 121509793849541) (lf 7305676343195658960910) (lf 121509793849541) (lf 121509793849541)) (node (lf 974965) (lf 7305793449980110340134) (lf 974965) (lf 974965)) (lf 6420178589958019465240))) (node (node (node (lf 900812294652502148) (lf 783718702461075496) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12483739828) (lf 7453223270889304653832) (lf 12483739828) (lf 12483739828)) (node (lf 999917878962176150) (lf 7748542319452104507412) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3178789) (lf 8707809066472044118084) (lf 3178789) (lf 3178789))) (node (node (lf 954862087250813060) (lf 93461307203596) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8389107741) (lf 738672804676943884) (lf 8389107741) (lf 8389107741)) (node (lf 14966972575) (lf 8707773012386257649686) (lf 14966972575) (lf 14966972575)) (node (lf 3211625) (lf 1062977063193772136) (lf 3211625) (lf 3211625))) (node (node (lf 990895282853224602) (lf 891801247240732698) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1035941177416278210) (lf 129750157590540) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 15772246187) (lf 6272640672762163413028) (lf 15772246187) (lf 15772246187)) (lf 6346391609265000529936)) (node (node (lf 128104447385737) (lf 1071965573770756166) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929432590) (lf 891790799464349710) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1684412239320891446) (lf 8781596026274342125606) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 7379481339386699038744))) (node (node (node (lf 1207006484530167821) (lf 8855355984270085161004) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 846777897163456660) (lf 765686711362863112) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1794139) (lf 6272586621870053474326) (lf 1794139) (lf 1794139)) (node (lf 3457325) (lf 8781560015069509140550) (lf 3457325) (lf 3457325))) (node (node (lf 117659959279767) (lf 725162012908371982) (lf 117659959279767) (lf 117659959279767)) (node (lf 12819292319) (lf 765702099425329164) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 1062931983351250966) (lf 1876163) (lf 1876163)) (lf 3342711)) (node (node (lf 270367) (lf 909817295487451172) (lf 270367) (lf 270367)) (node (lf 110514274869385) (lf 7305586271203111387150) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080994218401956012) (lf 882795694837497892) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 8043537100045640073232)) (node (node (lf 837765199746654346) (lf 1126015366369067090) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5436465169) (lf 1125977980356444174) (lf 5436465169) (lf 5436465169)) (node (lf 16846282975) (lf 8560172049193664806954) (lf 16846282975) (lf 16846282975)) (lf 8855148809891132719132)))) (node (node (node (node (lf 581641) (lf 7379454321087469649950) (lf 581641) (lf 581641)) (node (lf 1433647) (lf 1125974681820692488) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632852) (lf 8560027921910960783380) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3244301) (lf 8560235099588448108586) (lf 3244301) (lf 3244301))) (node (node (lf 927837190414786698) (lf 74775447830536) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416622745) (lf 8781596009781667708936) (lf 12416622745) (lf 12416622745)) (node (lf 138003407790235) (lf 747680009300525078) (lf 138003407790235) (lf 138003407790235)) (node (lf 3424585) (lf 945866980207509578) (lf 3424585) (lf 3424585))) (node (node (lf 1270064576834273307) (lf 765700457271476244) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1613893) (lf 93466407550988) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 765696606833295386) (lf 66528037642313) (lf 66528037642313)) (lf 954870333855924252)) (node (node (lf 1026919682631073957) (lf 1125991177113255974) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8634058124478226456770) (lf 8707601871202370748430) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8855513644349823500462) (lf 9224443983734231646244) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 6420169582758764707864))) (node (node (node (lf 84122371432581) (lf 7379535385880762466334) (lf 84122371432581) (lf 84122371432581)) (node (lf 131403384938639) (lf 7453160220494521352200) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426781003847) (lf 765693308432629780) (lf 65426781003847) (lf 65426781003847)) (node (lf 3211543) (lf 1125993373519216682) (lf 3211543) (lf 3211543))) (node (node (lf 1243039680132513813) (lf 88519813791752) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16845889723) (lf 765690004797243404) (lf 16845889723) (lf 16845889723)) (node (lf 6376087631) (lf 8707745990788493377558) (lf 6376087631) (lf 6376087631)) (node (lf 3539285) (lf 8781695129655400267858) (lf 3539285) (lf 3539285))) (node (node (lf 1286173) (lf 891801246972297238) (lf 1286173) (lf 1286173)) (node (lf 8412670172895966150788) (lf 1071967769371164684) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9150634525732254580904) (lf 945840591928442906) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 7822104113566684741648)) (node (node (lf 57727112241189) (lf 945863684692525124) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472097464516) (lf 765690009763528718) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 974931) (lf 882796794214907942) (lf 974931) (lf 974931)) (lf 7526983234382605828120))) (node (node (node (lf 13624270987) (lf 9150485872852442087464) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 7231871349203642138632) (lf 1482805) (lf 1482805)) (node (lf 5973385289) (lf 8707809040083765051412) (lf 5973385289) (lf 5973385289)) (node (lf 3309861) (lf 9224317900536851087428) (lf 3309861) (lf 3309861))) (node (node (lf 30238650343447) (lf 108856349040652) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685058221) (lf 909809593067159564) (lf 12685058221) (lf 12685058221)) (node (lf 729121) (lf 9224281846451064619030) (lf 729121) (lf 729121)) (node (lf 3195245) (lf 1126027458379694184) (lf 3195245) (lf 3195245))) (node (node (lf 86441664369572614550798358) (lf 1062934181702803482) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 44535120453701) (lf 7919796236) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792233005) (lf 7748380198661611896868) (lf 68726792233005) (lf 68726792233005)) (lf 7379409277394614468624)) (node (node (lf 1044936279962452104) (lf 945866977925742625) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 131406606491851) (lf 9224281842053018107918) (lf 131406606491851) (lf 131406606491851)) (node (lf 16711876792) (lf 1044926380934758438) (lf 16711876792) (lf 16711876792)) (lf 7896107267041817853976))) (node (node (node (lf 25840603766799) (lf 7600959373956556062766) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639127) (lf 882780301540491272) (lf 12416639127) (lf 12416639127)) (node (lf 67626072629275) (lf 693636813771980822) (lf 67626072629275) (lf 67626072629275)) (node (lf 3359035) (lf 8707809067571555745862) (lf 3359035) (lf 3359035))) (node (node (lf 84628054252200188107210760) (lf 747686058359308302) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564831) (lf 90167738400780) (lf 1564831) (lf 1564831)) (node (lf 128658297356482) (lf 82471291879446) (lf 128658297356482) (lf 128658297356482)) (lf 3506553)) (node (node (lf 1319071) (lf 1062939679260966945) (lf 1319071) (lf 1319071)) (node (lf 128107668906181) (lf 675618017350172686) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129856700463) (lf 8781541981979301953572) (lf 62129856700463) (lf 62129856700463)) (lf 7600833256674315042832)) (node (node (lf 1053944579064422538) (lf 1126029657402867745) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 50033618231379) (lf 7305586274501646270484) (lf 50033618231379) (lf 50033618231379)) (node (lf 16779034814) (lf 882798993372381226) (lf 16779034814) (lf 16779034814)) (lf 9150341751067296202780))))) (node (node (node (node (node (lf 13020250244) (lf 7527055294175667142684) (lf 13020250244) (lf 13020250244)) (node (lf 59926403964941) (lf 675614712372756488) (lf 59926403964941) (lf 59926403964941)) (node (lf 117661972979906) (lf 675621315750838292) (lf 117661972979906) (lf 117661972979906)) (node (lf 1056881) (lf 8707755008982864412714) (lf 1056881) (lf 1056881))) (node (node (lf 43433863667727) (lf 9150512897748741242926) (lf 43433863667727) (lf 43433863667727)) (node (lf 855785096552431766) (lf 8781541966586139164680) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 138003542139091) (lf 7748371183765775745046) (lf 138003542139091) (lf 138003542139091)) (node (lf 3408193) (lf 1044943973120802886) (lf 3408193) (lf 3408193))) (node (node (lf 6789122479188201341064) (lf 909815644944941070) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564861) (lf 945847186716147724) (lf 1564861) (lf 1564861)) (node (lf 15906676901) (lf 738675009203240986) (lf 15906676901) (lf 15906676901)) (lf 3416479)) (node (node (lf 29140078370853) (lf 765703206922960934) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044953874296258696) (lf 7305604285601620901902) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175194343) (lf 9224281854147646013476) (lf 16175194343) (lf 16175194343)) (lf 8043564121643404345360))) (node (node (node (lf 581655) (lf 7527046288075924013086) (lf 581655) (lf 581655)) (node (lf 61026049810447) (lf 7748272096877392019464) (lf 61026049810447) (lf 61026049810447)) (node (lf 121510330785941) (lf 7748380189865518874644) (lf 121510330785941) (lf 121510330785941)) (node (lf 3408145) (lf 8707908131370195288106) (lf 3408145) (lf 3408145))) (node (node (lf 82209907429036952849072136) (lf 747686057956655112) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1531963) (lf 1044909888260341768) (lf 1531963) (lf 1531963)) (node (lf 8389369947) (lf 7453250300183650320406) (lf 8389369947) (lf 8389369947)) (node (lf 3244363) (lf 1044946172009840714) (lf 3244363) (lf 3244363))) (node (node (lf 120407060603019) (lf 909815645347594260) (lf 120407060603019) (lf 120407060603019)) (node (lf 178126521466949) (lf 107760058925068) (lf 178126521466949) (lf 178126521466949)) (node (lf 1621357445551554600) (lf 882790197279359002) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 963886881576763476)) (node (node (lf 3154452519) (lf 909820594022334506) (lf 3154452519) (lf 3154452519)) (node (lf 1679437) (lf 7231871352502177021966) (lf 1679437) (lf 1679437)) (node (lf 111225898279995991730552880) (lf 7305676356389798494246) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 7600761203478323494936))) (node (node (node (lf 92919001391241) (lf 7600977379558972555294) (lf 92919001391241) (lf 92919001391241)) (node (lf 1071961176664227982) (lf 675614718681071624) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748119) (lf 882786898744475668) (lf 119311441748119) (lf 119311441748119)) (node (lf 3277083) (lf 891820486278299716) (lf 3277083) (lf 3277083))) (node (node (lf 99516339626117) (lf 82465586855948) (lf 99516339626117) (lf 99516339626117)) (node (lf 138001260044443) (lf 78073110315020) (lf 138001260044443) (lf 138001260044443)) (node (lf 14967070927) (lf 7453376400973216923670) (lf 14967070927) (lf 14967070927)) (node (lf 3318163) (lf 1062964968700084306) (lf 3318163) (lf 3318163))) (node (node (lf 103914386186389) (lf 88520753315862) (lf 103914386186389) (lf 103914386186389)) (node (lf 1468220762757857351) (lf 1062964968028782604) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15906726091) (lf 1062934182374506522) (lf 15906726091) (lf 15906726091)) (lf 5829873768000938803216)) (node (node (lf 92919941079177) (lf 107762945015876) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695823) (lf 8781532962685419290638) (lf 1695823) (lf 1695823)) (node (lf 8389566517) (lf 8781541983078813581350) (lf 8389566517) (lf 8389566517)) (lf 8855148807692109463576))) (node (node (node (lf 24740957921293) (lf 7822203208151649861676) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416622757) (lf 9224119709167897591816) (lf 12416622757) (lf 12416622757)) (node (lf 14564384921) (lf 1062930883705405460) (lf 14564384921) (lf 14564384921)) (node (lf 3309863) (lf 1071964471373447236) (lf 3309863) (lf 3309863))) (node (node (lf 10256777044239291973655) (lf 127554154201100) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 4228341807) (lf 82471156891660) (lf 4228341807) (lf 4228341807)) (node (lf 1826977) (lf 945838393039405078) (lf 1826977) (lf 1826977)) (node (lf 3244399) (lf 1126029657402949740) (lf 3244399) (lf 3244399))) (node (node (lf 122606218043535) (lf 747687700647411745) (lf 122606218043535) (lf 122606218043535)) (node (lf 57729259986953) (lf 7305577264003856629774) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307900154029) (lf 7231889378995314442276) (lf 130307900154029) (lf 130307900154029)) (lf 8043492064049366286352)) (node (node (lf 163831125213227) (lf 111058459639841) (lf 163831125213227) (lf 163831125213227)) (node (lf 1071978770998051014) (lf 945833994992893966) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727731871803) (lf 1071947978699030566) (lf 68727731871803) (lf 68727731871803)) (lf 6420178592157042720796)))) (node (node (node (node (lf 11074183301) (lf 7527172387765978988572) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 891787497707765768) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327135158341) (lf 8559982885914686996500) (lf 64327135158341) (lf 64327135158341)) (node (lf 3449251) (lf 9224263843047671382058) (lf 3449251) (lf 3449251))) (node (node (lf 96217938927759) (lf 7822320306140008218676) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639541) (lf 7748542312855034740744) (lf 8120639541) (lf 8120639541)) (node (lf 122610245066955) (lf 738672810179985430) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522881) (lf 1071965570885075014) (lf 3522881) (lf 3522881))) (node (node (lf 1269787) (lf 1071945231530573838) (lf 1269787) (lf 1269787)) (node (lf 1548449) (lf 91267384262668) (lf 1548449) (lf 1548449)) (node (lf 15638257863) (lf 7748380193164053757978) (lf 15638257863) (lf 15638257863)) (lf 3383707)) (node (node (lf 99517413531813) (lf 945847192018108454) (lf 99517413531813) (lf 99517413531813)) (node (lf 181424653697099) (lf 693632415725469710) (lf 181424653697099) (lf 181424653697099)) (node (lf 16175194287) (lf 945846089620799524) (lf 16175194287) (lf 16175194287)) (lf 7600977371862391160848))) (node (node (node (lf 1677860873) (lf 8043555122140730982430) (lf 1677860873) (lf 1677860873)) (node (lf 105015105904807) (lf 7305577260705321746440) (lf 105015105904807) (lf 105015105904807)) (node (lf 990910679573217476) (lf 747678909923115028) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3522833) (lf 1062942978333311018) (lf 3522833) (lf 3522833))) (node (node (lf 1220629) (lf 891801246032773128) (lf 1220629) (lf 1220629)) (node (lf 11585104751533025091610) (lf 74774710485000) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8389369885) (lf 765694407810039830) (lf 8389369885) (lf 8389369885)) (node (lf 3359055) (lf 1062960570653573194) (lf 3359055) (lf 3359055))) (node (node (lf 120409073901723) (lf 81371645354004) (lf 120409073901723) (lf 120409073901723)) (node (lf 125908377247941) (lf 1062958370958917644) (lf 125908377247941) (lf 125908377247941)) (node (lf 132506789388489) (lf 891797396534116378) (lf 132506789388489) (lf 132506789388489)) (lf 6346364587667236257808)) (node (node (lf 127005875364007) (lf 1071950180607967274) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458639373) (lf 747675611254013966) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175186156) (lf 765703203903062054) (lf 16175186156) (lf 16175186156)) (lf 702645113075236888))) (node (node (node (lf 756688309946753156) (lf 7527046293573482151976) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 7583703087) (lf 693629117190586376) (lf 7583703087) (lf 7583703087)) (node (lf 118211661586583) (lf 8781541973183208931348) (lf 118211661586583) (lf 118211661586583)) (node (lf 3490077) (lf 909834884653596740) (lf 3490077) (lf 3490077))) (node (node (lf 810733705035423876) (lf 90170758299660) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 8389107771) (lf 945837291111350284) (lf 8389107771) (lf 8389107771)) (node (lf 1827031) (lf 9224263832052555104278) (lf 1827031) (lf 1827031)) (node (lf 3473761) (lf 115456640712786) (lf 3473761) (lf 3473761))) (node (node (lf 846764701413228692) (lf 765696601867165722) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 127008023109831) (lf 1126015363751493644) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943787) (lf 84670315135002) (lf 16040943787) (lf 16040943787)) (lf 7600761199080276983824)) (node (node (lf 128104447402121) (lf 945864784204152902) (lf 128104447402121) (lf 128104447402121)) (node (lf 61029271330887) (lf 8707754993589701623822) (lf 61029271330887) (lf 61029271330887)) (node (lf 66528305913909) (lf 909818391979180070) (lf 66528305913909) (lf 66528305913909)) (lf 7379454317788934766616))) (node (node (node (lf 1206988891270283277) (lf 7527172396562072010796) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 12148056213) (lf 8560054936911655288840) (lf 12148056213) (lf 12148056213)) (node (lf 16711885001) (lf 81371780251668) (lf 16711885001) (lf 16711885001)) (node (lf 3244331) (lf 7748542346939895201862) (lf 3244331) (lf 3244331))) (node (node (lf 100066162573463) (lf 10805493772) (lf 100066162573463) (lf 100066162573463)) (node (lf 12819325087) (lf 84670180179980) (lf 12819325087) (lf 12819325087)) (node (lf 122060556402848) (lf 1044917584841736214) (lf 122060556402848) (lf 122060556402848)) (node (lf 3482023) (lf 137447141720180) (lf 3482023) (lf 3482023))) (node (node (lf 8191210140627843104910) (lf 882795697723179044) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485877768) (lf 6051207674188580175886) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1080994218402152652) (lf 765702104525652004) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 7379454313390888255504)) (node (node (lf 102815948431499) (lf 1062964971585765458) (lf 102815948431499) (lf 102815948431499)) (node (lf 1071978770998018190) (lf 1071934784425279502) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 114852675792889672658288700) (lf 7305793452179133595690) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 7600770212876601507868)))) (node (node (node (node (lf 122889) (lf 8855355975473992138780) (lf 122889) (lf 122889)) (node (lf 129753983303844) (lf 1071931485486940168) (lf 129753983303844) (lf 129753983303844)) (node (lf 48933972254741) (lf 7231862348601457147924) (lf 48933972254741) (lf 48933972254741)) (node (lf 3358983) (lf 8781559999676346351658) (lf 3358983) (lf 3358983))) (node (node (lf 113811198828687) (lf 93469293944874) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639129) (lf 9224281838754483224584) (lf 12416639129) (lf 12416639129)) (node (lf 138003407855819) (lf 7305658333195195957270) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293509) (lf 8560235117180634153034) (lf 3293509) (lf 3293509))) (node (node (lf 1270046982769180699) (lf 738671705165406228) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1630403) (lf 1044928579017981964) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 7305676349792728727578) (lf 15503777959) (lf 15503777959)) (lf 878287699444989976)) (node (node (lf 99517413499013) (lf 91267250044961) (lf 99517413499013) (lf 99517413499013)) (node (lf 113813212455051) (lf 7305649321597894688782) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911023) (lf 1062939679932645412) (lf 16040911023) (lf 16040911023)) (lf 5829873772398985314328))) (node (node (node (lf 22541666230281) (lf 8043564129339985739806) (lf 22541666230281) (lf 22541666230281)) (node (lf 131404458746027) (lf 6272568599774962565128) (lf 131404458746027) (lf 131404458746027)) (node (lf 990909030104334484) (lf 7453250299084138692628) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3277077) (lf 1071950177722286122) (lf 3277077) (lf 3277077))) (node (node (lf 46732801187861) (lf 1044923633363648520) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916399583387) (lf 693632409685573644) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832804045) (lf 7453367393773962166294) (lf 14832804045) (lf 14832804045)) (node (lf 3391829) (lf 1126010965705261130) (lf 3391829) (lf 3391829))) (node (node (lf 981886983952629915) (lf 765694402843910166) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 7822338331541218279556) (lf 1126008766681628684) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9150666052579048063176) (lf 8560235090792355086362) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 7379382255796850196496)) (node (node (lf 126456052433063) (lf 891820489163980868) (lf 126456052433063) (lf 126456052433063)) (node (lf 130305886871749) (lf 7748398200965493506062) (lf 130305886871749) (lf 130305886871749)) (node (lf 1007733) (lf 7453367402570055188518) (lf 1007733) (lf 1007733)) (lf 6641539518842936737816))) (node (node (node (lf 900812294652559497) (lf 7600959370658021179432) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1491124) (lf 738665113464373256) (lf 1491124) (lf 1491124)) (node (lf 972895731106496662) (lf 8781559987581718446100) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3195173) (lf 8781596042767016542276) (lf 3195173) (lf 3195173))) (node (node (lf 954862087519248516) (lf 93469293232140) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12685107381) (lf 765694402843820044) (lf 12685107381) (lf 12685107381)) (node (lf 1826975) (lf 8781559988681230073878) (lf 1826975) (lf 1826975)) (node (lf 3228009) (lf 9224435013918372233320) (lf 3228009) (lf 3228009))) (node (node (lf 990895282853224596) (lf 909811792090505242) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1035945575462789314) (lf 129750291808268) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9224444023324234301610) (lf 7231871364596804927524) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 6420178585559972954128)) (node (node (lf 828755251310133384) (lf 108862456627270) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 122609439695047) (lf 9224263827654508593166) (lf 122609439695047) (lf 122609439695047)) (node (lf 66528440393833) (lf 945847188998209574) (lf 66528440393833) (lf 66528440393833)) (lf 7600842268271616311320))) (node (node (node (lf 1171471) (lf 918828890305691692) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 7305793433487435923464) (lf 1499191) (lf 1499191)) (node (lf 52232909905947) (lf 7231817313704694988822) (lf 52232909905947) (lf 52232909905947)) (node (lf 3359023) (lf 909835984165224518) (lf 3359023) (lf 3359023))) (node (node (lf 1253401) (lf 725164211931660302) (lf 1253401) (lf 1253401)) (node (lf 1564855) (lf 882795691481792524) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 9224434968838395494422) (lf 1925351) (lf 1925351)) (lf 3408249)) (node (node (lf 270365) (lf 945846087204503585) (lf 270365) (lf 270365)) (node (lf 128107668906183) (lf 7748308128972945932302) (lf 128107668906183) (lf 128107668906183)) (node (lf 1067481769849749676) (lf 7453376408669798318116) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 6420241635954756255760)) (node (node (lf 1053944579064430763) (lf 1071984262045827105) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5436416017) (lf 6124994653782087483412) (lf 5436416017) (lf 5436416017)) (node (lf 16846282943) (lf 8707746001783609655338) (lf 16846282943) (lf 16846282943)) (lf 9150296715071022415900)))) (node (node (node (node (lf 188431) (lf 7600815249972386922526) (lf 188431) (lf 188431)) (node (lf 34637770743847) (lf 5534662808028219293704) (lf 34637770743847) (lf 34637770743847)) (node (lf 102762974726248130400518164) (lf 738671710534139924) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3260685) (lf 8707809052178392956970) (lf 3260685) (lf 3260685))) (node (node (lf 927837191354318991) (lf 725157614459142152) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16711622837) (lf 945830696323792904) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675210) (lf 747680009434742806) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490121) (lf 945866980341727306) (lf 3490121) (lf 3490121))) (node (node (lf 87421711769739) (lf 882786895388745748) (lf 87421711769739) (lf 87421711769739)) (node (lf 46734412161093) (lf 1125993373518610444) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642281) (lf 765696606967513114) (lf 66528037642281) (lf 66528037642281)) (lf 878296495940796446)) (node (node (lf 1026915284316102788) (lf 882798990016725025) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8043708269824413548682) (lf 8781388847497343172622) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 90167873273892) (lf 1974385) (lf 1974385)) (lf 6641530511643681980440))) (node (node (node (lf 92918464454789) (lf 7527109338470707314718) (lf 92918464454789) (lf 92918464454789)) (node (lf 855780147877691534) (lf 7748308125674411048968) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 47834326425623) (lf 7305793440084505690132) (lf 47834326425623) (lf 47834326425623)) (node (lf 3424537) (lf 1125993373519233066) (lf 3424537) (lf 3424537))) (node (node (lf 99516339658901) (lf 88519813808136) (lf 99516339658901) (lf 99516339658901)) (node (lf 138001528610987) (lf 882783596853706764) (lf 138001528610987) (lf 138001528610987)) (node (lf 6376087583) (lf 8781532967083465801750) (lf 6376087583) (lf 6376087583)) (node (lf 3359067) (lf 1044950570056351826) (lf 3359067) (lf 3359067))) (node (node (lf 15944730714125) (lf 909809593067249686) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 111058459639820) (lf 1630279) (lf 1630279)) (node (lf 9150666052579047833768) (lf 945840592062660634) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 7895891089861657165840)) (node (node (lf 57727112241161) (lf 1044942876494856260) (lf 57727112241161) (lf 57727112241161)) (node (lf 120960038027460) (lf 765690009897746446) (lf 120960038027460) (lf 120960038027460)) (node (lf 1007699) (lf 882796794349125670) (lf 1007699) (lf 1007699)) (lf 7600770210677578252312))) (node (node (node (lf 11476885643) (lf 900812292772921384) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299813) (lf 7453232278088559411208) (lf 64325524299813) (lf 64325524299813)) (node (lf 8120901657) (lf 8781596016378737475604) (lf 8120901657) (lf 8120901657)) (node (lf 3326245) (lf 1044942873474957380) (lf 3326245) (lf 3326245))) (node (node (lf 47830836387863) (lf 108862456250380) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058205) (lf 945838390622994444) (lf 12685058205) (lf 12685058205)) (node (lf 663585) (lf 8560235088593331830806) (lf 663585) (lf 663585)) (node (lf 3244397) (lf 1071986461471785068) (lf 3244397) (lf 3244397))) (node (node (lf 86441664369572614550765582) (lf 88521021751322) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 48933166964805) (lf 137447141703692) (lf 48933166964805) (lf 48933166964805)) (node (lf 1639378441600868396) (lf 8707610890496253411364) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 7526983229984559317008)) (node (node (lf 1400875) (lf 945866983227408458) (lf 1400875) (lf 1400875)) (node (lf 122609439694991) (lf 8560235084195285319694) (lf 122609439694991) (lf 122609439694991)) (node (lf 136904768684216) (lf 1062940779310055462) (lf 136904768684216) (lf 136904768684216)) (lf 8043699234030272217112))) (node (node (node (lf 43432789811215) (lf 9150485876150976970798) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819292327) (lf 882780301674709000) (lf 12819292327) (lf 12819292327)) (node (lf 104576584825608357357961290) (lf 693636813906198550) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3473723) (lf 8781596043866528170054) (lf 3473723) (lf 3473723))) (node (node (lf 84122774184073) (lf 765690004797399054) (lf 84122774184073) (lf 84122774184073)) (node (lf 499745) (lf 90167872618508) (lf 499745) (lf 499745)) (node (lf 15906709733) (lf 1125982378402938902) (lf 15906709733) (lf 15906709733)) (lf 3187075)) (node (node (lf 1319069) (lf 1071946882073083940) (lf 1319069) (lf 1319069)) (node (lf 119310502109321) (lf 9224047654872394416142) (lf 119310502109321) (lf 119310502109321)) (node (lf 201218144985166) (lf 891802893958037540) (lf 201218144985166) (lf 201218144985166)) (lf 7822194185559232315408)) (node (node (lf 1417261) (lf 130852689199214) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 7453160227091591118868) (lf 6107603027) (lf 6107603027)) (node (lf 137454927200446) (lf 9224254835848416624682) (lf 137454927200446) (lf 137454927200446)) (lf 6420241642551826022428))))))
set_option maxRecDepth 524288 in
private def p27116 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ef2363c6051f3d1a7e14d8f4c8bb318142ec414582ee051207ec17901f917be30185ee8be3180c2f846838da21a7a329c6d10ca5192e341864a8c771a0c31d46238d06188a30bc6c70c2d192636386488c731b1c31c46218d8e1882359c6ef0d651ab637786ac8cf31bbc33c46758dde19d235cc6fb0d711a7637d869c80571c3c01546bf8e1e1afa323c6e90c8d18de37486368d971bcc36f461d8de61872364c7010da9138636784e08d8b1b3427046c38d961382261c6c909851a3636184c28c2f1b1426143058d1a0c12015c617005505760ba815c82b705d40ad40a782f6029a7ebc17f1fb93ed60098fb49fa70c547e945f385b23f5a168c2d10be53f4618a8fd08cf70c5433d453388d214ca7b0c3151ec102b60c180ac8157060c055415382fe054a19cc315067102a60c180a882a305fc0a8414f82fe053a1d0c319074105c60be817082db05f40b64337862a0cda19ec3150679101e18d8406880b0c6c2024335862a0cd21abc31706ad0d4e18b835286ab0c5c1aa440986361022205c31b08150e7618c839c874b0c641d2410d83020432084c18102110e7e18c839e87470c641d1416b82fa05aa0b7c17d02dd3ea618a8fa89f9706047e54ff585c23d92797c0631e5d1b4e2cf83c70b391a3e18284e10da61a3a342c305055e19f43424ff38a260f941ac4ff182c23e3233bc70f0ced3f1e02d8fc69de7017c16081fc90ff08c40db4863818e09d242cc3191de5211624c83a48187001c06180f08a3b218c28e88588f1b211443f807d0f191b9e37986e69fdf11f41c94fed801209d27f5c16101e91b9638086e49fd30eb41038f249fcf0d841914fe5838e067a792cf2503cd20de3c1878f010e1d7a3c3c8370ece021c3c3483780fe020441b478b90861e2a7f1c0c905c23f620abc4ed09d20b7c0ab4fe1899218027efc28104b60bbc0774fdd801205427edc4b309dd169e30385a69fb305fc0ab4fd783d608627eac31304ce08527d4c00d0a023ea27e5c0eb052e3f2a7e9c50506713f46282833c9f9f138c1e14fcd88c618ae26684ee82bf1384315815e9ee3003c7b845f38c0612ac2e885f29f97119c0844fc98022001a19dc337067614141e14fc7846207f27e2c28304ad15e62bc83249f870a0c07a46f18de218b6368862c9f83113c078470d862e00341ba83388c9f1c34368864e9f7f143c1c44fbd86ea0152779c55509f91a2e18b8ef28b531a2c2d44fbb855a079a7dcc009000d3ede00684389f6b142419d4689860a03f4344863f8df618fa314c63f0df618a27d9c05d000d3ec60758f369f3f17347cf462b8ca21b2a308c6110c5519463878650825b04b40034f979f2e1ae27d7c08d000d3eb603180068cf7004419e42638cf6098a7d5c0ff01e53c8e79183249f530e0419c4fa7864e3e96791818a8c5f016c00346158c2a18ba376c3230af33c8c0c445758c221bb22a0c57909e615d229fc54109e214fa334c6150cd13e8e0ea819e9f4301840034f9f85a217ca383c6f70e0b1c1c3824f9d864e3e6e34c8f998caa0632791c65d0d2f1b1c34b465f8cbe3c8c193467b8cf63e5e37d87089f2b09d412b4f938582096a7c8c05f000d3e3e162825a9f1b016409d4f8b858a04ca7c4c51306b13e1e0b081349f0b113c1ac4f8380b2001a7c0c26103190d6618b83589eff04940034f7d853a095a7bdc2db04b13de60bf82db1eef0bac189415582fe05527bac29d052e095a7b9c50903413dc628181a08a670ca41c2452d8a5a14cc27e46878d0e0c1243ec2f304b516062d085809087210c040807f1061210e421807d10f93dbe0eb81dd0a2206da7b6c31506753dae17a82ef04b51be60c781dc8c27193c15786130d011b4e30a86d28c1f183c37c4f6985360a5412b4f6582fe3d9235bc7070d6d3d9e0bf84b902a93d9625d81549ec70ca421c46438c8618f6380863c8c8b1bcc3224f618a020cea7afc22f03f93d7628b84fc9eb70af47acc27f04b53d5e3e585cd0f91233e46783129eab0b6412c4f538df619ea7a8c55309f93d3e27f84fc9e9b0b7418943bd8a0e14241de41078302041a0b4c17d02d13d2e2a284fc9e9324641894f47930e0c4a7a2c54b1e653d0e2dc8c3a9e8336146c1c5b51b053cfe2368f369e7b09bc0674f3b923a0c4a781c38f1e06079a79cc4b70871042e0c0847102153cde0c0810a9e6b05f417781689e67144c27e4f3185260a1a797c3190aaa0e92796c5531e5919f6387867c9e530c6c7944f2d858607f2795c54b09f90d4618b83508d170c1437686ef0d15157e30186070abd3ca621484088dd7138435f870f0d951abe375870f0d5d3c9e2af86ff8cd61b6e37f86da9e4b3c0c1c84673854e096a306c60d0ce53c8e30686989e430e4c78fcf0303d13c7600780068d4f0034003466f8de61a9a305c66f0312182c32c46558c1a197a304c6090caa063278dc18d1e333c2c33546b58d221ad278bc13f023a02f432086318dfe18c278ac13f0239033606680069e270dcc29b4f1184460792787c13f01793c3600381ef03453c2e37f86548c331bfc30c4f09802210a406b4f078d520e4a782ceff06453c0e33886a98d8e1aa2780c391064e3bfe35186918dfe1a4277ec3c90b013bee10483ad1df304fc03a4ef787520c9a34dc7010d353bd6379866e9de7113c20546638e02198a778c3490705) (q (ReplayFast.packedGroup 6 0xdb42eb83250db214a27b8c26f1ee1460e1598312a30301640b08ff122ff04cc8bec4b51fb145ee1bd8354a2f3095c16b825aa0db13fc8365035875640d28bbc30d052606840cd8507043118a612883f90b4d116e148845f01fa18a4053445788b6139422b5175862e0c6426683e8a2e70c5418b84ed070545c62318452a2df135c0b8516da2de096c79acf3505de05bc226916ca2df0bd4884816f22db132c205516b88d211841ab421384260c4a8b4c2f7099e18028b3d0ef06b11b6634b86d8a2cb01741ed83a0a2c70d642ce854b21d9458628b90fd06b2457e23183889ff714547fd515d875a0e428adc54d07c20e82142c285036d456631d8698a2af06d417982931e994556054804ea2a70bf426b816ea2a314440e482990369453e2838572a29b024c054514b841e0f128a4c46f08d63ed28a3c55505e60bac86151458aaa44a4797835506b244562629114a28716842b0514187560c8a853d0a70bdd44fe1d59017a02e0c9a89ec555218a07e41768312a27712ec7ec513989723f6289bc1a30536067a0e8c00b03a2068289ac36d064544ce205840908c21162325c64b0d5544c600581c7225544be28a823d036d44b625b84eea257067c16e81a0a253018c1d051279fca071c27881b4a027002c8095125808e0432891c3630645166e269859aa243072c0d8511f8a2e06da88ec4c7099a102a88dc497081544660fe82d903f1445e0e781b2a22b118c7ed51118a2e4442889c4b3077d44460d9910d03f9443e1da837109dd44360fc82eb052a24ca885c1fd126607e2884c2f501da13440b850c58aaa4312499c2d90625228649988a12207060c0c09102a20f234c85f88c89233253409f8918a207002c88150bf82fa060485f510582fa05fc1608132a207071c0275101830605f487f4f3d801e05fc0c08f3ca1ff08c404c47cd86b6015a13cc2790f991f860bf818101a11cfe0c1817d03021f8439f807f0f8543f628b8354a1f713dc27885b10ae143e60048505085219ec7b6840708120dfc2628fdaa1ef118431550f5892e0e8a879c3a9071d3d5617784cb025e05b2343c4650bbd0b9616e8f5485130b941448686a1e303a408450ed899e43b2877c09f013a134407682f500b205b2876c2f70bf943ae2aa90e983fa07e416c821aa12b0edc84a4801805e01c23bcc80100d201b43bc4801900201ac3a645658aca16142d750e780123f62872c20720a23ff40f250e388e6177a870c4970811437e25c84089f4b12cc25b84089e9f16ac2b948958a8a3d3a436c1b3036e0a5418946e79f4a0c9236bc3db074916062ad88948a4b168429285810dce1b5a401c49b0269044643688030222209a869d0d3100543761038f02a1b701fc03e902ea1b3154c16381faa1af004c0cf50a58aa6429286ac05f0275434e0898826a1a31b6c35150cf840e40ba866c4f51f05432e0328006a193103c19250b7843a42da863c6cb0ac1431603181faa187018c0fe4fe580163f92860cf1f071d42fe14180eea17b09840c550bb864642e6348866aa16f0f1c79050b586364262859c54309f940be817838ea163152427e50af8a924262856c04101353e6e7cd8322a157182c0f350a9808202b2853c7050d893c1e7838670a14b017c16381fca14702641f650a184063c2c0c4509f838e06ca84ec131000d426e77a81e8a133141c27e509784ea096284ac5470741166e2cd8600a1270a642ef509182a2055416f80d4a11f12e416d8154a11b12c4252508b80260ce2844c2e10431421e02682a102194216234846106a1420e48184eea103126c204507f815a026a83ec01b150529e600d8a789477006c0128a3aa0f70f241c750798c461aaa83bc0ef08ce043283ac3a9064e41ce1c89071881a11d4204506f84de0962836c50d09f941ae24d840aa0d30c6c7c150678a260d52832c8e506251abe1ea86af0b4d418e2eb8528a0c3103c616505f875a0ea4582505d84d6404282dc51120b51bae3758480a0b707240d950598cde0e4282bc13d00e941561f290538b661672828c20700e540be81786aaa09f13c41aa4f6187023d82824c44f20914136193840d081114c6298859ca09708740f4504986ae102c1bb903ca08f10242038445207941162f582f71fc1410e14c85dca083196477a81e6a07f109c20446fb86b61bea81ec487092213ba81dc5a10a4d40e62ee853ea06f03ac02a5035864601cc819c6230d3140c6782838ea05f18340f2502d801a0dd47b6468f85221a3a815c50f06e60d52814c22703c93d860068f60a04f143c8134653803a28d2182c6530609409e1b98356a04b14ec29b90238546408623285dca03f3c640f2501d862a140427e501b81fe40660048054a02f3bfc1c7501588ea0e42809c1c70335404615a825884e709cc0d1500f854e079a37bc6f70e0a17ba806c2f502e1402e0528072a013081480146fb8df60d52803c3a9200b1044193500383820622800c1e7031a1b5615386d49fff11d42f54ffd8c4219c27fdc23d03653fe60db81b5043a06e430581e49fef0a9c7eec28304b53f561418f8e9f7b1a5436585629f3f07940dc821d0365211616c82188e1f03fc0684701840e0eb42b146fb878e0e3a379c2c504b11bbe1ba80508dd30eb41c746df8b3a167c2b046d584ba0962368c2dd1fa90cee18a833a8d9f018442246cd801a) (ReplayFast.packedGroup 6 0x16e466552539d0a13fc74452518b722a22927c5b91ced49362dc8cd8a49716e4682524988363b12923c2c303f531662dc8c58a48b16e466052438b72293a920c5b9152548fe2dc8c8ca47b041c02750c7a18e1a5291dc5b71cb148de91b8ec2a47316d476846b58d6a3b4a91bc5bb1d8148d62db8ec88d6b16dc7674401864e1ad420050598b72391217cc2f902d9401e23d90070752416434a523384f606da083c107021211c40295231898e42322c8d17b039e06cc0da91ef0b2148be27982b904b60bcc0fe522d853a119c79b522b88c210e2914c2dd04e9489e3658658a3070bcc7a64b69a3062da2912c2eb244948862789220a44b0bb488f522385b6054a910c44522d6101a315c62b0749487e27184e5087148762eb8bd4a43709845f75219852e042290ac407242a102a90bc18102fe033a2c8c3490a7e16442d75215896210e2909c44506ee441288ed11d07d1484623d8390a41f08cc0d9520d87b20e948d583a0a417088c5db520986ee11241ab5207896212dc1d15205888e101a901c2c304b1480624b90f521ef43dc1d251ff896213ba8fec37b06ad10de1608258886b10dc2748434a3f744541d24b6996d2106c5f2410b9e6e042c8fcc46706a13cfe0678f3f01ad47de3658694a307103c2088b6a8d1f05e4347445f82f2117a2d4c17b0b51458e1759182a093143c82442cb8a26458a144c2cb051144f6031913ca1d7018c8755111a222447a8bbc29522ed464e1db9192a3b715248ed51eb8a0a47aa058c4af016143c614b90f0a1eb154487a510180b644028fac20703c943fe02d90fea1ab0b0486a46cf86361b3a8f6c55523d946c617a91b0a3e70b8489d51ad80b646b2447c05d111d47c628b8358a2f7143c8bd519f85fa467a8b7c2fd22dd441628b8356a1c7017c88242a5854a438a8a4c315229147be2329042a1b3017c86c50c38aaa430a843c471210d422e284908a9fc712e47f151ed80c60e8a7aec3171eb947ae1db870ca3d3461c12b51e784b60b5c13a51e5856246628f1c2f3035608fa8f0c4e70616143430051df8b2a18028eec615014d1a262c785b088bf117c14886888b5309441fc85a8a3b7083c0fb51d982fa060407848858a2a1802426c50d20391e560c1817d109a1e5403e8884a0db150c83651d7861608fc28a82448d1f117c347467d8cfa0aba8eac21d0131166e2cd8736a3a70f34113902ea3a308740c1817d078e027c04088f6a39f241401488fc8dfb1bf42ec51cd89ce0c2c30046f78dee17628e5c5530bd514d629a85b2a393154427e51c78af618028e2c4e7061618042fe854b0bd5470e2cb8600983f12d40a94c17982e307c2088d72982f103c2098c16a3830acc12c51bf840606223f5c17702f605d43a380490fd546f60bb817b00dd46ee14e80c5237311b408651b7846206ca8dac123236712d40aa51b181da13440b651298aaa44a28d7c29f0bbd46b62a7823903f946ae7c4911520cd3c6e78d81e6a35309ac12c51a7801a0cda8d2c6c90cad19ee28484290cf5468e1ba8356a3430b048374f8780023e1a400c8010175467e26b85fca33b002c317519b8932102a8ccc2350625465e12c829304b53efe27283591f7e0d4a87bcfa5081643dc20451958a9a0e927dac3151f69196e1018f0f031a18dc32d5193a12a131c1d151918a1e0dcc280853aa20f08240c4508380ae3f06028800b03b123be2de88ee940316f448949f58b7a16e450049f389d6407427e84ff078925960c1817d0135257e2db88f0919313b40c18181009e015c0068382911f060c0be83db013520e64fa85bb13e51f7648a85b712211f664b285b712bd1f5646085b711791d362dd899a8e6f06ec376464d8bca158a2cdc95506c6228a2c2c17d03023f020cac9ed0b6e27a205bc14502ba194432640b589da139c275908308222422058c2d50bdd00be0c1817d005e1d740bf87eb0162065441c859b0e6e20740d588310002026403d88c2805f166c06d88c902fe060c01787d50e9900be0c0817d0b36036c46480ef04ee161446d80010622060c187830b016e1cdc03c802f1186226c04c800b00ae002446781ab118a02d4469866103511f5685f80b0816b1a447858325016a062a39bc183030206e401b80571135166e0c0817f0f4602c40ca81810fb2060c39b817d0f7602dc3ea81af034a13b4273830b217e441c47787dd08b2166c87e47dd83021f741ab844311bd06560be818104ee03bc464817d0302038c07087ba8163060c0c088d30162015c00d889a816f00040c1817d111d02c64698311061e463446280b104ee095c0ca8274816306e4000818302fa060405887370f7602dc447c21d00fa026446140b78b0a236c188830f0616006c44d800b119e06a433386610d2e3c2c19280b7031502c60dc858511b613b4188817d061e13ac1858181016602c437388cf0016065444d888f01f210bc46480f1089e463e01488dea31b0c44007800903ad1616006889b06160c441878013119e46340dc81bb0b0a234a8c6c00d11360044462918d01f2003444d801b220d4636006889b00260c440c087cf03ae42fc00c88c88b0b0c2c188830f0026233c00881a50006139c8c681c111ce1444280853b036613f42c28600a31b23140c087cf01f2441a8c5c25301dd0db61b68361115d462614b81b4a30f0a6c14981b4a30b))) (q (q (ReplayFast.packedGroup 6 0x5ec9118499092612244d280710756267c21084eea6970b7c7ec52238c62246c094825d253618cc31e825302f205d413b840b0876039c49b80ed026e437e16f91388c63246c094825d253618d4322817902ee05d44a7811908ea102c20491b11f961e5c16f8152825305dc0ba8259054e04a44a781170c8218c49a59223096a437a9a5c91b02524d348d8934aa69b246c0bc817702ea1e5c7e5934b880e1034983412984b20c6c3798129269604c409790f9000d4d2e876840a825309648e081292272102287cc17902ee05ec0ba8797007a1d1a7d8c2971f614276004909c935b05cc1d583ad133e43e44d64f7785263dda8c1c293248e460c79652c7a58e07927b3c0cf1ece03529a3c2a704b14d169a2934719b94d2628784fca68f002c00c8a96a68b3f146e9800b00362a5a7d8c4671f614d0e0628108a68309fc141816ca67f09ec8904f5f8aaa018c15c8f5ea45748ac2044f7380263dca903c27f036118ae903862aa67b018c2aa81f8a4e709ec99d82569e63096c7988258a0c3017c9398132984f309c6dc8dbd0826308a613d33d20c2309a99ec41b0822375a99dc27d053a03ba99cc45708aa118c1aa533782660bd412d528981324a2404e5335843615240fe41538972054a999c28303614cc6160805f03e94cbe15c82c30bf915961798312833b0724281819d0aca416a87bc4f721ee0e8a315c4610c554cb62588461098a13ba994d3291ed94cae1d58390a6530cf488a8408a64f131c277512d9eda0ce4230912ca64b08841138dd4a57f103c95f53238b7a2c72990c5bf16bd4c7e2dc8beea63b13fc8e44f7183aa3dc298dc0c722754be628992f8a553144c95445a98c0e16a20e6c05b0399164628b8590a603145c98051c9863247228fdc05d23f5012e289804aa4031544900420d801e0832959c31b1ea1491e2a99246a327151c8c946ef801a1bba930c061256548260309260856f017c15b51fd8a1e48228fcc50f23f911c623891f89f5b0c647d6515f8a2e457a888c03f03b94406880805b22214c661ec8f88a21b440488651578a06455a232c5110b2213fc288917b23fa0dec0e784cd0a7a119422a53178a22073c0da41cd8aa614440e65315862e3ee2989cf3709d20552988c5491f8d4c3e00581a0a61b016c0fd510d80b64432975c05d07b64baa980d17b06f6073c0049300a6170c647d9530987b60d625bac02116e90afe2c3856e839b44041188fc7236e07e415f81cd12654ace2a892b2a4c31544930530782ee05e405d45278afa149a8abc51122ad4c1628881cf236d0ade2a48211056e07ea981c5b90b7a353a980c1b3229a014a97fc4cf0bf1457e1f28ff30096457c1aa52fd8b5614ea97dc22117c50bf617e8600a5f34aa42d592e0a5ef0de41a952f587562c22979c4a123894bc60e4819ea5df0eac1018f2495c70eac5715227a44e0622976c189034e079237dc6990d561bea975c35523f60d62139c5bd0b72367a106c20d04e544c68819130a3f7223c1ed91fb22c94ba623e8390a26344c484f81c7036a0684179918706254b9e1f2917a8df70ea437d5157a0b607240d09157033d4b968c38f4ca5c700640128a5e85e30bc430052e187ca08f4165912ea22308c4888520d8a9a483296fcdd90b6a375a96ecce725b716d467252d99c4a16d471152d7969a48e62da8b4aa46b48d47664ed3a4723b4a96acc630b6a3182768cd3d0b6a34fa35ac6b50b6a16ec7684ecb9d9616d476452d39d3e4b462da8e9c9d433a842db8e9c9cfb39ec27f8e7ca59f1044966c47b1e01181623d83a91e01117e302845ea59713c42c8850aa5930b6c0a752c78dfe158282ac5030a0e13cc278823d20a92a862da8aa0a58b4af492e52c384c2106c8ac52c1840a07928acc3ab22b13e7e7cf91bea57f106c61c51a59c5e13fc7144bed97da13fc5f5503ba34a40ea95ec3a9256d4aee1f184eea573197495bc6970d521bee37d8322a56b156428552b3893a0e8a958c5b91a594abe10492ad876204fc8198326a557431c1934b6b8b722daa2c8c59123f94aa611e81dd00973fcc1f2823d225e3fec877804b06a94a9e179823ea54b053406952a38b6a396a950c5b51d8d41e61d68efb20f20e4294fc5b91d4d4a762dc8d409dab0bbc0b64e5f8b7239826cace5f0a02141476a4d939b2a141c27f8d929dff3bfc7f34ced99e613fc676529b82ee05e405c52999bbe13fc6ed4d959b2a140c76a4c679c3a13fc70f4c6598ce13fc63252979d4e13fc756529586c2384a949c3b122b33c3c8ac8326a523188432e528f9b2a14146b9528d840e079a819d03300e94a2e27f8b509f3308247cc528989aa05b2943ce590a023afa942cd4109fe3512941cebf09fe3b12940c3b1041201d293fc1bd237d49f61038ef8a4f7080c7c0527984c2196a93bc5b915cd2b462dc8ad0a4eb053c16d927385c207ea938c4f3093a0b1c2f55269882249a2937c411081e319a936c3b11fcd49ae6d58209160549a62078c3aa4cf00740138a38a4cb00740138a46a4c7076c0cd4c81804e3202930c49d0749497e1028f1aa4bb081432e86711f3e06225d3c02300522e9a72fce6109fe397a92dc25d0315443627984f1046221fc8db910d1f8d14c627984f1047a14c47fd41dd836606dc14a81dca4b30144027835b03721bb2913d2270ac1495e2078578a4ab) (ReplayFast.packedGroup 6 0x10c065817902f61c44095821102461d042e6862f001a07f22e6c1ed008605e40bd8711024646c42e7800d00123f5c25c85cc8b9f010c0bc817b0e22001a091c123096a156e7eb80068423032c02181ed05ea04ac0bc817b0e22025c003800d0416048c0fe8740841705bc2718fd683fb05e40bd872f21b2048439a90c50e8a0f042f387390aba27f2095c09703da0bd4021817303fa013c14a812a83fb0b84005821a812f07b417a8043019605cc2a4820b03fa07ec108831305320a4c14a855b0a3e17ec04b8009009d025e8da817902f61d043a1873323e63f6439c91ed09c612e40b8873d012e173c39d838d13cd17ee021817902f607b417a80cb041615240fe81fb042205cc18982950ab6147c38891b501da3ee4027800d1fc6173620287e90e79156e0bc817702f6147c394420b819615240f6804302f205dc0b9817b041608447bb85cd0ab61ca22e6c12124ea163e847800901a9156e0f682f50196082c0b9821106260a5414c8f77041e010c0bc81770e2e1e7c3d687990ab646c40548091000e05dc0bc87a70f56137c26e8301005a002402087a306a6148c1a0892106de25c413086830df9156e16080ca8417032c2a481ed03f2082c28fc08f0151082e2ac804309b60c0c17f817902ee05cc0bd87290e5e0b6c7bc8f7705320a5439987430e5a061c10586750e161b1c3a241ed83da156c2ac8179008605dc0ba879705b605ec39580cb02e63de47bb8299052a1edc3e487b10b1e1ecc10785cd0bf6146c28f81bd0f8e02a42d88ffb0b96265a2fdc17902ea1f243db855909ba136c18087cb0b961b1c38385d88b9b172c4c0458f82f205d426d830305fe061c10586750e161b1c3e5455b82f2010c0bb81750f2e07b416d80cb0ab61ef425d82c102a9156e02181ed02ea05e40bb879705b605cc2ad87b304363de47bb81d10532172c28489fb11d60ec44e1455b808607b40ba81790f9605dc3cb82db02e615747bc8f770532172c4fd44d59efe423a0f6c0cb00860bdc0ba817902ee1e5c0b987b902d213542c787cb0b9a153c0f685ff0f6613242d787c50f8e179c2ad89fc8b9b010c0ba817902ee1e5c2c787cb0f72032c17b81730b9a0a6414985cb0bca280a2c7c4d50196010c17b817502f205dc3cb81730aa607ec2e681ff05c2086c14c8293052a07443d88f7302f205d43e485530bc205dc3cb84dd09b60c0417f817b0f96172c2f586f711d6270c8d98523206a49c44f344d5808605d40bc8173019605dc3cb82f702d2137426d830105fe15642a485cd05320a4c14a87c90f6213542f087cb0b961bdc28d851f0d121f1a26ac17502f21edc3e484dd09b60c043e585cb0d8e1c2430785d90a3e1f1c2c785fa82d307f40fa84f30a920b8410d831305260742021c2f701961354021817b02e605a40ba817711f21d1c094c0bf052e04a2319c1870c6523e602d80a88c6724c400f88f889ab05cc065804302d20a5c0bb817509aa13ec38d8f790b9b04ac0fd44d581963ee402142b7817e09620b4c0ff05ea0adc0b481710996017c1608259017e04e215bc2f501fe0a5c02d82b70b9a18cc04e84d511fe05b2319d19923ca09b412c42b7801213ec3174043852e05cc15b82f521e203a4272817102da23fc27d8633008618ba47fc05b058209647a681fa8c6713dc8db82868b9b016c047910a856f05dc0ba8633056e173447f871b0c5e02a247fc4b902a23f6402f82db000e13ec83045cd82ee05ec0ba87150e8e001c25c85cc856f05ec0ba800d0016010c01e90f90ea63f8c25c87550ed2439c7eb934b05b60adc3ac90c50782061c3af855d12f918ce7e5817b02ea18cc006803d11aa1d8a321c17b02ea12ec25a875f0ece190618f83fd137518ce0bb817b02ea18cc3b187f10e4a0124003805f00b61fe432146338c823f2c20387e91eda0cf4024863291ab101c3f447f99f96054425a84048c833f2c0bd817509ea18bc203864100be190c1ad80490fd61d8c0a7815105be0b6c25a87590eb6472c3b487670ba2179c50146438c861fa48d380a90c651fa63f489bb1252106c4f847e98fd2247c20989c28fd3103c208892e8c8705ec0ba80a90ec5190627a80068c6705dc0bd81750e2a1d1c00384bb0b9b017c0a8412d8c3a18d2095c2e1062504a67bc82588237145c89840cb819626a42dc89b0819709dc094812b129e046c134826d025a173406591b3081117360bc817702e605d43cb82f5062504b60bc817702ea031407f8407081224dc21d847501ce190c08c411b825604a400482590236102406b82db2365046e094812b025a26c408d840b23de173208dc475129e05d40bb8259054e046c32086190c6623fc004908f019e03fc00f89368c67002418d817702f6001c46a805d00e226b44d2412d84b200248d8840b080e3d5484780ff019d04ae0948009063604b412c909d081610244d891ef0b9a04ac00345cd82ee05d42e580c10fd21fe42e687f68b9705e40ba8f570f6d04b6094831b02f205d44d88631093604b431980cb017e101c3e087cb23de172c3e4463382f205dc0ba8797018a43b4203412d801204b2318c2530816102406581370272016488441298252097448d817902ee05d413b929b0c6618f4318899f080e102421d8fcb0912039c9a5893701da1e5a4cfc91b0252097494d863111aa18d430e817702e6)) (q (ReplayFast.packedGroup 6 0x1e5c0bd8729011e1e7417a804302e601343cd81e10f4202fc18982b5233d02fe0bb817900920a4c3cf804d0f360a543cc818702f61ca40ba879701121c5c13d80c1000d013602181df009a0c3405f404d809205dc0bc81750f2e0bd40b982e50625012602482f502e6013414982df0625039e0058fec812f047c0b7404d809a01247bd82590242025a060c00b12ce009449840bf842a002c8bb404d809202fc026812104b102fe05f815721e1013602482f501d205b42718151017e3dec0aa404982f205d402480c1001605ec395871904ca0132060c043009a01240ba817903be039c3d980c10e323dfc021804d009205d40bc81df01ce1ecc060817b0e561c6405481271f19039e1708214818305d40bc817b0e5600fc3d880410f760024006800102e6107c060814b05b60b7c3dc813b0f6e07840c387b5122e45343df80e70f824cb43e18353068225c2073c17502f20c7c20887bd12ee12641df40c182f205d40bd872b00821eec00490e7227612e43de831f0f8101260268043009200240a480bf018205a40738259024a04aa0b4c04902ea05ec38a804d00123dfc15b8048825704ac0038319062a0efa073c1df03da07f2024c0e7008e00f4026804303be082c13181690092066c0d08507211105a60ba84b91fb20b840f681688093098c10580e7009200f4026804303be0a648d391c122750a667e5817505323f64170871f1056049c20287e885333f2c25d84b50296101410a8175105a2094413882f0c8220aa131c29704c5082e14b820b04c70b7c0ab8263021109967c180a884c705cc1408312841701348e080e7009a010c7ec913b097204ac0f6c059015104a633e870281cf0a5c0bd817502521d5c07381ec824f049c00341ed85e605cc18941299f960134021817b02ea082c0f6875d008a04a20f6cfd9097244ec1ad91a703d9082e17082db0eaa07843ad41ed82ea05ec3b28fd922fa12e43b184050c8504a60ba817b1f961d9438a810f09b60bfc26c8f7f0eb60784105875500c2049c17091f30ece3f643af84b90ec610143b483fd0bce238c4ee8481075a1afc38185f081970bac143404d8086077c065804d025207f40bd8175029e0b843aa871f03d907f60ba8009017e05a410582e1008e086410a8507034104a602680cb0086077c0bc81750e321ecc170814f1e3a0852026c0cb02f205d402682df02521c647dc814e82530b7c05f814e809b032c0218129009a3f5c0a880c10416012409581fd0632001a105c17b02ea1c54003404d8252032c02184b90976082c0a6812b0099082e25d84b90252032c021817b02ea3f2c3fc812b0e2a1d8c3b28007001a0114321875c825707fc0ba803d008e01240cd8337083e04ac105831f0e46001a105c725000d04ae39080068253032c021817902f605d439587b702521ee40f087b505e645340958263097212ec3e0820b0f79098e065817502f21c642ad420b82ea05e43e587190aba0b44381870b0d7e1ab42ad83a702ea05e43e587bf09be136c26c814d096a0e7c3e2838d0bce249423f8411076504ae0ba81790f7e05cc7b291b306261ef41cf87c505320e342e589e682530b6c04b40cb8256010c0bc817302f605d406581290e56022c3da81e10f720b6c7bb80968253032c0ff812b00ba00040218175052e082c045804700923de40fe82630252053c0a882df0972066c19b8265083e0c7c41e81e11061107e46c820312d9099642081e11069098e41981e1107d082e065804d01cf0b6c131404d89ba136c18082ff02f605d40a78155015e02fc06084bb0eb21d8c3af87690aba174416887091ea61ae4132841f030e0c7c3a9804d0eb9032e021817902f605d4073872b0eaa0b8406540e78002010c0ef817301ce0b8410a917705ee0c4a073c12b011a0174000817902ea1ecc14b80491ef2039c0fec4bb02a20efc060833a81cf05d40bc87b3025601740008277104e082c07381fd01fe053c131c2df04b1039e0ba80e710510846284819e8417232c4ab83ab075a254c7e9895c83fb231c49f83ab075a24ec7e9894281cf009c01280e7237a237487e88d081cf05e40bb81750c36187c31e864701ce046421d838d06a6272a0f6c03d000d04ae054812a82d31c7c003412b82d205ec0ba812b1f96053c0a8876505be12e425a87690eb21d8c3fc87670ba20ff44f8412b82f605d4095875502d20a5c02181df001203fc05f81ed23c61d5c0f08f790eb507b60ba817b0eb21d543a9819b0c6504ae0b4804305c202a4065c1df09b60c0417f817b02ea053c8d980af017e03043b387590ec61da42e8812b0eb60bac16485e1019504ae2e884db06020bfc2f380cb84c617ba04bc58f029d010e0658043012e016c095816982ea05e40bd80a90e5504ae065809700b6017c8a9412382f607f204bc043019605e40bb817b03da025c091872902d2082c047812b214a43b2105c17702f205ec021812303fb02a4394416983da46c40bb817902f6010c0918729012e032c054812b82ee05e43d5817b0e521c5c0478091233a18bc87587a7001a01041e087a306a61e941a088dd13a60eb44e5412383da0bd40658173024607f409580090416053c04782db02d104ae0fe812303da010c065817302560b6c0a78f771ecd04ae17a812a83fb07b4091817301960bd4090812b8a3e05a2091c09703da) (ReplayFast.packedGroup 6 0x241220fcf0703c9101677a934703cd0ff6488841b11e50f5645e85b5117d0d064c785b913310bfe4c185b513090a6602781cf07050996273817d02fe13ac09a8133058e127a10dc30f042907be2888386819b139c27581ef00be4bca042c2650682018c18c831d09d6452c273818302fa0c3c0c080cd010a0a648e28f2f03d60bfc0788099043615b41ea83ef07fa42c21eac34f21610bfe0c1817d01320bfc47e802511e90bfe010801f12690a66132834100c60c6400383d5019a09941a08395010a07fc1d380090532018c4b281830302101402b81b90312197434b832708360bfa202c35b06461a6432a8f8105fd0ff618885130a1a076446443d5863a13ac132914b06820e54042896900c6259401088fa810b09941a0855500c60c6418e84eb22960c3c185821b0ada42c41ea85151fc20e9203cc18302fe04fc03a861f0c8e046403c80850e9d0f560c1817d21fe139c8588f5d0a2a0fba066c2650682155418c831d09d6452c0ff83a7030605f418780cd043615b420f83d521fe0ff40c1817d21fe42c47ae851104161bb419181c10d2a187421543d587aa018c18c842d021e139c2758405094510b624b801b0e9a2672215c8e72016242a20fc341019a0e54132834100c6060c0be842b21fe107c44f442b830605f445380210136227a20fc31d083e458401188ae883f155418c851113e50ff600b88fa87ab07fc1ea90e307fa005c47b43fd830605f444790ff07f91016273830b1e5a470c7a843fd929a228c2cd894a87ab438c45143b3920a007c49e436f84ba485a1a0c31d09d60efa190c9d70b6e0b0c4ed40cd84ca47140f781eb063a13ac8a581ff061e086c2b68f2f02fa0c741d3818301323eb400a8859064247140be831d1f5a00540c18099063203342048340864313b41b7831d07120f1c0bf84eb0302034c206842f081610ec1a7820b005e0ba419086930d2a1a6c30e8347201624121b7c4e70a1e14341f74341863a3eb400a84ed062205fc2758181085e034c1298f6f03620c061808290856f103c7d3429194022422132c31d09ce05f40bf830f09d60c2c10c83bf0ada09941ca8397238a04d416491df239109960c1817d0522000404d830f042a064413282190ad6159c275831d077e13b41a0830323ae0adc28b8389041607b41b6c9110b6a244a15bc4ed06220ada1a0c2910002060c0be809b04ca0c7e18088fd0036227a180c0170042229a148c26509d60c741df8319061e08642b5856d0ab213b427383110616001c01e839900ba471416491c923ae47841c485df063e0a4410590670c010a4618881db06020a4218fc4e706162212181c31921310c06185823f03da23f448581bf113d07b60c1817d03d90ba627683110bbe060c0be889f116e22fc45e85d70f190a460c1817d02fe060442d87cf103a1fec42f885d0ede21443038251052212bc16a83f905d21a3c2d484bf098214741ca8856856f143c1c2903884cb13ac18e83bf074e099415b42e187c2090215bc4ed09d60c7421c830f042a440c00581ff030605f41858181056e0b841ad83230d2a187402781d50706223c11f82ff08360c0446988fd00e601e403d88348603223c01088c300ea04fc01e88f685ff2664010891085c3002c168c1830302014215bd10305330c44187830b1e92008401488f3111e248a132c30f1e7a0852131c4390811082e1b688b706c627420fec9d90b6a275a0f6c84303da1e04043875c83db060c0be878a83c3139c0c1817d0132026c11e83e68387251449c91d311e906b618b8f32834f069c48788fd04460f2481741a78796474c81782211329061e0c1818124b105ee215842d09dd05e625b843282d7099c12b4169835a095a0abc25b05da3f7c99980ff1edd05461c8866f0c6905261d58f0082130304084412b802624cc0d14127a29a015a092c4c90815048e205840908c2133422c412188b2485208fc5df0d0e03b6235840681d318047f084cf08150306233846d080d02fe23693428123118c77840498a063e8a023c5450a9616ba021c2f501e605aa01ec3191f4100ae02182f500560a5c074828702f605dc024802b0182010c02380e90122001c0068009007a3f2c878846d11aa1d42048c2f500b2135c0b6404789f21c4c023808f0365010e060804902ee05ec0ba874721f21c6c021808b000d010e0bb804902ea00ac0bd8747008e1f8c3f580bf02ea05dc02480c121f205ec3a3871b01da048c358804902ee05d43f3802b02f61d1c02387e301821fac03b804309be1374181830109b200b404881210d4219a40e18223023e0f52091c17502ee0124016802b018243e43f5817b0e8e011c3f184df09ba1a7409281230fdd04960bb81750e3605ec7d7874682470244090c11f017e0dba08fc297067e0d043f980eb08ce116422b8287098a0bac204934304b103b67d787ee818301240bb817b02ea03040548746818300ac074916e817f146c29187f708e6424a048c17702ea1f8c3f381b30a2a14442d887f50afa14844fb404d8a0e067a015c17902ee0124091817702f201240bd872902ea1e5c38b804303be00b403b808f012202243ce87a7009a03640768fb9000e1eac005803f00821e643d1835306822374490897104061e6c8de8215042e187c16e85590c6e1ebc3cf9307034e00ac38182d0809b01240bb817902ea)))) (q (q (ReplayFast.packedGroup 6 0x128424f8f8b00b21a1a33ec4750cf91a262de88e48d0f0d0401082908d0723bc472467d87220e4c1e381968ceb19a42c281fc8cd300a4321d0bf0ab519060c1817f0ef2203c3c4806710dd18f628192f08c67139c275805f1f5a129230dc55303e208cc822429989da060c0c08299070917fe288901c8bf70d9c4c845e78622060c0c090828bbf227c1b3890a8b1f018409945258b0a2762290c5670a4513e600084e702fa05fc27591c502661282240c90712023fa4486421b875a088486741ef8106269c4c689e113d227b44708221040e17b443541c392be23b20cbc18302fa065c0e181ef00da1d54043877683df060c0be817f0e96021c3a341c382fa05fc035807f00d21f920cbc19100d2179a0c8c18302fe1df4036874e8263139c0be817f09d6001418d849f026903e62d092c68107086c0419103030605f40bf80f90262148c02c8099013604cc09a90bf043a0f1c153847503223c8449c8193803222a20c8c0f90262148c0c8821b20d2065c4f585bb268904c60c8831b010603e410d910303fe13b4273818302fa0c3c79e90bf0b96064c0f0845904320004203840b0a0e166426f8545081a11d409883e703de48540d0809f067209740d783a704b60a9c2908f250bbe25020c8c08301f2064410d819301f2020c10d84e7061e0c2c0f08005043216643004193861e0c5c28b84f88323139c0be817f09d6148c24f818f80b204d207cc08301f2145c18b821b061e0c2c0c781b30b1e09120c7c1c3010603e428b8317217e086c88184e70322064c0e4800709fa12041f690fd06b6177c0c7838d0032151445488bf116e22ec45e88b9079a089c2eb85248bbf0064459418f80321f5207cc083217e086c0c280f91142007449e40f984363cf404190bf031e13b4273845907d2440c01380f88b2722fc215c5bd116903e6457890513b2248c4e780f908821cfa0c7c083217e086c881818f0b25070e04190bf08e5063e10d8f3d09da13ac04190bf09ce1164203840b07d2177c21c85090636440c0ff818302fa001c098818f09ee14548eb81ef21160e9c1c6842b0bf6070c221884b0f2601f444141c3838625022fdc9eb136a474c4ff418f861606cc240824482630c6c041821b031e05a412c813109f9177e18d90bf220613b4187830b00260e1410c8599048a416c10581ed0719082e30d820b136d166628a857c871b23d400c889e84f3145c26f4083810609e40d3838d127a00944c5438d810609e40d380290bf5069e27684e702fa060422980f08107020c4f585b513d1020e2ff85cb09da069c10d8f3d0b32143418885df0106000413c81ff030605f4187830b030218f414380f1087618cc4c3898b1e92266c4a688d3123219040278051031e0d6c12c82a703ce19b4338869b0c4219241a38075071a3c52320c991131613b40bf8387114e0d9c4cc85d7102118f62ff85cb034e086c79e85990a1a13c4041800104f207fc27684e7030605f40c080ef04ae096c22c825d031e0a9c203840b009e48542068475070e0ce429083a71e4918ce01481fc8c37082c4df8367115517fe2ff80830002148c83487dc8bff09e42cd45e9804226322e5c2c5093647122ccc2790b32166e0108023131510ae2cd89cd085627522cdc3cb07a2278a2ccc18302fa139c1f3830b0482027c8e741a78436020c0008279030605f40c081a701de095c0c7804f0b3224d400c88a68b3300a42c9c93d09bb00644574131826217a429141a78436020c24081a706220c2c0c0817d01e20a1a240c0050b35069e13c81ff09ce060c18583e7048243bc0d3802909ce0f9c4c68987090226520d3c4e707ce268c4e6848113a9020e13c84ed09ce060c0be8181034e020c2e5809912ca164c2cc80f109ba114a2e5c5cb04f2262c2fdc027126917c61858f308b9709e401480251279137618d84dc8107020c483827900462732041c5cb04f2139c1f4830b047e0db404183cb0b9f00844c5408383fe020c2e7807b205d173e2e785e782fa05fc404807d0fdd020e0c1817d0f0a020c3b045cb84f20c2c188830f1e8e00a44d141a784f2139c1f38965034e268c0118900834f139c13c83e712ca0c2c12081ff030605fc2e581a7090227544ca890f11d20f2c11085e68903069c1858241030605fc215848111fa230c11185e7901201a43c24481861609040c1817f090220243c285cf80d217368c788d2834f069c48291d313a9172e4c68021120d09e618782790431159e18b8f4489b7271c2de89bc84f3086c2b3852309b60c5c188818302fa0c2c0c08f3d09be143c28989f90482265449689ff0042243c04f809906960d3c000805101e222ec0ed8287128a03e40df82788a47139c18784eb0616148a2b3c4db062e086c18785cd0b96159a2e6c4db062e086c1878021132a172e289858e8b53144c2be459b8afa0c3c10c458f843215f62a190988adb060c0be83e50135159e0c1817d06160904487855d80b202622adc99b0b6a2662291c2c9094a4712290c91d12a23c5c46b451f936a16f44d5451d8b0a0a4227cc21909bf151484c44dd84360c3c84c821889b70c2c27391c689030c44187830b090113660be8181069a03c2240c22704563d1a01bc18303021f5c3c2803710a511ce4a385b5129107be2768f5d03dd119e4d985b5136910b60c1817d0f0e1e52215c3c9079a) (q (ReplayFast.packedGroup 6 0xc44187830b010210b483288e108f223c201ec5850b2500ee276818303020b44027852d070500de00184e7030605f402d8965013208e41f34003806e42fc00185cc806f000c2c28682800700f427684e7030605f4275830b030200dc07890bf0076000c04c82410ada114c18d84091f723edc0034003807a471485f803b02fa0604077825301e2000c27684e70622060c275800105a2013c90b81d906f60e04059407d82fa05fc0c7403b8076229c45f8029115e1614215403b8036156a01bc1a7006e227c85f801b11f900de0d38003006e020c01e80d90622060c0be817302fe0c3c1858181217e08fc0eb803b112e3d1c454896b037602943ba87490e5a1d4c3b6876b09520b4c08984bf049208a405b815d01f60c1201dc0030622069c85f81d7061608fc0c3807d006e020c01e91c5054e060c0c0808712d222940148221014a25cc3b68731007606fc1b98780810f060c0be817f0406079c338866b0c423c2c04388a704421ddc41187ff00d2436a043c20309ce060c0be8181014a0c0c80590030eaa1cbc3b5808704420e9c0c8899100760fa41b98640834f01f400183110306060400682d1009e0e0485f81d8830f00dc48390bf0bd101f60018037010600f48e282a7030613ac18583bf217e08fc03e818701020f1c10d81a7134e263445981ef12e9069e1d581a68437060c4d08989115625bc0f7c2210605069e18881d70306069c4b488a512d608840528782834f0c440c1830f0616065c7a388a9037602943b8419784063c0a0c3c31103ae13ac1df8083113e23ec47e8901120e240c10181bb0756213a03ec30b217e08fc2758037077e000c041803d238a0a9c0c1817d02fe01f447d8901120e240c10192ef0756061c3bd886521a63c0c000813523a101f60c0817d006e03c401e830b217e08fc27583bf0006020c273817f01020f1c8ba83e907da16141a482d10bce0004004906d026a0d0403e8959124e26e44ef89e112ea1044957407d89d613b421884db0a3e0eac10d822113de49bc4404003a17e065c01b8083007a471415384ed030605f4275830b0302000c077800b05a2013c0ea80f104ee0d6c048917303720e0c00382530b0a068c1de850700fa01dc032823f058a10b404081ef11e211e4472407d8d06060c0be836d013e08742ad81a90cce199434b8ef500fa07a44d3407da282136a001c19709da05f40bf803d00fa04d4001833f1e7a139c275818101e202ce131845280fb00dc041803d238a0c440be8181000203bc12981a30336140c0ed4003832e00dc041803d09da139c18884eb06163cf403e800303b6066c00084390812069c300856d063d000e01e91c5061600dc291819701060a9c273818302fa13ac28181a30002000c0f683bf048202641f680b30b0a143c44a86830102241c484848108f623da105c923027e237a0f6c50d1e55065e01b8083002614240d1807d807a47140be8181231500de85f82e1063e00f48e2830b061e065c03082c90aa200dc1ce817d0302000407890bf05c20b441a4859b239d00de01e91c506160c3c0cb8061059205f40c0800101e242fc18c84ed09ce0c440c182cb006e179c02781d900fa114c1c18329081101f60c184eb0302136437784df078900de01e818102fa03c48e280ef032e094c185830f00c20b24165839705c242fc11f838b09da139c18881ed06b6076c03e857b20ce114c10583fb1ee60ba401b85df120900de8e2830b061e0b242f0803708590ba64c585fb114d00de0be817305d206fc18080370c06129c25e83f108fe1b0435f86b30d860d941e9430190aa2184043882085d300a4457407da17e00f40c0817d01e247140cb830b061e018416482cb03da1544170831905d216141804037830605f401b877300fa207a174c4ed09ce114c28c820b08120cbc27e42cb8aa20c648f089f283db065c1cb803d238a0c2c1878061059215440be818101de094c000921701e20b8485f823f063213b427382cb13e6143c22991cf081214cc0f642cb82fa060407780f109ce0c2c300831103b613b41988f73076e16cc165838703da0ba42e788fc866313b427384eb08720e24204906708a5065e01e91c502fa0604078830b05c242fc11f831909da139c0bf830f09d604d400382c90aa20e8c1d291cd07b2114c204833107323cf47dc918d078a14cc836820b05d2065c2e7c18302fa06fc014876f10a2207403e8904837f06ec0df897a87330cc427684eb08710b860c1817d0616017404c809b07c242fc120403d830605f418590bf0cea00f402e809905c2026a01ed0bf007a16140598029007a42fc2c281978166008c47e40b38b9e241201ec30b217e08fc27684e70622060c0bf830f09d6060401e91d908a60e64377800b001210c410a8341032e26ac4849065125625e4110820310ce1f4405987fe87372014034877e873342fc1804303814a080c3bb41978b7a1a1a01ec30b217e08fc0cb82910cea0c3c10c8547042a141c79e90bf09da139c188818302fa05fc275830b030203c401e845309460c0c2b384d905a227d44d59065116a256c992892b014a04fc3a541978d1e0c2c85f823f0cea0c6400383990736065c2de8908832f1a24040c18302fa05fc0cb8837010221940338806810301f404088468d1f42fc4cd86878042244a33ad0bf09ce05f40bf84eb0cea) (ReplayFast.packedGroup 6 0x22bc1d5824922be081c2d888b90a8a453a040c04d00fa00cc04181730032020444d88a9114a0eac101824881030004026807d0066043c0c18181009e01440dc81cf06b60a648af800106220c3c185808111da233c47380e30cae197436486970a52170c19240e391da42f40c5836f118902061d583230d261a5434c86c91dea19bc32a808112d625fc4bd838f0a4e07a2040c00106220c3c1858181237e062c4d9825d04c23d9c79d407d82e6007c00c80250306060447e889f120e440c47d807d0002013c02881b906b6244446183ab25860c8c4798699242e195492d407d82e6007c01288fd0032227c0138905062e230c88188fb12224b0c7dc88f2809b013403e808111ad02de00c801f113d02060b9818302fa007c46190ff004a234a03ec0e300fa148c05b8173030605f404090ff032600944a6419381c601f429180b70102139c27584a5032606540c1817d21fe05cc001831106160094070899d08fa0a1c448419581c606520c9c3ab032902060b980810756076a0c8c01f11ed02060b981db09ce13ac252817302fa060404081f311ee11f442480db0fbd02060c9817280fb038c05b804d09ce0c2c8718083134e0eac0c8807d120209141f6808080fb438c4d789a7030605f402c807d12ca11d41e383910d4a0264372821d0b050646071819100b215b40f081ea8323013487181be81c70134114888f01c605cc0c1817d21fe0642131c05d22b5038e07182288437002498540e3911e07aa05bc9c90b6e2712026c0e303be01340c1817d0436148c4dc81f3016e240a119c2330e5d065e0c1817d02fe209c3f280690ea904c60b9888f004e26da071c04d01c6086c0f9819503be148c04183ab0492098c1c781970d5604c4306904a84c7060c0be83c704c601f404f8475043a3c7c9954263840605cc47d8019113e440c01288fc849305cc0be81810fa6036c4134197830605fc3c7887100ce204a098c1df0a4604c40c1817d078e065c78182070aba139c1f483ed11f616a4486423382fe06043cd80690fa508a60f987dc843705cc00f87dd009a060c0be805d23aa223c02e818302fa07a433686e5034e07ac04d8099047a0f1c2c189d481c701340b981f31186038c0f7c02711bd069e013817281c7077c0c1817d111e148c47080b780b201f404d809908ea42da026c173054e069c05b804d003e230a026c2a7238a038c0d380b3016e11d402681ef032a0eac0f988fb1e7a0ff478041f3803e05ca0f7c1730387007c481404d854e471423a80e3009a000431981a7016602dc0df808304b6096418d84ed03060c2c0c081c311b6240c4dc820303de0e441c9867d075a0f1c1e592a7035609144e089b721fa013c836838883df097430486a2838709740f781c283e3150c79941ef816611d40b98203031a1974354932b03b7007c48341bf837e05ca0d3c2a7238a0134000863309ce13ac0b984a500ba06fc0b987d9055a064e00f8914809b0a9c071831b02fa05fc09981a7009a3ee40c987d902e60ab400c88c08327064c0b9404d89ce13ac8e2817d02fe04cc25291292186076c02681eb82e60094013898a83b705f40b9818321fe007c3ee41a789ce13ac15391c502fa05fc0718133094a000c18581a72252076c798404d8616223c02641dba18605f4001825b02e613b42738183030243fc0d5823307de48541a48057003e0e320d3c2a702fa05fc09987d9054e05f40bf813309ce13ac8e284a502e6069c156801f122a223c01389da834f05cc0d3888f037f007c48041a782e6064601389a281c74714273817d02fe13ac251858f093d03860b9817d0302038407187bc831f19c4370864d03cd061e10181e482e7000c239415d854e3c6a07dc1b906b61b9a073c4ff216102ce0be817f016502de0be817f016d033693d8203208102de02c8132816712640308134814b16d44e34087800617c2026c3d9048d00f6107804c80770c440c181811f82076a01ac429080d00ce0c1817d21fe0c441858003050e00be161825a8007139c275800321c600cc3218021005200bc01d82c3006a471444f88af12ca0f6c2c284a0805f190c0108033005e0d6c001800100b60b4444f403b807a190c01485850076149201ec087107100de27384eb06320c6c250403580060b0c12c802f06b60c4418780e705a100ce01790bf030606040168033006a00c400e801b0e5a262c0be818101de161418b802f06b642fc00190e309ce0c440c184eb03ae076c287850306aa3d4425191c504a63c3442c84fd000207cc2a790a2805f00f42c28037052200f418b800300b600bc003407991de419201bc017006d00f685f80370cd2006c4c540378cd242fc00184ed09ce05f40c0803d131622bc0788453063600dc006862f0042241201bc669006e19a41908002806f276446f91c5006e00ee2dd89da806f11d44db84ed09ce06040be80f108a60c6c00190e312aa154c24b803b006e44744e68001001224141d59247124607fc03c403d86220c3c2c2803d000200bc28e8593262a002c84b90bf00060b0c0438021131d021e2de85bf140900be000817d030203c42c283170006060c275896501320d241a7802f111e13e40f581f30c8213f419983be807b06040be80f10b0a0c5c00190e309ce060c2758fad000e128402d80cd238a0b0c0f8803d05a21bbc1a483bf06da))) (q (q (ReplayFast.packedGroup 6 0x29607880f508da0292185c16101e10c162878f850d16113c0c091fd098e0ba424480fa8607132c268840a860303fc07842ff83960392124c4cd04910ba6203923108150b8618d889485a70dec02942d1861a0a6c7b342cb9ade16f46b542c78aa24baa001c003080d0a6624580fa8523096c12b922504f30b5c072400380064ca2132c00325c90926001912c82f7000c0bd424580061592119c0030c5508a600190f68427000c8c1420b80064cb2095c003025507f6001915683e7000c95d41ef800648020f5c0032419078600191aa83b7000c8b141c38006084a0dfc0032229069e001913c832f000c49941958006443a0c9c00322890646001886c8307000c7a64181800641220bfc003208d05f6001903c82e7000c7ed416380063f32098c0030da10446001869e81f7000c27740e580060c4a071cd6d0b6a35ba070c00309e20d642638407244247fa06fc00300ba0d4c99683a481b7000c1db85051fa20cd40008373241a16c42b740b7802608447b9850321163db42b5853f08d60a7c2ee40b580ba464a059c05902c641fa052c2970219021e001800d06ea113c1a9835709e2021c7b6868b1f4a10849934091a522402a043c4f106960ce2042c50921ad020e28290b281030034985407987960e3a001c173004e000c0fe40698a1e2252001c1810006060c377817300320f5201dc50f203900de1e48fee80670edc2a3856e8007000c01d850f006600dc042851309d60f1427885b100d215c201dc033010205f40bf803b00c204d41ca8183013601e2001c081006605f40bf803b00c204d41ca80b3000613b42738183013601e422a835880f305cc013801f120901a6040803309d601362a383c48077020418c803300f2021c2a3803b0a1e27ca01dc08100f2223c026835b00760b44041403b810201e44478083009a0d6c0b980790306060402b800b001206e401d90fd003e00cc040839500f2223c01b83a711e623ec034865d0d2e0c9c20684090169013601b8173014a02040198079111e02141d3817f0302037c05b800b0012007c191804d118623cc34a813f0c3a191403a8203120243141538f15022e11d407280db1e5e1eac04887a281bf020403c888f010502de0b98081006601e44478037074e06048aa81b9016e007c191802511e61a6447e8655220601a402640b7830202040198079111e45540dc8037074e05cc012801f064623f434c91030caa23ec1b7818a814b02040b98079111e0642043c03309d60f1203cc03309d60f1403c81a702e6137401b8033010a13b40c181810092002c1c1805080f3069c043897303d605cc04080b70372037c33888df014a268c1018fbb13b6137403c88c881bf00dc01983a702e6060c0c0869700320c8c3e688ae816f00dc46f817300660e9c0c1818103d602944d191bf04061974376862100320d6c03a88af00a2002410540a58006060c0be90ff076501260058048810f037c0b94083816e05ca040c4eb077e00ca034d0bd122101360b9801f11f500de05289c4806705cc01b81c3006e04c401b804d02e6060c0c081f3120600cc041808111b6036c070808700d201b43974087830605fc0c080e10f3601ac3944081806e020446d403783e6013401b926102e6021c47b888f01bf009c4aa4087810e013401b80e30002017407d811101be13b4275842e81bf05cc00184ed09ce05f40bf818101a223cc09f87a90fe2037c22a881a822305fc0c0840d016a034447940fb8aa2000c27381830302125c88d839d01f60fbc1a48051071903ee24b83d90245038e0b9804d006e43d40718909111e009c4e740e3806e038c4478a0081c705cc01385b913ad021e01b817303e6230c44781ee80f3144498e4037806e021c46680e3010e0c44187830b00f2013427684eb08724202071c04d0b96038a043c04d02fa05fc04380fb00be200c13240fb82e600dc026808700660642043c1730106020404380db01c1038e071804c810f021c01b804d075625642e580e389da05f40bf84eb030210bc06880011f15021e01b804d09da13ac04383ab12b210e44f490810b72277a043c04d02e6021c019808301c2036c040c081032d03860bf818101c21e92043c173009a00dc00f817d02fe23dc04380e300be0b1c09940e382e6020c4808025003223f444f910301c223ec06d8203032d03860c181810fa6019c39c408782e605f40bf81810fda036c3d24081830605f40bf80810fda019c3af4081830605f40bf806d00d61d1a03ec511112900de02681730622060c187830b0302009400c807d0066020c0708081054e00dc469889b2206233c12c825d04ea00243f0804f00a2103407d40378066119c153817d02fe0eac088810f238a00dc0b98019004e080c103808701c622bc45282791171038e88182fe81c3060c0418173003200940c089a711c222cc4c6910312ea080c0cb80db04650206026807d0066020c0b98019004a043c04088d3130e229c0f583ab0492080c10389691326002c2a28507009215cc29085b08103060c026807d006605cc00c84ed02fa13ac04080990136078410e83c701c20eac46b889b1e4211d423d88e508124c5421c40e1843a05cc00c818302fa060407090c111520e3c351869106460d6c02b81ab1076036c3ed4081809a01f4019808302e600640138001010218f4881889b1152) (ReplayFast.packedGroup 6 0xeb493e476fa022095c3b6c27b01c91dae36480e504d209f412b476987461d9e1dc80fa8ecb00740148a5287bf0f7c07d476386e211141ab47618b7236623afc5bd1d210f761ee80fa8ebb293c2da8a508eb70064557475789d20cea3aac757004a1d523abc75716e2006c50f47578042007c3ab4759854246223abc01714691d5600f801914451d4e61d85b518791d3e2dc8e688e9b13c41ac84cf26711d2e94785071cc11d262dc8e4e8e8f16e42de8e688e8b16e46fd45378b5e14da275c4eb01ad1d0e2598fcf09491d0656182031735075e0d581d6851711ac194828a863f12c48b5831e8b9b173412c473f8382062a0abc28102ad12062a8848081bf0f6c06f473d88d23d8a1cac2d507291cb6006872c835b15440d6473b85764cda095c50902551be614d86f880630fdc01846438b72190a0bdc50102f5046e005811a81b7151c06d40338a0a00ca342c2b12351135e1f29066862712cc189446b88d211aa17ec511222d0a3626b82fc84bf0c547e4424b895218020f2c2050cba19c40c4818d03ce0794146824b04be0b9c34247398a260d5a38fc71f040608145624479840608245dc436386c60d8423c473587624392221ca290b6a28aa220cb570b6a2d5221fc5b916b90ef62dc8b4c872b02c4257839485df0ef41778dcb087e3762177c4410886370a0b7c17d081504be26582ef025e05ba178c4cf05e1132626485ea8e670bb40c143bf89d20efa398c4b3098a03ea2efc4ab0bbd1cbe263829889271ae424980fa8e5b0dfc7da846d00a11cae355860d0d463c2c10290008e53131422c84e909491c9601782138426480a26ec05f058213740fd4147850601640b09273028e096c15d80e4828f051c159813289d713ac2034723801241a2390c551092e0e7238fcab9040e2e7238dc05d03d504767dd82ad023902fe14e80be8e3332742da8c9e8703145c0d940b783aa0e0405b42a38a1e0a8a38bc0ff0e210be604d82f901391c5638a8c071982104467247158e2a300420d8cb88e2b104c2078bfa8c5b18b40534713873a0e8403084a28e230004028470785ea03922c3c5870c011bf60dd81bd14dd0dbe1c6836f1c4501ee16f931a806300c4126807b014d1bde14184308de31a54337907a8d4b1a9483746d78002131c26580a084170e741058358886310c412b423384660d02026c061091e138c367804d073d06de0db918705ad1b4628083408d9309b480846c7876208247de83268d8701740f746c1889e029420346b988161024359c44b0d63109407d46afa0aa4aa2356c0110a121a9613785cd8b9a095a350c40708961024910869f890a03ea34ec5b914e51a3e223810101e51a2607f80ee8d0f118c203468388e63fc416d8fd88cfb44ac10c467582d609bc333825904ae3de479f466994b216d452b466784de3f12327c5bd1435153e2a780068c9b16d42dd8ab08c8b0c6c0f646438b7e16f477746418c8239ac2df8e588c8316dc2dc8e5c8c7b16e475846338b6a34f2315d24f1cdd18a68d480e48c4f16e4705416b84f605aa304c267030517ee02e86d68be3102c2f4c40706b2131c258916b01f5179e0e190fa8bbf17bc7cb841c88df11bc2ee45d98a0247e47b0870d22f6118425b84cd01f5173e18b93488b9b0bac0d181a1052a065a2e5c5bd1c610f5e22883d706a5170e04580a88b530eac818459b821211b490c8f7c8b2729fc2da8a7c847f0c1c11f458f8762081c2b145858586159612c856504b505ee813902b06e613340bd43b58846481209ac499076a0184214842101f604d42b7c4d1233504d609d813505b644ea2b6c3b12245064e28983d9032515ae05682648acb0a4c862914703051576129904484ab0a0415c82548ab70834072454f89f613d40fd81f9034644dc16b4533876e32e20bdc01102f63db2296c4bb01a114a603181ee8a4f0ea4571452588ea4132291c3b104123e6a290c1bd031508ce24c82330815147e22780e08a3b122481f44f988524202277ccdb089e39e2276d09101a113ae91680d0846713cc24c806104650386070840a89cf102c119c2330811137612c91970305136e02f8f8f042610da26cc29501c912fe10c84df04290fce1f986ae89530af417b825a894f1c341ba904e87db131c1f642fb85f617f2250c4250811127e212842101f6112c98c42a38a023c4c8c882a32042409a240c3d9073a0ee47c490670bea11fe23180fa88f318a4378834a851f0a3c2ec428b870a0f8c7df40fd899605ba06ec0dd051603f2239cf871f0511ae25b80fa86970fe41a5446788ce114c70382091625119e6bd8af9040e35a2229c20504062cba21ecbab264a36a2218c1b7230e096c16bc2d705da0392216c209075a10ae2d0922687fb1454919426587ca43bc7f942118026145c0d981b51ee60844179826487d313cc27b902487ab408c29d43d3838240ec8044247860e07ec0fa854f048d0f2e28684ff25f90ef664b8c9f087a326a1d9c7050c4d0e96791818c8087010c0b74399982e35c46c6841b18350e563278144871b4afc6f9841318650dbe9348dfa823b19c4324811c86db310c9378c5c86cb080c584434f9c2a0eac6fb434b84a2029a1a0c0110852000a199c49b1f1e18c437943318d32195434a8ef5065f080c7cf4321898e3efa18fd1f10627131c07d4311800a3d12187c42101f5)) (q (ReplayFast.packedGroup 6 0x9e62fb827884171c7c55e8479172901fe415877f10f621e4260807f07e505361ec87c30a260d5498c84630652438426780fb0976034407f845481ab1f0c1ec85130f6e082c06a80d708e205342fa80fa8f9f0d6422880fa84170f64289854d2632082c194c51306aa0ca43e747b78a261f0c3db83d90a9a0d543e9832904151f4e28987c30f6e0f6484293190a9a1f3c390839d096210ba3e8c207040a2bda3e7c51306aa421423584b7089610ba3e6c3d90a2615343ba87a1041612dc1e247c3800207aa3dbc3d92412153406b8155236612ec1ce437786ee03ea3d0c4ff063207c23c8c4cf26311e16850866a8eeb0f64815475185e60bac183933503e912be0e280e4880b0dcc26b4339864e3e7434a825d080900e6338866b0c421a5c7858073064600e40c44179831a3e7432e840d0d524054204406d82ee12bc853406b9eda05e419c406780ce1d44035881480cf019c036879085af16d42de8e58846b33042da8cc2830708d40c182d726191abe1818ed489eb16f45a0425385620b740fb41fb8b762cd20d5cf6901c9066e2db8b4a80a713640cd404b89e21e1413f805303661de402581ab020f041c58e41ab89e60ac43ba41078b6a2c6a025c7bd0ab2091402982fd0f0a07ec0d5878f09e6012c5748b610aba009c00f8b350d5e2b22025c78f0f0a014c3de8559048a077c27a82fd020e003400381fb04a606ac27985b50b7a2b9c5af8b4b0bd61e842ae849700ca009c0258b3283f7096415381fb0b232bfc196c5b515f907ee3de84f1036606e404541ab8b6e16ec5ae4107a56a1ef2045c2052155014e3c2827f04f607ec12c878f00a61dbc7bc808b020e1e1413d878f03f60964278805304fe1dbc3d882a7043a1ef42ac824509e606ac1968b0116c22c7c575925d0d5216f40138b4f166e41d49758b42865b1e3c3c287bd03f60964153827f04f61ec402984f10ede0874279832d03d219c413685bb004e2cd497592bd16810cb62dd8b1c83571a5477a81e90b85041e59385bb1651022e0d584f5001a001c027808b0f6e041a029c78504f607ec12c81ab0f1e13d42c8800d000e013c08387c301ae0cb405480528f8709ec7bc47b781ae0cb402945918f1e1efc2c8801f15d116463de8559048a1e3c2da850b0b221edc59947bf959216d4563426d8f9a2ba20fdc7bd0ab2091427a826d000e003496581fa8b872c742dd8b1e83f709b4279878504fe09ec0c1825303f6097410e87bd0ab209143c787c30b862bf43df8b1a8f872b5456b87bf8f7a17ce102901f03190ef62f985b5077917ce3df8b5c8a4f2b642938adc84db1e140d5827b04fe1e3c027810704da03922e1c5b5004e2cd2083c0010b86041a122c78504f613c484f85f304d609122f9d0130be6096233ac00f0ce91ef622087b3870213d427884f321322bfc2da838109ea13cc2788b5521322bf21c0c3810f6616f45ae47b38b720e061c092d68f1b023405443818f661ef41c0878d081211143e147cd8b762baa3e4c5b515cd1f1e2da8b0c8f8705f43e0c5b50f7d1e36204844b088a03ec5ae84870f850e063c6851b08821ecc3de851f081a1f043e38ae90f963e94213859b15a60e040128b0e87032ba45ae82610a0a2c9c0c284f1052209fc1c0835b074a07fc3e4438189e20d543e6812707011f36574818505fe0b943e4c5410b624be43e447cb8896111407d47c9803e2b223e3c5b50f661ef428f844b088206145738025161a007c56392f904961efa3e0c7b30a3e1f043e2cae90032286a3e1c5b716c11f063d9851f0b6a2b9c00c8a188f7f16ec5af47bd81c21eca3ddc1c123091ee612c825b1e620a4c1838274861f123c242830f080d1ed6136842725491ece3d987b516661e3c3dbc02715cd1ed63d985b5166a1e3c0138ae88f671eb401480ce8f630ac4072402b805622623d7c06309cd1e36220878b09fe1e323d6cb0d0f5716d4587471784b6095c153825d0316426c32c40cf9666025e2da8b34811303fc38b805501120764184829b012e033a3d4c35b09ad1e9e2dc8b54809f00042e1804e8f4b096c2f5854b22d11e8e18382b50bd6152c074407b80020b143799261093a01ec09c47a189e61e7a318c40904b6096409c863121bd1e7e162849b0bd51e7603081ee8f2b16e43c544d5800213d413780d504b21354067478d8b6a2d4a0bac17502ee04623c5c32f17da1e2c01092988f170cbc5f6878f003e33b2197c78b253244348d2878d252e364c6ca879507561e74929832f0d2e1aa41918343071d0cbe278865d0ce20cba3cec3ab09e21e6e3cd8797a56e06e433881b3043a061a3c5c78d252e3654278802924a61e541d5878b234a4adc3ce478b8f1a4a5c6ca801b0f2e1e541d5802924a60094676851f2506016c98a8c65259e1e2a3cec6710cba1e246c9479b89e21e4e1d592b9237d1e3627984f10f1a4a640108bed25d600a4929478d8f2613cc278801f004e1e323ccc1b9043a0e023cbcaa509fe2aa23c5c78b25091e569458b548f2733b43c7c2830f091e365f692eb24a51e2e279805f245e13723c4c20320011e1e34c90748f0b13c42184783854244920ebc29503ad1e0608882568efb18ec09f880081230ec41048091220d1dee2a184ff1e9d1de617f81b28df31be412b477789e64cbc3bac1f7022209623b9c207258d0a468f482908ee3) (ReplayFast.packedGroup 6 0x2f621f6c73907da1a2a251c00d20d100fe01f80ac893f3dac0b6448b8842064a23fc5fb08f313dc984411d827e0472231c4610d6110be22286b303261022209c413168e080c6c44413840e0cac57d43f380ba064c07d81a79f4a0e7a0cbc5651ed20ac415c8197034d0f66006846308c21d5a178c00d06ea0cdc7d2833a85330bc42f540df8aa201742fd83db25d647ec06f84c5093a13c414c902d07110f5e28783730a0214da1dccef918950e6633886211df10e2605682f881f3088c07c43778a1e0b821acc4c5099a0e72198c4a101f5026e7c180592152026a18fd165096617ea14cc3db07ae0d4c22480fa84531094243840883d703ec0be844d081506fe2ae802e83771aac3c341b58a2e101c18f840a8217143c1bb835681b7018424c8228812306ec048407f815601fc32140d181ae042c06840d98b722fca055c3d90a26153406c831d01b607ac1ce83552632118c05584b7085d02ae0df83d903d63cbc06d871b01562edc00f8ca881570c6428983d903d615341ce931901b2036c18e80ab21320f1427183b881570f6428981eb06aa4c64231854d073a036418c81b5015607f6267876681570c7405541b587b206fc0da871b22f61d520dfc3d90a2607ac8ca83552632118c2a6839d06b6018479780d901b601fc3e184510f9e06fc3b383f30976167c29a852f033e0d620dac3d90a2607ac8ca83552632118c2a6839d06b6018479780d901b601fc3e181b508a21f3c0df876707e612ec2cf81fd06b106d61ec851303d646541aa931908c615341ce835b074e018406c80db063a01fc38d829907120cc40e390ed03690cc619186951dea0e6420984790662340a23cc01f17d21d047dd44138662321a1cccac3003e2b7a14cc3d90a2607ac1aa835b0a9a0e741d380d901b61f0c38d87a103fa0a641918697066249745a341eb8a260c641cc857d073207ac1ec851306aa018c3e181bf0a6a067c28185b2833f19f40cf432987620ca21ccc07f03d6018406c80db2632131425184b1096a0f64289835506b6018c3e1839906b2167c0df435986b2104c70f8b15065611aa209c4131da6080c2358d391d8a0ab47dd80cd0cd6317478580d704ba06321accd8915f635ac1ac820705f511ae1d882fa88272d3c5a58b4715da17b41958f271f750e6606c80db03d601fc0309319098a128c25884b507b2144c1aa8463063a1e841c48399082510fe2da8e2488274c6403f87c307b20ee438785fd06120a047ca43b98a264ce21ccc07f263243b48bc43599b120ec457d432b8412081458a41eb87b215341d084b301b20c740f583c485f7431c1914299990e007c5cd41f1954616dc54f41eb87b215341d08319037e15a40f841bf80fe0f64289854d0b3a1e4417d40d981b2036e0df80db0811064e247869e81b7123c242832a81b301fc1ec854d01b20e7498c84c50e2612c40c980db0731064e06c807f07320f642a6839d26321314289807f0eea0fca06cd31901b20f640c98cb90826419a0c9c299074e01fc1ec85130a9a0d540f584510326104c0308df31caa39745908d23040e0ab40f3866b0db611e214cc0d907b2144c2ac83b905320d6422487ce81b31c6c06c846b08fe0edc21f447f81b211ac03f83d90a9a0e7498c84c50e2612c406d864088d70f64289854d06aa4c64231844b0ece1a7c1ce432b81f6111420341bf87b2144c2a683552632112c201846b0739036606c81bf093e1f0c1ec851306aa4c643508413067906fe1ec85130a9a06fc1ce848506aa4c64231832a837f4c641ec9067089606fc235840888f30bec36f40d987b2144c38d80d906aa4c64209843f803e2f0a209c4cf03290fce17d9052873348ec72e40d987b215341ce9319098a144c06c9338853314cc67041ad988e16d462240d58b7a1f52055c50b09f901fe38d854d07b2482406a931903260a643ba87a10f9a4384289835508c60cac245839d074e06b48bd851306aa02ac28d835b0af60cfc29785030bd6167410b9153054e0874209843f08f20c8c1f981e90fa201fc338866b0732188478586db031a158c2e88b251792402c53e407f8fa201fc96382510efd11e634a8ef503d20dbc2de84711629104e28d835b0f7a0db43c5841306461a5434c861d0b722a6c69c877d18b9104e28d87951ca90cae07d83c5098a0e7214cc3d90a260d5498c84630a9a06b4209832b073a17d414c441387b2144c1aa931908c6035420990e11e721c82209c3d90a260c6423f84df0326035490484790826144c1aa835b087e16f43e9471fa0660c8a21fc7b7087e1d3c38f87d58b7231ba38fc4110b72353c38f8e3a8f6f38945a68e5b18c634fc3db8ece8fa748e43e985b51cb11f4e19186950c3a16d47118c6124fa34f23dbc41b0e3f081c95644798a260f641aa931908c615341d38479073914b62de843e898316e453e4413882612069508ec4882716e42de8ee286db0db42408e5508263982240c411249111fe0d683d90a260d5498c84630a16120423cc495053111c66f98e1f1ad634649578c38865342ec8fa40d587b2144c2a680d5073a1254245835508fe4c6213cc5b517c907862dc814d8b7a38ea085c29d021503560f0814d01aa0f6490487c326320ca4916852d09d9078606a83d90f86144c2a6835908921f3c0f083290976034414e82790bd50fce5d9801714d1))))) (q (q (q (ReplayFast.packedGroup 6 0x1bb60108b848b5300843bf44df8a2a144c68642138426137c04584f709e216a438980290f220cc47ad801d0eba003400184210eee080c0ae827b02fa17ac15a80e48b53084c26f8775011615343cd83610e261bb419885150e1e0f242d487768ddb0d840de877704060eac37643f184060eac19c421387e2022c28b821306611ede0e0842c8f37350c2da8d408427022c3ba84df0a261e6c2da87131a9a350c10984bc8f37022c3ba84df0a261c4c6a08d4b097a080c3bb478d80462e023bac08b0a1e14441f887750a221edc287878780520fc23bfcb910b6a2e3a3bbcaef0b6a2bc2387c70f1a990a7e2ee9043053e095a0e6c87f015a46c487f408ba606022c0e686f70eee009c63f47778b6a1e6a0e6c1cd07e334bc2da8d2c839b022c0e686f71da20fc43bb877f0b6a1e1a3bfc019149d1dde2188763062a00341248375000e486487e878d00a11d56359817e87e30fc463f47138e26347a29ac4d725c214d47fd46f184123e720e6d303039907de3788fe6839b3b440e681f70fa90a1687f823100b646dc888800683231524118805b050a44640c841f78fa2073604581cd1a0e349c2a681f71a8e10f43bb8d1e83ef349c2a681f71a3e353c57883ab0ce7080c0bc85c90671186e243903e839b073430d87c30c36153404586f70efe137c3aa86730fb210f43eec02718f51dfe26f87550b6a1c4c9628d448c37022c3bf81f78a8a1c941619203005e3d6c30d81b3022207da3bfc75501161dfc37b85b51a5a1e6e0138c7c8eff022c2a6831b0a8a13f426f85590e261ecc1d5879a8e1f16d46a543f18b6a31f20e6c1cd0faa1f440e6ced10efe178426f808b0a9a0b84387896112c6349c6a38d4f1a5e0fc468f81cd00462e42387c4df0eaa022c2a6870f0eef4acc2a98725058600bc7ad87390c3613243bb47d9804e31d23bfc08b0efe3b423c3c01914a11dde3bb920e8eff484c7ad843104f605f43d180e48e73154c0df92028e1f0b8439c46eb8b722bba339cd2b087a345a305cd310b6e34b225ec1bd0c163c4220acef70d2e07921f8c3a903ca1a5c3548ef7064643cc1c8841508320fc425e86ea8117022c198c7b71a29022e04583310fa918ce31986728dbf0d6c268c29509a10cc604587d08493034412491a32442112c398833089a31a247d584d1011119ce00884291e52101c3948447089a12947d284b5066e1c3c1c3463381a210a47948fa5080e112c2524083862a020a045c08b0a9a137c3c386331a86353c33985b91a7d19ce3eb83151a8e19cc68f86df1ea119ce0de820515e210b41d6872b215635341c882a70a963ffa319c5bd0c65092600691a306ea09241aa46338ce618cc2d9877e8f0f137c04587d90fba1e1c69f47dd8a020c5417083411e564acc6a38c131a9a347c1118205258219ac7858f811a9d1f6604587d90ce51f6e78c8f108fb317642da801b149d1f5e18a85051e950cee1bf833a8fa70eac95b408b81161f4c3eacd530b6e353a3e9c08b0fa316d42dd8d508117022c3c8c7551a4d022e04587870b7a022e2a6808b1a0e345469f87911a3e1b7c95947919a2a0c6c21e8d470a8a13f436fc029004a34bc28f8c7e8427080c578408b8f6e022c2a687910426016c36f87cf80422e2236fc08b0426016c36f80290f4300845c3479189be1e443db85b50f4234f421e8d1c8f231edc2a287910ce51dfe2da877e8f9b1b540f447a19a7200943d085b318f51b7e16185b30dbd1ce63898739087b0ea4395820508791e860148d2a887b41cc19c4357887a0d5a3cac2c30dbf12a4798408b81161b7c69787758052345236fc08b0f6e19ce2da80291a59057612b825b04ba0572045d3030116345469f85b30ee9022e0458d0b1a4616cc0128c7681171b7c2a687a109be022c6888d0f075200bc12b8d0904ba08140bc408b805e1e543e68d371a7206f4339808a8f9b095c12d85b304ba0a9c78d8205004a31ea3e1c50b25651e863d087b78b6a344a3d0c5450f2316d43c847959a3200942d98c748f230c5c69e84fd0a3e1dfe0128c7c8dbf1b7c3bf87878b72353a3bfc5bd0dbf1b7c68a8d3f03021dd60128c7e8eaf183478846df8a9a1b7c3aac5b51a491b7e3aa86df0e720ea426f85b5040a34f412b825d02f11d5601787128e7316d46a247138b6a347236fc31711291ab6356906e8ab70dd4228425584de09542ad46d985721ec2352c00b03aa45ec3c682d2852b0a5480d4451a036114414ac29503b1114698a80091f561a2422880888d43432436c90628d3f003c3524687838e449c39981b08c13016c39245e9a0ba039221ec43d06a917460f983528b67113c2f4868a8afb487c846454d9a6616d469a429784ae09641758287052a0a5c80c453382fa1ae21bfc37f01f5138e1018f1a89bf341c2da8d04809f0bfc006800701ca06c414e804e88db11b42348050887b11140f94403808603c20c4c3ad040e062432e90ab0c421aa403a811507210f7643e8608873b11e41ed805d08060e7a1b8c2ed04810d362a683dd073903460088429006a0cdc1ba801106e210a4225844f066e0d241a686b901f612d4068422b8af610f4115920a899711a4343443389c6139421944a1890a12821acc425032603ec1ac840a89770294265868a86a31094359816f09260ba41a8437188420dc4910833488f311e48b244b38b6a) (q (ReplayFast.packedGroup 6 0x213219ac50506691dfe28083348eeb159c752475f84161d06010872f84f22f9a38dc5bd0b722fc2389c5b51bf91bae0108ac289a713d459c4069862e01a224ec5b91d590e8e94b85cf1d4d01ee0c38b2c807301ec361803886f335cc01dc5b51ae900e6014803900f600ec0554039807200845cb407b807200ec3a086ed1a0500e61bc807b06f21b0c01c803b06f2161468c8aed0aa20e8c101871b0ebe34ec25e8d36874700a469443798dda0de401c803b00520e8c0108b87015702ac3e843a3804a31e21bcc0290dda00e401d87cf092e1a2c3d04263a2361c84223844d0ecd00ee3768713249600ec03d80290076098c389808101be1cba131c03b04c601ee18c807b1f05098e38986eb005200ec389877504060de424e83a304064a7493f84bd0cba1a5c26982630e360e9c8028d2089a716f46a6449d863201747dc801b24850e8e6068c0f0e3612f460843798aa21d7c958403b80521bb41bc87130aa24ac403f83a300422adc5c68203097a00ec5c543a38e260e8a1bcc3790efe018424e920909a63e3c162900d02751e3626d8ca48eff0de43898021004a2db23bac7130efd1cbe00d8a4c8ddb0184376437986f21c4c3ba80610e5d1dd638986ed0e5f008400d8a208ddb0c6403d8006874700843ba43798e260de42dc806100422e3a1bcc71306321bb4003878d00f60c647dc837908221e841d183a7064e1a5434c8ef50caa00843c48ab6874715441d183a1098e044c397478d8e2601ec3bfc5b90b0a3472376c319000e01ec37647758b0a2e0a1bcc02116c505ce1bc81728ebf143c975474180721c4c38ac6a11b191c4e01c82728d4316d46c744cf974616d45d0449585ae396a224c2bd04b5100624b8f28869b446c2678462832b12a407440398052161401c4113889204042014039822606541638039041716e401085bd17e1065608980390a1e082c0ca807f069a006c3278203097a16f4556434d803616f4553419580361a7206fc5510bf6125418f83db22ca037c0ca83528417044c287807f0072154418c820b00ba45941ed831f0bf60e9c23a849501f60de41a9843b01be112436f81e1004a0d3465f879115b10d361fd84011f721c52105c11309e201fc01c86a10e1a47ac1d38741037a0084105834d097a4c7a1a6cabd17760d345dc46a18226143c03f86a10e2600845d98abf0f222f1a389c02117891a86089807f00721a8438984110ebe00843ba87bf0406196c25e921a8eeb2efc2da8bbc8ebf00e4089850f0dbf16e42de8ed88d43143c0d2931500121d040de802500421d7c36f820315922b1c3508ab48dbf06f400481a5097a2fbc5bc86df24ad1d7e0048bbf16e62ef4350c6df0d411d0628780210e6f16e45f5471380422daa363cc510b6a314a32fc01b144917262dc801b1511166e08a80748a3716e4599442ba2e2015a110cb351c1a080c7884113807202462dc875e8073024408982210a26143c01c805d00c610ac1cb40398a2615442c280390a364594215c42b0efd146e0de8319074e146c5a48e21237e080c32e86211df2317c7dc859780362a7228dc42b0a36165425e82030036284a2cac01b14d9146e2a885fb092a0c7c1ed80fb06f20d4c2248471004a12f41018ade88e30094654442b80421d045db40398a1e144c18c8b451d7a38741018f1100720e9c8b2839780422f7a01cc6710c423be462d8fb904be2a6401c8e5287073b042da8ebe869b082421542218eba044e24b80910816044c28987c2822702441c6849708161024230840d0aa2139c3d786c309e206940898e09176a382c322851b0442383470284391bde007c3dd8ca5070629aa089c38d092e102c2048461081a1b0c1cb859b0a360d341d3822102262f345608bc10cbe49fa110c4970816102423085f50d61044e1108551092e1b0c1c6839708161024230810f22da1ebc0d2851908e2113428d834d08721d9c36481550b2e044a28dcfa509a31654390438380020e0c2684471834a146424b840b081211842fa8458872f14342cd438d895215ec0744113842e044a048c551063213f43c6879b0e26024459687130f36146c3c680911cfa14047218e810eea08ae2e487d881230b1c363810f0b0a13fc280851b0af606941158df318ce090c5db8e23162a085c1d8832b10ca0e5c1c69315012229b21c6c38d08e10e5e1cb835522f60d6c39b8a6c8d8f13fc28081df08261f540108be517c22f0c56185c98b92171c363478d8aa21e343cdc7130f361f7c73d8775097a080c59647df858e1f7c0108585176d1f7e163802117be1d063a084bc8fb72d143ecc2030fab1f6c0c6479b8af61e6c3e8d11b0f87112c125479b8a521b0c3cd802117691e6e0108bcd15821e4610184bc8227119c3ff88690226208a3c6c49705c2407488d878d00fe0a623c6d0e1081a14a4361846700422b045da8bc1179e1dde1d883388e271c4c03f82c70eee1dfe0108be28eef0b1c03f85b3004200945bc47138e261d723bac5851c051d7674185b51d011c4e36186cd8d9a00845ea46cd8b6a16a60108bd28b3700845e844dfa60606bc7684213810e40b42cd86cd1ed207620d7c1af0faa1f440d7c08b0eea084c2d481ae84a73d6c07241af835e145426f82c3235a1e320d7c7130a3213dc01792031eb606bc13d825301c91c4e28b83308b53084c392805b0b51) (ReplayFast.packedGroup 6 0xf1c2939016879703f403d8221004a2b2a152c221054a0f2c0128cb8879708841628059075611c41dcc20306a320241bb84750c42415c09c42a5854a0884379825d004a32d465192e70fb232fa152c2210de609741d582a508223e740128203041232b4034878c854b00945fe8bf925ce1f64602417b807203f403d802902f5088616286f300b205848c082df1f1505ee02c817b262a18aa0bdc6f304ba3e3c0bd84d304ba08849738069054a38443ec8e9a854b0a941a887d91c990d4610184111f3a1f641d88eaa854b37c470a841107621bc2110c25d1c8239bc700841104061f647ce83a51cea0e9c1d8835b1ce60bdc3bd8111079505ee61b8c49159a4b9c3ec8c5680f703f4304802900f614041dc8645068200e41a8817b09be088428682a50446006c5178a0f030e19ac785927b1511143600d8a6a84430d44280864504423d84206850d0b2e1ff459892791d19165e7d483a706a2088c012859707322ccc56d8261037e17cc597439984060e640c3459786a21f8c2da87e88a1b3d84206850106820d4418e8b130fde382c09f8261017a009431a8ca50c3a06fc77d850c8443140418e8e011002203c11043b980520ee2260c2030b36079a1dcc03909be05ec03d84c10772140418a81ed0b2e006c5418a6d142640ac034822304060f1c54d83ad205d0ee628083150bb23ea470183a7165a080c59681ed1cfe3c4401286711992188424e83b8898339bc2ec822086ef19c432e878883032d642da8b5a80f700a426085c900f600e41bb81808b27006c2c9437780360ddc0d280250f29172603d817b0ac7006c3f244c180f61302286c5b51d15130600d84679512114e2da8a8a87d3382c188c5b51c1901ee0c0817b01fa01ec18892e722f60dec8fc83c7008e182422940478a1e0d5c2438299008e0fa2229c50f062e37cc72b8b210406088c81783ad112a3952188c31100f703f430480fd00f64b9c8bd83e3049501ee01c84df030205ec012807b0a1a1d74170846708a613040dd845d165d130632a860d25d901ee01c817b0302009403d84c108ba033a260c4df08a72c4c22992c31c1501ee01c84df02f6380c73f8cc9044612746258b2d00f60eac101839888bb0fc4838880888a7329424e875e830300e40bd81810443006c012822084573fcc2778e9e84431fcc547418181fa18240bd803901fa172426081810a1a4b9c73782e11ce6085c22983c11cee2cac1d888770b8a0ce20c0c03909be05ec3ab81811d3600943fa4181862e143c44a85e1044606041018f11004a19c433582210c421a5c36d822b07620ca49408563064e3be422e81418282177a0c0cb39004a060456e4757807239e43a4c5b51ced17267088e010302009465344c19c9239040c0874884433a64739818119a905ee40182210b9200a400d8025098249540bd924489831274928817b0981193e0128a77093a32d22e4c03909be172423d8809004a49dc23d8809093a006c32745c9803600949269241093b03fc7ef876a844300a411042a580362a1a110c2a5093a200c11085c90a96213440a45c9900612741528813044200e426f847b0b92205481583c70b7a0e4c3f8801b0d5608143ab8aac902b16f400d8a7e902701a42e4c5c9044303f411092e70a96213482c42218072137c23d81df0e8e17647d483a707221aac2de860d04423a3a3a4c025196e176466342a5893a00e426f880300520a9400d9240854b0a9440785d90e91203e72083150a023ea40f68b2b074e39d41018ef91ffa3c4224ec03909be200c24e802908f6202440784110c0a16f428d806916ad203e23d8ad110134cac35186ab1e16201e3068788893b00a401c84df093a13d2402c039249d1276402806918b21044957849c900b3124208865b04c239da401c0fd0c120782400ce6f068231223fece7f0da2313a3f4ce830da2314a3f1ce810da231423c2c785030d1f6e00d8a268ebf30d461c830517f104ee8bf813a8e5f1c6c39747378e6e2f7a39cc4db1c3a1bcc12e87da882b103c20a46a7862a1a9a07ec021007203f426f86cd04161cba392c7131bf51b36835844389360b143d244039cf6159c75e42a59892176462041d989662f6a0dfc00d0a0a08a40018113884207aa07ec0290036044a052c68b089e12442038403014a46e418480fc8227008422181130ebe008408786cd00862002089c113001a00843af81a50e4a1ce4901802f037e2b04149827516ce2f345e9813f05be06f43f481d9054a48743fe47398ebe044c006831b021e00e48654725807214043228739021e1f8a089c02102261d7a0dfc02f24060a4c3928001037e04243f44113821e1fec0898801804a1ffe5be85b516f51fee5e987f98b6a2f52089c68b089e121c2488407022610e23fbc50506811fd673a830519ad1e561828795148628e421e8a368fe72a041828a3c86a3143c1b9817f08420d423f8c01b15551fbe61a85d918651f8e18d87e28fc31f8470d47ed885205fa3f5ce650b6a399a188ce470b6a3912070c3112442038418847e983b245520dfd2030aa6147c2b381be80871a2c22780ff0602124402147e78fce159a180c44f06011f9e91080e181c2112c07d47e595422a7a3f1c0650d4d1f862da8e188fbf17dc14347d58b722aba3e7c0390f411efe282870c8f4316f42dc8eb48f3706f475d47918a96))) (q (q (ReplayFast.packedGroup 6 0x3f40d4843d00f62b920bdc1bd01fa00ac36681a90072137c0d2845d040606240ae90ab00360a9c12c825d05261f7c0bd8cbf19e21fb410941e599d6135c7f9856709961d546778cbb087a16d419741a98c120f2a0c0c5b5195d058e06785b30a2603f422784070226058c0c0845d0fd5058e2278407022610342d985130d1618246fc8b1908ea0522067c0cf01ef33342da8cca819f03dc0f280cf037a1b3401c84df01fa117493f820303120ddc32b815d2156006c31086490cc609dc15381a904b2087412e846702c6186c1da81ea82c7080c115813f0746196c03791b101d61034051840921de026424381630e2108ae61f81bf18990796015822a81ef0dac07e4077830e01dc07e8039051a0c5c07b84df1f06099437982c500b205847f88f8b091a031c9a540f781fa03840c381e5051a01dc07b826599c60f943a6856681ef01dc01582b725ae06f401580fd00ee069493f820306ee195c32c90ab0c4218e400d815d0cc63bd415382770352096410e825d06d2125407b92d50ab615ac54e40f7827e01bc05c80a301ee09943778a9c86d320241d584c0856f3af42018ec10a262d141bb85b50f164af4943428d80ee1d720c3c039030e137c3668039030e137c03b802b03ca088c3798f8f04ba09dc39c81bd03521984785818a830f061c0de82b70519044e345848702250a361b4818701c203f41b583a507020a343048106851b006c07e802b074a18240de81a5085a0a346568a3707fe328c109c50504250ffe9618cae851b03f4304857b089e1a2c2038475081a05241ff828d0d810ffe0438724874b18240838609074a0f2e65785b519610e96304844f0a3e1a2c203834108ea10340a48724870318243a9436b8c120fa21b4c187037a0adc0f2c0fd00ee182496c418781c201dc01580fd0c1207940c3822b044600ac0d2836906d6300c00d8a4115c211741cc8cbb075a084c2828ce886d72b8422e87ed19750da6015821f0d16121c23a844f0446080c20f83c706a6132c0f5421f843e2d4a115ce870b6a3a120c3c0fd005601dc070860903ca088c73d8cdf030e316c00d8a99168a0e641d383ab075a394c3df8eba830f39ec11181a5168a061c338869700362a642ad84511ca60d6c8a041e59c3a32ac702844f0d16101c23a840d00362c5c5378087029237d2070c07701fa00e40f283690c120dac07084df00b2006c3668cd11cde2a3c98a822081c301dc07e803901c239e41158eb281c3006c1c08039074a03841e58b3d0a2616cc56e43cba4fe197432483a3089e0ebe2da8cd881c30ebc66b8bff0796186c07043af8b66113c3458513080e121c62b842303d50e9601c87488747102c2038475081a3c5436a865a870301dc07e80391cde3a6c968822a86d738447008ca71c2e144c2d9436983ca00e407e86090fc206f415bc2230e2e09dc0d486610cca3c2c77a87cd0315079603b8039005603f46698e711d2e18242d9844f1c2613dc7548407081a006c59d8a910406021c7258339076216d41d140af8b7a1f5203bc025005203f43048077015e078404881e5054b16e42de8cfc83cb03f401c841503ca14b4101927f06ee12f432c85bd003605743548ef507260e440c383c7074e0874253856b1559087e2da8b5083cb00ac36f415f89e240b208bce2b0b6a38a2057c07707fe03f4402803900564a7c00d84f5040612f4920837509ae18f203bc747054a103c2388077056e14b203bc40f00ee00e427a407b8702159a03bc0390056104405780fd0406079403b84df0de6088412e8cd70f520e9203bc203082201dc09f92af0cb60974130825704b209dc153807b037a49fc2bc86570cba0d6c1b4836b0cc6188432484d7035246f477c8f15022e279410f83af08ee057a03dd29700f511c62078805056e146a20ac47508f6137c1628ff0881f0ffc9918411015e00ac07e803907560c9c780869908f6195426f86f3044209742908caa87ff00e43f042a5854a1d1a15bc3ab06ee202434b8350854b006c3e783ff0a5a00ac07e83ab081e016437982a504ba189c98a86fd056e29ca207c5b90072137c23d880902990ffe3e78ad101fa00e41ff84df00b208841528bf887ff11ec4048f42879728f498a8cc683cb12f494f407b8eea39c2015c07b09b601ec366802a81933e0c0648472813711cc25c8682808f4b9c1bd8046805700ac04d807b01fa016412f409b8056079404d43b9804a28fa0f2c0fd00f601643538501062a1bcc0f6822104ba006c0bd8025140d05ee3ec80251489026e07e807b00b200ac3538595003600ac07e807b00b21a9c34e402b82f600ac40a8a78805705ec03d80fd007200ac00d805914da2a3c1528a128057006c015406982c2026a015c3b9005201ec07e83cb00b2043c2f08f8f054a01a41ff850f0056227450a8a19257a07921ffc8ad151222c420a8a8480d301a450743cb94d601a43798a71141a09741d4820914e6103c7ce43b9807249021a8c3ff064d0a9610182c507560d420bdc02902f601ec07e8059054a4c5424e83b9004a2b6a1dcc059262a0b141e58e431c060eac1dc43cb8de6127402c931504ba00b432783ab0796080c40483ff1f390f2e0128ca4854b05ec03d80fd054a0f2c07e807b0442009456f43cb81fa01ec11083cb004a2b621e5c0fd00f6088401c83cb0822009456d917b00d2) (ReplayFast.packedGroup 6 0x15e1d58f052655010e0498056802f01940b8830f0086005c227851f0d1603c4203869f090a10e200bc3050be6007c00b80210e310c160558064802f019403f80430fa2046c00b85c906d1005e021806500fe046c3e8801f002d05ce1a9848f02e507663ac8f3680cb01941f681d881fb03f42dd830481fb03f475c43ed804213bc259806507d912ce277806509663742277c75300ca166c259c043085f41740b582528087010c187842f00ca2f6c2178065096510be021830f085e01946c280651b0610be021830f085e0194277840307d913be032842f080603f2217c04300ca0c3c2178d830e4910be021830f00ca0cfc39e8dd109de06d2187c42f061e102a39ec73d00ca15bc3a8873d80ca1cf23a9c06501f91cf628b86f70e791c960328d848adf16ec6e940438e4a010c2f94171a2da3dac2b784990d1605c23a6c5b51b311c960108725008612e2192d0b9064917e697f81250bf11d2624c806109cd1c9602185170dee1c9400f86268e4b145c37b87248087010c055c3fb01550fb675c83058b6e3ad207ec5bb0ead010e3a4804300ca113c0da8d5b00422e62021c749089e06d403280fd0e92113c0da806500861b343a985bb0609010e3a4844f036a0194021830580423742021c749089e06d4032875500ca1d24182844f036a1d34203840d08063734021840300ca297c3dd8dce8087010c1f647699b0e16ec6c2475f8b761b343abc5b51d6d1d2603287491732007c642474980ca1d243ab875f01fb03f45ee85b717b11d7e00f8cda8eaf1d24032875701fa16ec5ee47578e9201943a887558b761d4e0108dd28ea30194201859a8e9b36dc20185bb1ca11d26032833f036a1d245ed84ef803e13ba3a4c0650966019439ec01f075d11be23785388de332142018c988ceb37442cdc5b51b9d03f65d480fd1731084628b8431042209fc2574137826e096a10cc69f0de2091433a411b848a046a09bd109026d014e82e869f04de141c25492030432014a2bec4f905d60a1c18682c889f3095c8bc827506120b22272c40b0afa101a124cd9b0b76367205fc103017e032e12b80cb04b1057e30d84f908523ca420384eb09da11148d9830d1e6d0296214815f0491019639e859b00ca113c83580a480cb019427287fe88d314241a04065804a0192029c26f001e014c12b40a5a2da113c28f80a50d1603c4203869f090e10e6060843887db113c203921508d20fb41a946f18d3e09bc837800f09e6147c12b82eb050e0c347ba9177001e09bc1da8f668b2f165c37845798b6a15e239ec59b00ca100c27284ce8bc3323c2da8c8c8b3713942f084e50b351ce6285855709f90c06227868b01e2101c060908d242a0c041904725803e165238bc0250b291c4611c8d9f0b6e368a37ec5b71cd91bc673686df8b6e39a236acdfb0b6e37fa359c6b11c7a16d471f46b18b7616dc71d46a59dca16d4773456b8b7615aa272c02100c9042e27484e5088a042a34ec5bb1495198600c8a748c93006455540658c92198403287c303691a0e2ae84668ccf006453f46658b6e31ca331c2c100be468486a868522fd198603286490a96198415a85eb090e1f9a330c517086209ec13f80e48c9f10c413d827f0d920392324c0650a2e16cc2f9863d803e18ae2ca86279a0216dc67e45f38b3617865fa85b717e1005e2ca80168b930064515859b8b6a16ec5f945978b6a16ec73545958b6a16ec67f45798b7631c22b5c5b71dc50b5671985bb1c61019625c806505aa02942adcdbf0a5b16d46de45218b6a379a28dc5b51b7d13d66d880c58b6a36ba032c4f509720c5c16a844f0a3645b407880c1080e0c741c592150186031490180648a3741ac8b48f8e8a1b2ebc2da8bb089eb144c2d982d58e320b5400f85b5175d11de23b8de089bb16d453142d1889e101c345908d0c66021c16844d38b7637aa260c5b70b6a37b225dc2c1086e017c24e8f310c6209ac8be873a89730e8c6f685b71bd10e8e2dd83a2894f45dc143449d85823e4c3a88f30892716d452340a5889e147c043906b068202921c0c3811b6512361d592e888f70c5c00586a5000d11de2da8dde85ab007c5d8406d85aa01b2239c4210d610d66210835887db113c1f644138a2e4b120efc1df08250b4622784ba85430a8416841578cce055a1eec3dd04b108be11787b0848b141c122447188421aca148c517052111b62a3876888cf3d6c3b7428b88d20a2a190c4c50641114618d8f2a885b0c6c003441f8ab21eca20ac5550f5d103e25b873c8807061401542a38b5e0a8a05ec261083602f21ffc5bb1bc1091e13a82dd048d0ed67c984dd05e63bca1d2c31b0582017c21b8f9102660b7c43143a38b6a37aa1c0c5bb1b6109de13b8381072316ec5d14381803e0dae2dd8c8e86d32dfc2dd8b7c865f35942dd8d6280ef417c03b42b79b8216ec6df428d992a006452e4277974a007c648426584ca3e942a0426585ca085211cc5bb0b6a3682115cc8f00322962109c44503cb124c24486b8802f292400b8b7c835347d464541878b6a35ca0bdc02b0e29058e236808d06a5038618b862f07ca135c02d823921520272067d2c319f9032626583868137465c13a402b804a00aa03dc0c9013501de3958390805700a4070818700ee00ac07e80cf02c606a40f2817b00f62b9426b8ff309961d5456c407b82f6)) (q (ReplayFast.packedGroup 6 0xe0405f87c50756189c78182070c910ce601580f100ee10bc1b4411b81e201dc1b840f1802e00ac03b800b023641a498580f104320e7419c43a5804a2ba219ccdbf161e37a468a8dd11bda0ce4617428d851a061a1d1c66518dd0e0653a8019196102fe54a801919b500ae03b802b017e0e041cc839d804a189a1ccc077080604f21c0c0171ac636c45878de908ba374436184c0805701dc7348d75017e36fc01586fc80cb019460443718cce330a1b4cc9f00322992196c025198504f60128c8e817f04f405f4077865a01dc1b4801b09250da6012832c80ef0cb40d2807701e21c5a0edc6090971073600b8317233a145c0ed81cc867311f420d8148865b0ce4196814a86730cb403b842f0e32006426e432d80ee046c07884b8864b0e241a4829f0a6d092e28785f10896140c2b3824a863f466c17cc44b088a005c1ed83f282ab005c205840709ca12141ce8155078903c617c80f082c74854265816285f3002c27882e98b9a099c15bd05d09520392078c01700160c5c82e919d0be203c424387a5057a129c12b821784ce03920cec50302d6072482d85dd0a7208ec072826b0339076e28b816b0862076c13f862881af11f41568fe880ef01dc06b80170c121c5a06bc21700ee0bcc0bc80d7002e1f2c04d860908960adc17480990add0ba6021856e856f0bcc0d780170c120c5c28780e700b60adc04c85bb1942006453342b78a1e0c5c7dc8043065e16ec5888c311bc60a4677d86230df5085e03b80170c12085c03b82f302f21f2c148809b802e0b0421b851d0272026a148c2e900ee0bcc0bc80170896182415b8099802e016c118829126820262174c07705e605e406b80170c12010c10b82b682f3005c02d842d0c12102c20385f1096213dc1da82e9094a0d4c18190ad0641035e03b82f901ae005c304817881af01dc17980170c120be40d282a3035e035c18f85bb004a324218fc01705e6182418f85bb07010c7e2dd8017062e016c7dc8609004a302c57592c319fd0be603b80170c12035c17c82b307450be617980170c12016c142849d035e0cbc00b82f30c1215bc2dd80170c120c5c02d8fb918622c449618dea85e7005c02d83db0aaa3cbc0aa83b5091e0be418f80ac85470b0479891971ed60e9206bc07701ae005c304821681af0a8c00b80770c12035c159c0170a2e08c40ee42a3802e01dc30482a3036a0ada151c01700ee182415b8285802e0c5c28b8291236e0a14078827f05fe04e48d84179803605e2146c01520d105e6012869c818b100c00d8025146501de03b80c50e2e100c0bc4265802e1474213903f071212d400084ea83db005c28e8427207e12d4275800101a6096c35783710131034e7d891b101a609a414382f30131031603b80c503da052e0a5864c847316ec00c8cdc829700642ca413980b21224159814b027107b600b850f0be21f2c2258317090e05fc3d287a3081a0a9c15e8235051a08e412583e509ae07b42a5835b0a5e167410e832503d108e652d8019192508d6287876d08610316062807702f316d4646801914ad031603b8017018a1b0c0bc84b8830f15f43dc41818b762a5a032c51700c9031606280770302061c3e4845d075d061e03b80c5030216d400c8a9308ba28620c0c2350b6a006453e4179802e0f6c8b040c5830201dc2da801914e501de03b80c5030e05e42da826482f3055420182390b760a8c101838107e20eac20681790812097423a8259054e4bba151c02515d508e6201832c82ab055400b40c580ee03140c382a3065a08e41018369076210f419c85bb081a101c204844503260e060128cdc86d316ec0128cf6865b16ec0128cb2854716d42018265804a32320c3c077030e085e2dd80251989061e2018186818b01dc3e08403065901de00b807723f2011c25c804386f645ec8fc850f002e10c40e782fd26023f2c0214077802e01dc062815580ba151c15140c580ee04f42cd8077027a055429680c508ba069e2da8d60818b01dc09e80c482ab01dc3e3813d802e145c97c85b104ca03c203bc01700ee02fc2cd81158d8612e206bc5bb1b8102fe00b8517017e03c402e83db090a069a03bc317071602fc03b8fb9022a0da41d580d703760554311860d00ea04f410b8ef9035e1b3439d8f31054e079c1c04217984210f460a411587160e640d786cd056d01de1c580bf002e01640d78077042e135c1ad839906d20eac19186950d2e187477a83bb02aa015c77c871f022a079c61043bb9b560ddc6af43999b4a36ec6ab8b0518460d5e3b8862106ed085e1c581af0782085c2d6852d06d20eac06b81bb0c46055477c8875185216846154155840e08246aa40d79b5611746af40bf802e0c5c28b843122be03c413d827f01ca1ce424387a280ef0e2c00b850b06ae02fc26b851306b603c481f847500ee015c1b440779b4a36ec03b8d56817f0e2c28583570972005c02c80010c3602fc07884f70aba096c15e80e8817f1b2430d815501ae02fc7b3436996062c2421e8af286af005c28b8f5d22be03c430d8556863f005c02d86a70aaa459418f83c48547005c1ed86cf05450266056809882e3005c287837302e2409a182c0170216143c1ed930908960fca0afc01102bd0a8e2fd848f03260e2422292f682e30d5c238877f07760a8a078c7cb0be1024e2a392ea80cb0eac3c987990731) (ReplayFast.packedGroup 6 0x1bdc1418fc501b645b47e1927301de111c8dd810d21c205f20c0c6c30506042a00ac31b00ba001c3618179002a05f43b2417f80520cba0bec2831f8a096c8bc826902ae0b220bcc31b093201ec2044173805235920b8c0010dae127c050416f8e9a366a0afc15f0052033a0afc14b0236057c0b1c0270bc1057e18a8fc505061e3c8bc834104ea0c240274155a4e609d20a5c01d0cd1051e0a3828302c23fac9399076827b008c0138b6e8273008c0148b92826b00740138a32824f00a4640411b84e61c52089c1130b7616f46c841139b4616fc6c7410b89f2096a080c42102dd039e7a080e7019d03ae2da8d6281cf00e407380eb0b6a368a075c0391b41039e2db85bb1b3d034e24c8409081611840308425026a034a070c54700ba0f7c3b383a081a70f7c1cf40cf834e358a062c19b169d030e2a991008157005c5908413168d0296032925c8137005c54f4095a5f214d2022c3ab0a2e0112046c3cd227d021e6b085071bbd01de0068375002e0c5c88290fd099a0f640038455012a023488f80eb0ddd019635486e8808f16843b940458f2e1e4a015c01723f20dec8bd8465262e073c17e80eb024d005e00b802b089e101c02283db08f202941458352808b00ac2278407002e0c5c0228065008a00ac2d9850f089e101c205804701350116015844f0816101c2588047002e021c0228076814b00ac227801707b611fc0b9847881370b44190908c808b00ac2278017062e3e0c1858101008a174203bd08d02ce0c02032c16100b2030c3604047802e1824055804700ca100c7a080770136006c54a409b8156011c03284031e8201dc2da801b15250196015844f0156011c0da8674808f011c0328077013600ac2278407081a102c23a8149014a16d400d8a1a814b006c50c409b8056113c203840d081611d40da81490f5901960238065013600ac201844f080e103420584750292164204dc02b089e101c0da840d081611d404d81490f55026e6b0809988ba2c32032c0650806038a032c02b089e06d427a40478056113c2038113036a011c032859300ef005c015844f080e044c28f83170016001c34f816280cb00ac22781b5080e044c2ad40478ab6100c1bc4043a0be4bd2015c043002e1824023802b0c4d011e00b80430c121654015c02b002e010c02d842d0026019402382b30c1201da021c02b00ca010c28480130b9a09ac1088047019e00ac0328043013602642ca409b805614240098003084214ca04cc02b00ca010c284801300061734135821108421ae40be8077804a12e2032c017080a05c2021c04700560c3c03b80bf0056010c10980c4808700ac021809b014a124424380fb084205fa021c02b061e06bc03b8017008e010c28b81b50ec6112c35c84710e621f14115847502fa019404c8cb11812340467e82ad0199026633086490e56457203bc02b061e01dc3af8077008e00ac187809901364b8c3784099808e00ac18785170ec61ae40be8239030101de04c80770d9a1c5a062c4070842079203bc09900ee011c062809a813301dc04c80d18d9a12e204cc0770136026438c409b8086061a04cc04300ee00ac18781af0132144c02387b9056a026c10a90fa814b1024238840a813700645298a2d141629841ab8a5a8133010c01587630f72079435c817d0af901de023802b0a2e06d43b1844b0d7203ec243814a80cb3f4419a800106920e22023c01700560c3c1788375084a10840f9847106a5010e00b802b061e0d0412f80a501a23ca4282805902be1d0a015c017062e00ac287810b0be2112c023805b01c2039c032804300ee073428184bb064901de015850f0be21f2c2258043008e026c04c8077019f046c1b4404380560c1403b8043019e05546e840cf80560c1423d8047002e010c02d849d035e0c5c28780e700ee019406780d3004a323c6048ae9052233d2069cd63161e30bc1488de0819f330c0128dbe80cb0c5c015850f008e039c00b80e100b617c43e5844b0216109c81f851d1f720a7c25a83890132034c1a4825704b614dc13482b909e6060c0569288808f00ac032824b002e01dc28780470216140c2e7819d073a0da2032c0cf00ca0e640d28047051a005a032c04700560c1403b80bf008e01dc1b48017008e033c00a802b060a41a40d7807706e21f14115813900ca32c209cc3ab0cc219cc3ad40f18b6e2aca023c0cf002e00ac28785f10f96042c23d837b00864b9c023829f030e1ee409c82bb035614f429f84ff0b5d033e01580170a1e17c43e5844b0216033c13283e503da10c413f81d90f6a08d2067c02b002e143c2f887cb207e11d4182821900ee0c5c8bd837b00863ee400492e7078e023414b82d304ba06e406780f11c3636145a087d91d6503c61c986a31e16062c09e40cf9b622c3c6b18dd10f2636fa015c077019e046c067802b05e605e403b80f1039a0da2078c0170c120acc25c40cf81e2005c015805b085a0bcc0bc860900ee002c14282a309720cb40678155804a336a067c2f3002e016c216800b035e0e940128c8f019e3022078c077002e00ac304805b062e3c747dc82b3073a12e2015c07701e200ac08dc02500362922015c02b04320ce408d831f05f2055208dc339023600ac03b801701e20da428b816b036a457c218827f0b62111422580e504d60b9407d916104b23e942a083c7054e)))) (q (q (q (ReplayFast.packedGroup 6 0x145c3eb8f5d00ee1d1c13985b9029a020e02287bc808f0eac3de402b808e04f40328517058e030c01580830116387c74c8e55008a02aa045c02b008e020c09e80650186022c6f980c30a2e0b1c708832b162a1f4c32e818d04ba119a045c0830056011c09e80650a2e0b1c96984130929020e0158065012a05f2015c02b00ca04f406185cb00ca01dc04180470056397c02287a68057020c032804700ee04f428b82c7012a030c0458f5b086209ec047802b0b62119c07283c104ba1b2421a836f0e8a0ea444985811f39023e04580650a2e04f406186f70b7a0e02045c0650106011c03b85bd08261d3a03bc13d00ca145c16387a0808f022c032813d01864b640328095011604f40478517058e01dc05f80b3008e2a6c37b801919c1011e102813d00ca145c1638077012a49747fc862101e62a645098a9d075a02940398047078e028c10e90ef23e103ce09e8065012a145c16380771eb608147fc83832012196477a92c1043a02b48b383e30c0102fe059808b027a019404a8517058e3a6474d80c31c2201dc547808f1d2e16841e9900906b6195c87e86e5078e15fa059c715011704f403280c30106145c04a82c700ee023c37b80bf0b7a022c71b8e2b163a29d43db8e30811704f40328517058e1bdc05f808b1556006467a408b8f8a04f40328517058e0604052808b078e02ca05fc5bd017d023e28b8373204e0f5c28085af07a9020e0328095006e1d82032c0650462016c796813c80cb023c03281670eba04f40798515010644bc7fd827f047a1c540dc83fd0226396c7608ecf06c20394364901118c6097420d86e6822714540c8408f82ce4b640b3875d004e059c96e813d1eb6059c0898fdd1f8a0a9c15a825d011e138c00e8a1280cb01940b3812f0a2a1bdc01392dc82a73b242d08ebe80cb059c96c816700ca1d72097c1670eb901960b3811300ca3b1c102815d0506009c6734065804e059c0898197025e01940a98cdf19c2334467181871971054e0b38113027a3d6c7ee8fc5054e0ad412e808f1e36081400e8a9a80cb077c0a98ce119a2338c56f83c900ca0dda0a9c315027a3d6c7ee82831f8a0a9c15a825d009e079c3358f0b02fd04be0b38113032e04f409792db1eb63f747e282b5011e16d416b8ec91d8a2a7c0a98ebe825f4c2c0cb813d0102077c008812f1fba3f1415382b504ba09d40bf829b0cb24ccc77a821d03c504be0978ce2832f14440c8c6f7004e4b6a0b3c191012103ce2a58ffb225e3d6c2d584ff09b2119c16e8570811f0a0c17f80e503620a7493980f302ce023c215419183c209cc2de81911fba3f14153825d0b72138c5ae41918b72009c67e4187875207da0c1d14321a241ea0c0c3ad24ba1aa4908417f831a080c5a2873f142505f601b8d8a82e71454041415f85b63cfa01fc03f2615044e0898d7882ab016c118815509ee14447e381f922320ae4072827b22421be40d8415580b608c443f923304fe0394158825905ba07d208ec2030239054e1b083d2825f338466f8ca9025e28fa09ec6430d6904e6237853a807f145402e83e1047a00fa097c36707a500fe04e803f036504460a9840881df005c073c0e71b0100de08d80170af600dc6c0801701cf16d46bf40b38a2e47c4059933881b711f4995864b1e29018e01b801500c618240118b9e818f1b443194063849200de00a80370c1204f400a80370c12018c0174037806e04f401b8113002a031c8b68139050649cc12d917905720392063cf9300c70a0c09c403780c60e2c0778113002a031c06d80e7035e00dc3518691004e320c00e8a3315aa0eac7f38127260a3222073c0150222049a063c01502aa05fa003c05b0636001c160843702c23fc409980c709124d2a031c0e700c61da40898015082a065c2b2812f04ee4ccc939822e80c70054031876882ab016c0af411184620ed47c98437266213dc13f8111236d03be00a80ef0c1204e400a82c30c123f7409e40ef81de055409c416f80be0b0421b9197048d05560778113002a055409e4169804e32120aac78f06823f14141825b1f2645e479a815481df005402d86a70eca005402d815f01dd052e18d8fb280c715540318f5f029608c47799119251202b499f80e482973d7c1188283267a1e049994113802a044c0b4802f0296009c643414b8506052a0b4c113002a009c30481690b7a358c0108ba282d30b0c7ee923e82bf057c988823103221b64999829b02d1057e141823110fe13dc874414b82f6357209ad09523260fba00ac16f002a038a086c5110ded005600a8023099d018628882e0802b005408d815f00c2049c09a80ef021a009c641410d804e2b541d5907b0d461aac348860d1fce322417e851105c208740d44061802a046c19f814b00c206540bf4061850601843478195050645e412d838b02fa0b247b582ed1fbe481c7e18783089a0f9c04f40159e82043400a813c821b005408d86c301df036c013836a81b7009c648404d89321024205846108b213340264015802a3d02030c72302c20a0c93991e71f89005600a811b021a01848b680ef0302036a077c0ef05063f1493991790d1209d206dc0231749018603080db03de1bdc0b9818180460e42086c01502361b0c0bf831b00ba3ee40bc8180818f09640638132802b005400e8a5481df00e40118b92802b046c0af80150eca) (ReplayFast.packedGroup 6 0x16840148e0303f616b41e0881681f3014c012826b029e085c016820104ba03e402981e31c9207ec0148e6e81f300b402980f904224b5c0fd820d0b5a0f04107813f0756456440b841b02a60db207ccc5d18b6317c07c8ace842f03b42b38213805a0846014875c804b00b4969802d25b208440168201004a16d496b8ebf1d8a03e47644025801603b4016805300520084012821304422f9a109ccc916ee0c5c7c1421181da3e3c016826700a606942fb828704421d02100c01b015e0802106cd371a7203e469d4201840203b42b3802d00360832107ce531caa2c8472b80f91be508365368a9b151e2a6450980f91539078e2a68e9d1d3231540f18b38840300b40d040498a0e1524107800b02a201240d1826b0ae203942d882b9046e476a0fdc70d205a12dc1e141f98cc61a141608f93232e1c1a0fad149235d061e985818683a7006c1dc40e786323ecc07341d18bca4a32035c00b0a120dd4040806b01521cb20d0c02920f9054613381d0826f140c13381d3034103fe2dc932081db00b409e403d88663f3c19e402d80a600b401e81e5058a420424d906b0c6244e402c813681830a7c81080ec807b09ac8e0402d805a07b4014802d002614242e6825d0006103400b805303ea030401e80ff1a5a3a4c6288b331cee3a24787847d075a05420fac029005a004c28485cd04ba000c206801700a607d46968e0b1d26314459982ad1e2e008423e8bd3261639da060c0c1000507ce2da8d1e83db004c28482e88183122c20a403d802614242e6826704d60c6c1078549215e00f42b8852b0b62162c07282b923b502de28480b6805b00b406081b3a0ba00bc90182670365030600b8029005a0c6c060800b0c5e16a418d800b0c5e005c01085b717ad030601480c080af11f402b41b385ee0392016c02d002e00a41f440bb8b6e2c7a016c0170f0e07b4005801700a600a40168e4518a22ccc05d8e93036639dc36185a88367005c005805318a22ccc05d8e9320ba009466581d9025e07cc744412f8376036e311877081770ab406d8e77261616a2016c053002e00a40f681f520ba0444363802d002e008405d86c30ff102ee00b85b51cf100b6097841b00a600b40fc813f075645640a48021064e405c012825d08ea1a5434c8257081606cc30e863b23de3e9477c80710176206410083f508b507e600b809683eb00a407f41f38a0e085c2e641ed805207b4014801b002e114a060c0c103db006c00b8a888183005c2db80c083cb00a408240ff802e03fa0f1c41b2525077e0148a3a83b30a04224412f8b6a04ba088cc1f0221048600b812083ab102490f817e836748ac205419789ca005c0cb87290811065e90f908d02fd064e55885bb155d03c62da80f0820b005c081c0ff1d2616ec74840ff8b6a16dc74a40f9840e0eb407c40b7816e03ce00581d50cfa012206bc3a71df1030e1a690e080d30c5c26b83e500d1014e837826f04ae0bac08280532342040c3d84053820a06cc34f850700a6005c18d8029032e030c01080f304363ee439184d50c1603fc06b8025199d035e2db8e7701ae3a22082c1b3002e0c6c00781050c5e061a082c05303661a7c837826f04ae0bac0d2800f0a0645dc08282c906363e0c0c9410585b2498a07bc10509d203da0e6c5470e91039e01480e6836b003c13791a1041a06d412a81af835e3d9a0dac00f04e20a840d04103801e0c340818f668367014c09e41afa6263cfa0d5c6970d520eac292932a83530b0c83741a7841e153a0bdc0210fb5011e1d4804681cf00845e54035806a100c0bd83410a12005c0ce8669003a039a0cecf290922186c214840100220cea0cdc22325f505ee01a84030d5a09cc0bd40c78cf6142400881a31fea3c22060c01b151900d60c9813d0682141406085010022031c01a83151f05064e01085f2818f030409e8429080e10242628011018e122419d40c1827a08cc25084290812004427680c1032500d601a8429002e00440cd84471e521d0c1c383368337005c79487290069065e0fd8b36832300a40128b7482cf16fc0b3408981120a5434441878042061a0c7c2030189036606c8be8830f00a432f4043863a010a036c60300d906062bc83a282ff005c89941578612055a091c017024505f66ae802b80560292044c0010111013e18a804e82f3081c0c741678b723b6a067c0cf099d05368fa86ff0b1d03de21184ec819f029401080ce806f018c01b40f397ae16dc5e940a581ee17cc05280f701e6145437b87fe814b029407b8027002e1fea09ac2ed045e0b2207bc02301ed04ce7ad80e88227005c2a38135076e00041ac8fd081ef029408985150dee005c00f80f6817b02f412b412f802e391a089c0a50bf203ce0ca80a48187383c05fc5b71c1502ce28a86f6814b0294059802317ce008c13c40bd84b60974153925e81670294011871a815716f42df8ab2814b1cbc05285170dee02ac00f92dc8157007c15240a581221d7204ac3ad21b9023e2b691f70b1d022e7cc81ba810711f408e4037806e35f200cccc700322a0203bc1610265019609f80bc809b1454228404582f20132015c13d00ca145c16380c3005615642a280770fae3d7496980830d424a8c3de8045087d020e032813d0a2e0b1c061802b00ee15147ae92d30fae15646c68e230106396203bc13d0056151403285590186)) (q (ReplayFast.packedGroup 6 0x4b32002cb0d005e30b40fc8d13027e069c27d8005063649d461384350e39069e0fc8d13001600bc0d380491bbd069e6de81130cea18bc28680231b92005c6eb8c270c0900be0178dc900b7005c034402f802600bc011842d00b61432017c02f01f7008c286402f9bae004c089805b034e00bc07d41139bd2134c08985291bad061e6e4801702ab16fc6eb41138b0a03ee2df8dea816b030c25c40338226128405a803301f6061c0aa41e3a4d608141b240d784c2035a0e9c00d01ad054618d8315062e05420e1c309048106f61e49030833309140cc41b382d60a0c7e2868704b5053e2e6816b029e3f940e393330e660f720a7c16b038e0664137814e835f06842f941a5857a0ad425740ffa236113429485510336005c2ac826301fe0fba0d0c0a50341068e82e869f048a059a0d0c50d0337009420180ce8333071c9874193807e029203ec16b00fa179a0c7c5070d3d036606c8da6831b07ac2238100830f0df42d84147828e02920c1c09b1e5505ee36180a482cf05ac007826f035d05960c280a50d8600aa0aac3b708420cd201cc0250071054e0118ba717522aec5b292c3175d019e033839b10e5054621a8457184e0bbc393414f815248f209dc027079504b6283816b03863f92080c101080d03fe18c90e10d86446c24b846101fe13c409681fd0e4217ac2c6854105b212fa096c6c3025903fe07f812d80462eb207fc45109a217d43b340f582aa0292078c4f709e20afa06bc203031a196c32e840d0c42035c19e40d9804a35a42018e0e818b008c00e8baf14c6002431740aba5be02762dc80348137145404e80250135027604e80e70235027628a809b80d214542dc80938b6a3762040cdcb0b6a372203fc5b5185d01a66f485bd1bad007e011801f192d010610480f8806b16f46f4401b81e2037c06c80df01e2006c0558035080616fc2de804100fe0f6c8bd806904063bb425e8edc808316f42df840300d20ddc34b86a91d720eac1a8932a806b037c078801b0156037c0788017006a0f6c8bd809b04060204049835506b60174985837700821a5c04e8323043a0ec43cd87848137100c00b80c4806b037c078803504060204201801706ee1f4c75040818806005c2878513246e12f491a403581be005c07884030779006e06f80f1003602ac01a8403025900d601a80d880d3100c07f403586ea135c20180ff040617642dc85bf0806059c25e8eea8037037c078801b0806005c3208069002e176401a8397033606f43c286ea806b005c01a800d0bb2100c18b802501023e0c26f813b013603d47618c5b01063a5a09dc017031d026e0de8403097a42ac1568ecc8037037c078801b0806005c55185b7013504b600b864080d301a406c40f5802e2c842ec8b4481b3100c00b80d88157006c2018017015501a600b840309ae01a41ba864080d3005c2018069006a1902034c01700fe006c547801700fe100c0128a1314622a8c04184df00d2074a078c0df004a005c08d40ab815607c206cc0f100420362078c0210b6e16fc5f240eda2f2096c07a8feb02ca0b22073c4030279038602e80e1090a11b206fc0df004a100c07385b5005235fa073c025080600a46c040df8052040a06dc0f10325035677c812d1e1d02be2a290b480a7141c0a881d90bd10096057805301da009428381510a8a417407282bd04b2157412d405381da014c0124091858a41748c08059027501ae283815101ca070c15a826b05c5014e2838151007b41740a9402d84ce45dc12b402581da00942c2802d03c2036c016c0df00a6035406f80af012211ec01e800b0b5a01ac029802d086a00940d285bd0b721d1c7748ed91dc6104411185a12616090c44540df805a014c96a803d005a01ac0488053086a03b401285510dda069406f84f125d641740c182430336053c76892d7004204fc5b4880a81bf02bc048847b02a2176c01e802d0016014c0358435004a06940108ecb0446125498582430e6e2f945f38b690bae2232048c091005a009407380af815e068a035c03d004a03b40168053034a14248e480df016e01ac28c40df804a03b40c380df041603b4012818701be00b40bd4187804a004c0c34183805a125201ec1990016060c01e8024833302bc0c1c02500fe00b40c180e78016039a0c1c02d004a01fc0d0403d80420c647d9871a804b03b40d98024805f00bc2848013007a060c300402f85ee00ba0c1c6852406099c0a9c5f701c9036e01692d8804b036c012815308f60242079c50301e5054e05780da827741747c786f3058a04ec13382f5050d036e01281a308f6084a012c02d030600b40a9802500a6036c0cc81e30b7a16e406a8d4f200e3b8a0f1c0af001643341054199804a036c284874681b7009428484f1005a014c0d18199092a4b540f1836d083634f410892d701b61bea0f1ced109023bdc34a861d0ee24b5a0ccc00b00a600b4284843501da1bcc8668199092a0f0402381e300422da20f1c87325ae081c0108be0834700b42b1418383c24b620a9c7a125a500960128153040102be00d80ae82a7002c0d1884504b103e61d68182804b00943d080f9004a08042de8053012207ec06a85b91a9e3b8c8038e6881f30094100800b01220c5c7c1820a812300a40484025842e0094100826b005a014c0a780f91872384470f8e1d162a346471083ad027e) (ReplayFast.packedGroup 6 0x1842d8407d8296005c04b84e3062101c6201815080df015c00f8505068200ec0238229031a05543eb85890b16145400b806f01be0202037c01f045206343eb85150a0a030c02b803b09be0d04046806f00e201f420180c680fb021c60a4071824e01ae201806a80df0004050406b805e052c01387ad01ae324a029c54520220ad416e84c90b0e15c2028c01f0a0a0d0401d804701c9012e00b846302fe0f9c0b88002808f0c1c1848f5b03b209d4065403b83da007e2a2831b003e426401d8599009500ee00f818f0076011c2a2831b2132009402b8051005e01fc02983a701e20652029c02f08360c9c2da83310d3202d45324051803e0094017801f004a1eaa023c01f00ae41740c7811100d63d6c00b8025007600bc02981d508ea125c33a87ab0292106c0638c248077011c01d85450636007c84c804b9eb601f2023c01f004a005c6da8027192a014c00e8a5c8077007c01285450636426428a855a803f052c01d801f02d2007c023814b002e006c0148d68808f011c00f80cf0076005c6ac81150356024200fc0470076052c201804b00a2007c33a802f0b6a11746d8401f802e1b0c00f40518076011c0258403005e052c00b85b51b9636c422e8675022a03fa025c03b0806156a023c04b008e052c00d8af4809b005c03b404b8806011e3d6803b80ae029436184df00c2156400b8f5b01d217d40598515009a3fec11e80af029e05fc0dc81cb0c9e1de4025800108ea042409090110996097402880a3007601bc0a9804726561a8c30c869100e204fc60c8fe7183901be0a5801703161974354932b00de04ec700406f8c42080c037813f17fe009c0b6403b830600ec0c582030cba1884037813f035900ee01d874a8307052c00b813b1bdd048e09184c707cd02be28a80af063641b40c180a5047a07720c1c14b0306100c00d80e28307005c01785b51b960074532417d829605f425c40ed81c2111c361814b01da0a0c25c86c303c905f600d86b282df28440f78a1c82db005c61f81ab1891038624780e0822b045433a401f803e064428641699aae006c6b3415d8036117421e8b0882ab0c0c0b64153802e05a46bb4151802e02020a7c515225e3fec11e842d04fe4444944414b81ea00a407a811308060412089c0f5004a033c304871081eb03d408940898112140c0e48511027316bc09c40898a0616bc0444113813a4b7c00b80810046076c28640f79dfe0e3a063c02717ed02260e2851101110316005814e810f0cfc06f4009801203da010c33f010d007e010801e816b188c3be40ab804a100c03140a982fa005c6ac4091805e16d4048801d004e29940298c9e812316d45878d6300460ddc28686091b6102360cd80fa80ef16d46e540678b6a299202bc0b509b60b1402b906f0666019c02b8333058a41bc01580aa80cf006c20182ca80b316d46d840578de63e3c149808d0a0e151413a82dd05be0c1c3cf802b086a0b142ac87bd00ae15a4033805900ee0a1a033c19b0152309c03340578a8a1e7c0468507005603143798f8f052609d416e830709b61bb42a083bf06260a1c2ae8221047e015a046c5450de63e3c14986ed011a031491491130aed023682e86f31f1e0a4c12980c7004a15143cf86ed0cea00bc61381510122060c28685b91b722c1c0468dd4818f15143cf80251faa02aa062c545058a17aa05ac6cd0a0a0c543798f8f0a8a060c2ae409b804a027204ccc2f0b6a0012044d1510a71021e0ef80270ca501a600e8a0a80af152c04d859c806b16d4017c069000b021c0178de5000a02d46ed4005802e372401a80171b9202646de8361010e00146d780c51a2602246b08023003a1434531800b161a4c2c33a8057228237ac34a861d0d3e014c61687711bbd021e00b8dc9013236f40448d61005e37940028daf09e213cc04385031bb60d84011801d0a1a298c0058b0d0296081c19483b10cea0bec10e86d32061031600b8dc9011235840f58a63001641a407d40b58c8a12e204cc0891ac2004c00284b9005a0ada044c05b000a36bc04e84b91bae005c6e4801d14c6009c0118c9d0a1a06fc3618dbd013219d202dc0051b5e377c102805b1b9202746eb84b90d9a344c0448675016a43846de8b0d081a1dda044c0051b5e00bc6f284b90a96081421e8dbd0f22009c64e801d14c60034062844d011217ac20482a7084a42ac1bf815d037240da044c475090e0222062c02f1bca00146d7843d1b7a1e44203840b084a11d42488089830a1a9c1bf8089185a41e4586405f84060572024c4b90af6012464e81d901d1012600b80271b9100d60138c9c805f12e401a838d1bad001e10383ad01a900160178d1309b637ac0c3802f1a26136c6f58155000a00bc689805f063600745318027193a001c7dc816e805f016c6e4802f1bae008c28685bf0c1237aa017c02f0226016c6e480051ac20c6c06281db02a500be0178a6303d601a2017c069001a0c5400b8dc90c5e03ea002c005234209bc0d48deb005e031c0aa402f800a2c340d48deb2342344c08986751b7a12341d586a30d2200bc53181b5226a140c6ed402f800a46846898b0d035237ac08986751b7a123435186911ee201246ed8ddf24da061a002c02f161a069c0028a62834f044c33a81a71a26136c6f581eb02a9069e6de83ab034e07ae00b801d1b91069e6de8dd7184e))) (q (q (ReplayFast.packedGroup 6 0xc8c2358695004618741a59050806302c438586110e061afc32883b1003a0d7403680310e6a414431086190ce21a8c011802706860d1494686e905ce120c0ad868c8063081c018866b00461b6c1a58560806300c48fa403b840e0ec402b905100761584371860d03a1015e310867103a100ee30184ad02ee0ec412883f9007615b4191835f0bca4a34336860d0dca009c0118343068a029c1b186250c22178c32884e10b06130c112815a80771a5477a81d0806f081c1d8832725561a5430e8ef50d96414403a928d0b1e09441fc85e501621c2c3088023003a029a006c00d0076015c0328207076200742da806b064e4aac34a861d0d96414403a858f04a20fe40588023006e1c2a035c03b00ae01942da801d0762081c00683fb081a10242038475087601ac194871f064611ac12786930d2a1a6c30e86cb068e41442c7802307ea029c1d980b080d716d400e83b1040e0d7c1ae836100d61b8c37a858f0ac2157c25580730c3e188431b86470ce247d4946824f05560aa42ef85ef027e1c24382811902ea009c307863f00fa1754147845f017101f614480dd017101ce77c814100e901ae10386230c1a414477c807523ea09340a1841d0046477435e40658076015c00d803500ca015c2da8009004e33ca032c05700760034087800902960434141917904b6017c76b806b059204d41b0811f02ae3f7c90392c918d2421c09f880d0ba6204202fc2830dee1454037805f00c5015e02b867100fa01cc0048023034206ac3618eae80af01f4039805700ca00ec0048081040601bc6cb40819fee079a03ec05700ca00ec038803b003a01cc02b806500fa19c40d5817b152901f67fb928c80e70034039801d156501ce01d800d0012015c0328ee700e3052c37b82830366145405e801480cb003403280271a01019602b803b021e00240138cf5004606bc3618cdb08ba04bc64781a31811015e01d80090036015c33a845d1bc2358c103812f037630bc306900f20dd015e01d801b00a3015c25c403b8052052c27a804b063a00240a580510076389c02b8e15069e019407b83c9016638b201dc04b0076015e3618023034100ee0a5803b00ae16d4027403b80a2012c014814b1f8a0974037803b0a46022c94a406f9fba0ad40ec816b01c90146086805080cb00240a580271959014602b85b500a1015e0a58027196101460a5804f804e32ba01dc06301663552006c00d02961ac2006c00d001215aa006c2ad07f6081c1d8928d0ce219ac30686210d2e1b6c8de807300ea3be4936856d06460c9c2c7855f0ac20fdc256835f081a17b412884070812107421d84750d7a1aec35b86150aea1b141a585a7079e05642614009801a0024027801b097200ec028801d01b50026006804f003612e401d80a50012151c02e84e701da00ce013862a801301bc01d814b002a00242dd800d0b6a2d7c027801b097203f422e85970fee009c315810d0506015a004c06f0076052c00a800d009e006c25c80a50012165c3fb8033030203f403285b716ba020c26f84a3028e4992032c00d009e006c25c803b1dde2d8406682a7004e096c141862a801301bc01d814b002a0034027801b097202940388eef16c211741bb80fd0c72151c0e6805d1aa6139c00e806501c2002406d407180de00ec0a58015001a013c00d84b9014a16dc5ae845d01fa151c0e6805d1a9e139c00e847501c2036c08e800980120602037c00d009e006c25c831b0a8605cc05285150b3213f42cb803f083e03f422e871080d70c2418682c9232d015e006814b04ae096c0858431057604c487d40558b6a3452028c50700a1014e0a58e3680a304b406281c70476481a027c00d0097052c3594047808e3f141418161267645e4072404785763d6201dc00d020900de30880a6803f052c00b80bf01b1003600f85050fae0d0401d804700a6014401b846704ae09f4025801f0a0a013c00687d7068200ec023805300a200dc12b827d08ce030c02b84df080601c403580c6809f007c28283410076011c3eb805300a200dc12b827d08ce013c0108070809f007c28287d7068200ec023805300a200dc12b827d08ce012e093801707f6013a01bc01f00760fec1148017006e012c0c68127009f037c054404b8096007c28287d7068200ec023805300a20a747b485450296013c006800300aa08542078572809f007c01b80710452013a030c0170191013e0c68020806f007c28287d7068200ec023805300a20a4c12e9197054e08a40a5801702e600dc027818d00c201bc048807c80df052c00b92651c15018600b806124ca138c599406189c616d43e2404b803e14143eb83410076011c0298051052609748cb82a71ed2005c0378037010e025c02580610362013c10e81e909c619ac2da8f0b14361cfc5a9404b810201bc00f85050fae0d0401d804700a6014406182290a8a015c0a581c3011a0634080804b09220a6204bc01f0a0a0d0400b803b00de00dc04384030fae011c029805105263da40a580970362016204bc0870102007c2828341007601bc3eb804700a60144149814b0386013c048c5b5003a29d2043c081003e14141a08017007601bc01b84030b3e1f5c023805300a20a4c12e9197054e3da4061814b005e06c4027821d010e0074539408783d219b437284e316b23bf459f4081802e00ec037803700e2) (ReplayFast.packedGroup 6 0x964095800f002206bc01f8ffb034a065a008c00d000a145437b84670c79003e0cc8167001e057a006c00704fe09ec13580e4800f001428a8430800b0014006825b04ae001c28881b6800f001c0a5817d015600bc02c800702fa02ac00484770022001c0be80ab0cea00541e4800d04b60a9c04a8b0f000e05f40558034802b001c0be80ab0a4200ba008c01100720792008c1950971003600a8009003e052c006801b000e018c20186d50b8600c416a400d80220e2c0068007022a008c0d74011800e00a400f8007001a0044006801f0ab6003433a8007002a018c004815c803f001c00a80630296007c00d84030d65007e003801500c6003401780050a020d040a584b901861b3426f807f09ea098400e85b514ca074c5874015800a140c00a8013026e173413580e5001a00140a58015016e001c1408020802b003401280050012052c2ad80f3000e002400e806900622982008c009029636ac6d280311605003613f80e8800f003400280070a2210c2006c005000e1444004801704f600340e7801f02710036002800704f60044052827f021a14440048017001a14042ff813903ae02b401b81552512005402e8122806f00240a580d30d9a155a006c017000a001c13d8511001a007e279868302050056056809e801b030400280090a6e005c0064011800a0024044400d89960e12003c00d003d00160088007003600540248007003600140264015800a005c09981028023001400b8e8d0b6a3a3a006c0170036371c0268048800f052c00b83e9000b001c052814b000e00140068015006e0c6c0088f83261618ca01bc0330506011c0854015802600dc98585090026000c212800900c20f0c845400d8266001a002c00d000a1b7c2dd8005800e0054002800d0076018c02280090082398c0138071198901060b28051001201040138cbc8083009c56c8cb7008232ea022d26700120a0c7e2825b04ba0a9c92f804480a30a0c12d82a71f8a0974004925f1cc6017c591403b800e003401b803b00a201bc7354051801a499a022c01d14f500ee01b85b5003a29fa01bc0090296002c0e38245033d001e0288045006e0034004803b000a16d425c81151b7e378423480130a12173404c825d000610343668d15000e1eb2028c045006e003401d8015000a143411383d10b6a36fc25c814b0486005c009850901860fac2e6888903ea17044434045806e00ec022804f801216d46f04045806e011433a803b0b6a005401b80631bba01045874045806e0142021c025005d00ee01780378036001200ac005002a3ba42db8eed0036379c5ad805f004e33ea00ac00d000a005403180090b6a16ec00d8eeb00b62d6402f802719f100563f58009002614242348003081a00542da85bb1dbe31ac77585cd0d9a030c12e870f1d62001c5ac401580261424001840d08d200247708ee918da16dc77680c30b9a1b34759825d1a9a001c5ad40058296010c01b80150076001471a85b51c6d0016012814b008a016400240458a12004c004814b0d66030c2e6826b1eb612bc04281ff008a16d47178e1901f22c6a022c009029638c470d80f9163900ee006814b1bf6052c3894037801a010c0a580370076029400485b50d66014c58e8e310d86010470d403b8012052c71a8e2f1bf62c6c0208e1901861aca01bc037000a100c0a5803a806f052c01b8045005203ea01bcdad080600da022c009029601140148dab00820452022cb03080602ea021c14b022d0036021800d043d010e022800d00ae00740118027035e0194021838b0d860174027826d071601c450d85bb02dd013e02b801b0229010e00d8361001201ac0278675008606f2035c31d15ba149c0de404f80e2013c504806f01b5019600d8b0b142e01c457240578296041a027c2830179011600680090881003618e800902960034018804f00ae0294031804509be011c0328ea308ba389a032c031063a00240a580651c5a0d3c0fb8e1480cb00c4004845d004e3352022c009002e1b0c02280651a91015e0278031001a002402b806b1a9201bc3ee406b801201962dd8d4680af1b3401880090ad60024352404f805200c40068009009e015c3668de280af00c400483fe809f00240a58d1b00363442018c00d076200c4027820700ca16dc02b832725561a542d285a30c3a3bd4828807523ea4a3481482cd044a0abc00e862d0d010196027801b040e00c41d8800d0b6e015c19386950c3a3bd4828807523ea4a3412682cd05ce0abc33f8679004608b202bc2070762171420c841b029a163c37086e30c42183403a928d059a0b9c3098144809f013c02b849b0095015e018800d029607ca027c031001a052c0f9814b0816110c35940378b6e38e2018c00d029600c468e80371c321e7401dce3d0b7638ea01bc031076200dc20683270d2a19bc0a5800d1a3a00ec18d8079035e01ec027403b829611d424c932b1c3100de018800d02961ac40a58e3d21023472018c3b1001a081c01b803100ea1884370858f095619c48fa928d05ce0b3c0bc81290bdd00c601b840d076200341fd8177095a00c4047814d0b1e1b7437086e30dca188434b860d20a20c8c946824d06be0d741738027004600a40538343068a189430886510cee056c116840908ea15fc303861709c100c62568207076200ec1ca80b1082e1c2c00e86110062)) (q (ReplayFast.packedGroup 4 0x6c002800101ea039c089400583c2000496c4003813a4b7c000c005000600040cd804a800b006c000c0010006005c01785b501f6372a001c005000600940a580e30006100c02580058036000e0008003009e00ba001c14b000213d4000802f000603ac0008115000212e4001838b001a137c0008007005e00142da879100122c3c5328ddd03820622004c007000200bc00185b50716003426f814b0012078c587819d075a002c61785c50b8e0352006c00101a1002e38086e30caa201a001c0050006002c0a5800f005a00f2001c00d002614242e6814b001200340098509000200bc00b825d001e0d0408a80030f5a103404c86cd00ce01547878635003a18746d387711b89003e00084b8801b00040048017000e371400e8a60800f0004017851b000200bc000801700ee000401887aa8003000400285150dee1b3401980010d9a0412000c00704fe000487681250bf9000600280a51ff6001c13f80010d921362000c00506361454795800d014a08f40c986f7001e14040a780010bea05fc24381dd08e60cea007c00506361454795800d014a3fec0dc81930dee002428581d5039e14c423a8467078e097400781d508ea058c0c5865d0d520e4c00e80271479003e00b80ef03161974354839300310036003827b04fe001428a86f7001a) (ReplayFast.packedGroup 1 0x28003000e00040154007830a001c0048001085e04f2004c0070136000401280930085001e000811a800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27116 : (runProg 6 (evenMask 217) (s27116,get4 s27116 0) p27116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [15] 0 0 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h70 h73 h88 h89 h104 h122 h123 h126 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s27116 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5092,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1098,(R (R Z6702 u122 122) u123 123),Z1098,Z1098⟩,⟨(R (R Z2105 u9 9) u33 33),Z7181,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R u127 (R Z3262 u123 123) 127) u128 128),Z7652,(R (R u127 (R Z3262 u123 123) 127) u128 128),(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩⟩,⟨⟨Z310,Z5552,Z310,Z310⟩,⟨(R u89 Z1398 89),Z6848,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2318,Z7307,Z2318,Z2318⟩,⟨Z3595,(R Z7779 u122 122),Z3595,Z3595⟩⟩,⟨⟨Z600,Z6122,Z600,Z600⟩,⟨(R u32 Z1637 32),(R Z6958 u70 70),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u113 Z2551 113),(R Z7397 u123 123),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3868⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6389 u122 122),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1860,Z7069,Z1860,Z1860⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7537 u123 123),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4816⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R Z5206 u126 126),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1160,Z6733,Z1160,Z1160⟩,⟨Z2164,Z7215,Z2164,Z2164⟩,⟨Z3378,Z7669,Z3378,Z3378⟩⟩,⟨⟨(R Z352 u67 67),Z5966,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1456 96),(R Z6867 u123 123),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2343,Z7331,Z2343,Z2343⟩,⟨Z3660,Z7802,Z3660,Z3660⟩⟩,⟨⟨Z647,Z6197,Z647,Z647⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6994 u70 70),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2647,Z7444,Z2647,Z2647⟩,Z4216⟩,⟨⟨(R Z933 u81 81),Z6454,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1920,(R Z7092 u122 122),Z1920,Z1920⟩,⟨Z2841,(R Z7565 u122 122),Z2841,Z2841⟩,Z4910⟩⟩,⟨⟨⟨Z180,Z5261,Z180,Z180⟩,⟨(R Z1196 u88 88),Z6773,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2205,Z7249,Z2205,Z2205⟩,⟨Z3441,Z7733,Z3441,Z3441⟩⟩,⟨⟨Z498,Z6026,Z498,Z498⟩,⟨(R u89 Z1509 89),(R Z6892 u70 70),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u48 Z2410 48),(R Z7359 u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3738,(R Z7821 u123 123),Z3738,Z3738⟩⟩,⟨⟨Z679,Z6262,Z679,Z679⟩,⟨Z1770,(R (R Z7014 u70 70) u123 123),Z1770,Z1770⟩,⟨Z2680,(R Z7476 u122 122),Z2680,Z2680⟩,Z4746⟩,⟨⟨Z1005,Z6550,Z1005,Z1005⟩,⟨(R (R Z1973 u70 70) u104 104),Z7128,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u57 Z2947 57),Z7596,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4930⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5395 u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1327,Z6813,Z1327,Z1327⟩,⟨(R u112 Z2269 112),(R Z7275 u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3498,(R Z7760 u122 122),Z3498,Z3498⟩⟩,⟨⟨(R u3 Z520 3),(R Z6070 u70 70),(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u96 Z1559 96),(R Z6926 u70 70),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2471 48),Z7378,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3816,(R Z7844 u123 123),Z3816,Z3816⟩⟩,⟨⟨Z761,(R Z6341 u123 123),Z761,Z761⟩,⟨Z1821,(R (R Z7036 u70 70) u123 123),Z1821,Z1821⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7498 u122 122),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z4776⟩,⟨⟨Z1044,Z6610,Z1044,Z1044⟩,⟨Z2019,Z7153,Z2019,Z2019⟩,⟨Z3105,(R Z7625 u123 123),Z3105,Z3105⟩,Z5030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5107,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,(R Z6717 u70 70),Z1114,Z1114⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z7186 u123 123),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3318,Z7656,Z3318,Z3318⟩⟩,⟨⟨Z328,(R Z5564 u126 126),Z328,Z328⟩,⟨(R u32 Z1414 32),(R Z6853 u122 122),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2328,Z7314,Z2328,Z2328⟩,⟨Z3616,(R Z7788 u122 122),Z3616,Z3616⟩⟩,⟨⟨Z614,Z6142,Z614,Z614⟩,⟨(R u96 Z1644 96),(R Z6966 u70 70),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2558 113),Z7411,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3876⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6410,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1870 u104 104),Z7075,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2819,Z7547,Z2819,Z2819⟩,Z4859⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5214,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1165,(R Z6745 u122 122),Z1165,Z1165⟩,⟨Z2171,Z7221,Z2171,Z2171⟩,⟨Z3394,(R Z7675 u122 122),Z3394,Z3394⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),Z5982,(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨Z1474,(R Z6875 u122 122),Z1474,Z1474⟩,⟨(R u48 Z2352 48),Z7336,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3668,(R Z7806 u123 123),Z3668,Z3668⟩⟩,⟨⟨Z654,Z6205,Z654,Z654⟩,⟨Z1749,(R Z7000 u70 70),Z1749,Z1749⟩,⟨(R (R Z2652 u50 50) u51 51),Z7454,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z4733⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6465,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1930,Z7099,Z1930,Z1930⟩,⟨Z2866,Z7571,Z2866,Z2866⟩,Z4914⟩⟩,⟨⟨⟨Z185,Z5280,Z185,Z185⟩,⟨(R u32 Z1203 32),(R Z6777 u123 123),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2224,Z7257,Z2224,Z2224⟩,⟨Z3447,Z7741,Z3447,Z3447⟩⟩,⟨⟨Z503,(R Z6038 u70 70),Z503,Z503⟩,⟨Z1516,(R (R Z6899 u70 70) u123 123),Z1516,Z1516⟩,⟨(R u127 (R u112 Z2430 112) 127),Z7363,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3757,(R Z7827 u122 122),Z3757,Z3757⟩⟩,⟨⟨Z704,(R Z6286 u123 123),Z704,Z704⟩,⟨Z1796,(R Z7018 u70 70),Z1796,Z1796⟩,⟨(R u113 Z2714 113),Z7482,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4752⟩,⟨⟨Z1019,Z6566,Z1019,Z1019⟩,⟨Z1989,(R Z7134 u122 122),Z1989,Z1989⟩,⟨(R u57 Z2956 57),(R Z7602 u122 122),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4934⟩⟩,⟨⟨⟨Z262,Z5426,Z262,Z262⟩,⟨(R u89 Z1336 89),Z6819,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u112 Z2279 112),Z7286,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3515,(R (R Z7766 u122 122) u123 123),Z3515,Z3515⟩⟩,⟨⟨Z544,(R Z6086 u70 70),Z544,Z544⟩,⟨(R u32 Z1580 32),(R (R Z6930 u70 70) u123 123),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2477 112),Z7383,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3823,(R (R Z7849 u122 122) u123 123),Z3823,Z3823⟩⟩,⟨⟨Z771,Z6350,Z771,Z771⟩,⟨Z1830,Z7046,Z1830,Z1830⟩,⟨Z2772,Z7503,Z2772,Z2772⟩,(R Z4782 u126 126)⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z6618 u122 122),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z2025 u104 104),Z7157,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3151,(R (R Z7630 u122 122) u123 123),Z3151,Z3151⟩,Z5060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5154,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1130,(R Z6723 u70 70),Z1130,Z1130⟩,⟨Z2145,Z7198,Z2145,Z2145⟩,⟨Z3335,Z7660,Z3335,Z3335⟩⟩,⟨⟨Z335,Z5675,Z335,Z335⟩,⟨(R u32 Z1432 32),Z6857,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2333,Z7319,Z2333,Z2333⟩,⟨Z3632,(R (R Z7794 u122 122) u123 123),Z3632,Z3632⟩⟩,⟨⟨Z621,(R Z6158 u122 122),Z621,Z621⟩,⟨(R u96 Z1653 96),(R Z6970 u70 70),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2605 113),Z7418,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3976⟩,⟨⟨Z921,Z6426,Z921,Z921⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7080 u123 123),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2823,Z7551,Z2823,Z2823⟩,Z4869⟩⟩,⟨⟨⟨(R u3 Z148 3),Z5225,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨Z1186,Z6757,Z1186,Z1186⟩,⟨Z2184,Z7226,Z2184,Z2184⟩,⟨Z3412,(R Z7680 u123 123),Z3412,Z3412⟩⟩,⟨⟨Z471,Z5995,Z471,Z471⟩,⟨(R u89 Z1497 89),(R Z6882 u122 122),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2375 112),(R Z7341 u123 123),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3683,(R Z7812 u122 122),Z3683,Z3683⟩⟩,⟨⟨Z664,Z6237,Z664,Z664⟩,⟨Z1756,(R Z7005 u70 70),Z1756,Z1756⟩,⟨Z2667,Z7460,Z2667,Z2667⟩,Z4737⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R Z6481 u122 122),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1943,(R Z7105 u123 123),Z1943,Z1943⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z7576 u123 123),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩,Z4921⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5330,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1221 32),(R Z6791 u123 123),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2233,(R Z7262 u122 122),Z2233,Z2233⟩,⟨Z3460,Z7747,Z3460,Z3460⟩⟩,⟨⟨(R Z507 u73 73),(R Z6049 u70 70),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u32 Z1532 32),(R (R Z6914 u70 70) u122 122),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2434 112),Z7370,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3763,(R Z7831 u122 122),Z3763,Z3763⟩⟩,⟨⟨(R Z719 u70 70),Z6302,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1812,(R (R Z7024 u70 70) u122 122),Z1812,Z1812⟩,⟨(R u113 Z2724 113),(R Z7487 u122 122),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4761⟩,⟨⟨Z1029,Z6578,Z1029,Z1029⟩,⟨Z1996,Z7141,Z1996,Z1996⟩,⟨Z2965,(R Z7610 u123 123),Z2965,Z2965⟩,Z4952⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5473,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1347,Z6824,Z1347,Z1347⟩,⟨(R u112 Z2286 112),(R Z7291 u122 122),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3524,Z7770,Z3524,Z3524⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z6098 u70 70),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u127 (R u96 Z1602 96) 127),(R (R Z6944 u70 70) u123 123),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u113 Z2506 113),Z7388,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3831⟩,⟨⟨Z775,Z6365,Z775,Z775⟩,⟨Z1846,Z7055,Z1846,Z1846⟩,⟨(R Z2782 u126 126),Z7524,(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z4790⟩,⟨⟨Z1082,(R Z6641 u122 122),Z1082,Z1082⟩,⟨(R u48 Z2035 48),(R (R Z7170 u122 122) u123 123),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3182,Z7644,Z3182,Z3182⟩,Z5066⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5162,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R Z6728 u70 70) u122 122),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2153,Z7206,Z2153,Z2153⟩,⟨Z3372,(R Z7664 u122 122),Z3372,Z3372⟩⟩,⟨⟨(R Z347 u67 67),(R Z5953 u70 70),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1446 96),Z6863,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2339,Z7324,Z2339,Z2339⟩,⟨Z3641,Z7798,Z3641,Z3641⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z6182,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6978 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2626 u123 123),Z7427,(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z4056⟩,⟨⟨Z927,(R Z6438 u122 122),Z927,Z927⟩,⟨Z1906,Z7087,Z1906,Z1906⟩,⟨Z2832,(R Z7561 u122 122),Z2832,Z2832⟩,Z4905⟩⟩,⟨⟨⟨Z160,Z5248,Z160,Z160⟩,⟨Z1190,Z6769,Z1190,Z1190⟩,⟨(R Z2188 u122 122),Z7231,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3418,Z7684,Z3418,Z3418⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z6010,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u89 Z1503 89),(R Z6887 u70 70),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2387 112),Z7355,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3710,(R Z7817 u123 123),Z3710,Z3710⟩⟩,⟨⟨(R Z669 u73 73),Z6246,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1761,(R Z7009 u70 70),Z1761,Z1761⟩,⟨Z2676,Z7469,Z2676,Z2676⟩,Z4742⟩,⟨⟨Z989,Z6538,Z989,Z989⟩,⟨Z1958,Z7113,Z1958,Z1958⟩,⟨(R u57 (R u49 Z2901 49) 57),Z7590,(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩,Z4926⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5377,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z6804 u123 123),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2240 u123 123),(R Z7269 u122 122),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3491,(R Z7751 u122 122),Z3491,Z3491⟩⟩,⟨⟨Z512,(R Z6061 u70 70),Z512,Z512⟩,⟨(R u96 Z1547 96),(R Z6922 u70 70),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2460 48),(R Z7374 u122 122),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3799,(R (R Z7840 u122 122) u123 123),Z3799,Z3799⟩⟩,⟨⟨Z739,Z6318,Z739,Z739⟩,⟨(R Z1817 u67 67),(R (R Z7031 u70 70) u122 122),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2734,Z7492,Z2734,Z2734⟩,Z4771⟩,⟨⟨(R Z1037 u88 88),(R Z6594 u123 123),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2015,(R Z7149 u122 122),Z2015,Z2015⟩,⟨Z3078,(R Z7616 u123 123),Z3078,Z3078⟩,Z4992⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5481,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1380,Z6841,Z1380,Z1380⟩,⟨Z2312,Z7300,Z2312,Z2312⟩,⟨Z3540,(R Z7774 u123 123),Z3540,Z3540⟩⟩,⟨⟨Z567,Z6113,Z567,Z567⟩,⟨(R u96 Z1606 96),(R Z6950 u70 70),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2513 113),(R Z7392 u122 122),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3860⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6374,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1853,Z7064,Z1853,Z1853⟩,⟨(R Z2786 u126 126),Z7532,(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z4803⟩,⟨⟨(R Z1091 u81 81),Z6658,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u48 Z2050 48),Z7176,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R u127 (R Z3258 u123 123) 127) u128 128),Z7648,(R (R u127 (R Z3258 u123 123) 127) u128 128),(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,(R Z5071 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5093,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1101,(R Z6705 u122 122),Z1101,Z1101⟩,⟨Z2110,Z7182,Z2110,Z2110⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7653,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u3 Z317 3),Z5560,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u89 Z1400 89),Z6849,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2320,Z7310,Z2320,Z2320⟩,⟨Z3613,(R Z7780 u123 123),Z3613,Z3613⟩⟩,⟨⟨Z605,Z6130,Z605,Z605⟩,⟨(R u32 Z1639 32),(R Z6959 u70 70),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u113 Z2552 113),Z7404,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3873⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6390 u122 122),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1865 u104 104),Z7070,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u63 63),(R Z7543 u122 122),(R (R (R Z2813 u51 51) u53 53) u63 63),(R (R (R Z2813 u51 51) u53 53) u63 63)⟩,Z4817⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5208,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1161,Z6735,Z1161,Z1161⟩,⟨Z2166,Z7217,Z2166,Z2166⟩,⟨Z3380,(R Z7670 u122 122),Z3380,Z3380⟩⟩,⟨⟨Z353,Z5970,Z353,Z353⟩,⟨(R u96 Z1457 96),Z6868,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2344,Z7333,Z2344,Z2344⟩,⟨Z3661,Z7803,Z3661,Z3661⟩⟩,⟨⟨Z648,Z6198,Z648,Z648⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6996 u70 70),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2648,Z7446,Z2648,Z2648⟩,Z4220⟩,⟨⟨(R Z934 u81 81),Z6458,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1922,(R Z7093 u123 123),Z1922,Z1922⟩,⟨Z2843,(R Z7566 u123 123),Z2843,Z2843⟩,Z4911⟩⟩,⟨⟨⟨Z181,Z5269,Z181,Z181⟩,⟨(R Z1197 u88 88),Z6774,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2209,Z7252,Z2209,Z2209⟩,⟨Z3443,Z7734,Z3443,Z3443⟩⟩,⟨⟨Z500,(R Z6030 u70 70),Z500,Z500⟩,⟨(R u89 Z1510 89),(R Z6894 u70 70),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R Z2427 u63 63),(R Z7360 u123 123),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3750,Z7822,Z3750,Z3750⟩⟩,⟨⟨Z680,Z6273,Z680,Z680⟩,⟨(R u3 Z1772 3),(R Z7015 u70 70),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u113 Z2708 113),(R Z7477 u123 123),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4748⟩,⟨⟨Z1014,(R Z6557 u122 122),Z1014,Z1014⟩,⟨(R (R Z1974 u70 70) u104 104),Z7130,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u57 Z2949 57),Z7598,(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4931⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5409,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1330 u25 25),(R Z6815 u122 122),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2273 112),(R Z7276 u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3500,Z7762,Z3500,Z3500⟩⟩,⟨⟨(R u3 Z529 3),(R Z6073 u70 70),(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R Z1570 u126 126),(R Z6927 u70 70),(R Z1570 u126 126),(R Z1570 u126 126)⟩,⟨(R u112 Z2472 112),Z7379,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3817,(R (R Z7846 u122 122) u123 123),Z3817,Z3817⟩⟩,⟨⟨Z765,(R Z6343 u123 123),Z765,Z765⟩,⟨Z1822,Z7038,Z1822,Z1822⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7499 u123 123),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z4777⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z6614,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2021,Z7154,Z2021,Z2021⟩,⟨(R u57 Z3111 57),Z7626,(R u57 Z3111 57),(R u57 Z3111 57)⟩,Z5057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5108,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1117,(R Z6718 u70 70),Z1117,Z1117⟩,⟨(R (R Z2135 u73 73) u121 121),Z7187,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3322,(R Z7657 u122 122),Z3322,Z3322⟩⟩,⟨⟨Z329,Z5568,Z329,Z329⟩,⟨(R u32 Z1419 32),(R Z6854 u123 123),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2329,Z7315,Z2329,Z2329⟩,⟨Z3617,(R Z7789 u123 123),Z3617,Z3617⟩⟩,⟨⟨Z616,Z6146,Z616,Z616⟩,⟨(R u96 Z1646 96),(R Z6967 u70 70),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2574 u122 122),Z7413,(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3877⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6414,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1871,Z7076,Z1871,Z1871⟩,⟨Z2820,Z7548,Z2820,Z2820⟩,Z4860⟩⟩,⟨⟨⟨(R u3 Z113 3),Z5215,(R u3 Z113 3),(R u3 Z113 3)⟩,⟨Z1167,(R Z6746 u123 123),Z1167,Z1167⟩,⟨Z2177,Z7223,Z2177,Z2177⟩,⟨Z3395,(R Z7676 u123 123),Z3395,Z3395⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5990,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1480,(R Z6876 u123 123),Z1480,Z1480⟩,⟨(R u48 Z2360 48),Z7337,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3670,Z7808,Z3670,Z3670⟩⟩,⟨⟨Z658,Z6206,Z658,Z658⟩,⟨Z1750,(R Z7001 u70 70),Z1750,Z1750⟩,⟨Z2661,Z7456,Z2661,Z2661⟩,Z4734⟩,⟨⟨Z967,Z6466,Z967,Z967⟩,⟨Z1931,Z7100,Z1931,Z1931⟩,⟨Z2867,Z7573,Z2867,Z2867⟩,Z4915⟩⟩,⟨⟨⟨Z186,Z5286,Z186,Z186⟩,⟨(R u32 Z1206 32),Z6778,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2226,Z7258,Z2226,Z2226⟩,⟨Z3449,Z7742,Z3449,Z3449⟩⟩,⟨⟨Z504,(R Z6041 u70 70),Z504,Z504⟩,⟨(R u32 Z1520 32),(R Z6901 u70 70),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2431 112),(R Z7367 u122 122),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3758,(R Z7828 u123 123),Z3758,Z3758⟩⟩,⟨⟨Z707,Z6294,Z707,Z707⟩,⟨Z1797,(R (R Z7019 u70 70) u122 122),Z1797,Z1797⟩,⟨(R u113 Z2718 113),(R Z7483 u122 122),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4754⟩,⟨⟨Z1023,Z6569,Z1023,Z1023⟩,⟨Z1990,Z7138,Z1990,Z1990⟩,⟨Z2958,(R Z7603 u123 123),Z2958,Z2958⟩,(R Z4935 u126 126)⟩⟩,⟨⟨⟨Z263,(R Z5429 u126 126),Z263,Z263⟩,⟨(R u89 Z1338 89),Z6820,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2280 112),(R Z7287 u122 122),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3517,(R Z7767 u122 122),Z3517,Z3517⟩⟩,⟨⟨Z548,(R (R Z6089 u70 70) u122 122),Z548,Z548⟩,⟨(R u96 Z1599 96),(R Z6931 u70 70),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2480 112),Z7384,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3826,(R Z7850 u122 122),Z3826,Z3826⟩⟩,⟨⟨Z772,Z6354,Z772,Z772⟩,⟨Z1832,(R Z7050 u122 122),Z1832,Z1832⟩,⟨Z2776,Z7505,Z2776,Z2776⟩,Z4784⟩,⟨⟨Z1070,(R Z6622 u123 123),Z1070,Z1070⟩,⟨(R Z2026 u104 104),(R Z7160 u122 122),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R (R Z3156 u121 121) u126 126),(R Z7631 u122 122),(R (R Z3156 u121 121) u126 126),(R (R Z3156 u121 121) u126 126)⟩,Z5063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5157,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1139,(R Z6724 u70 70),Z1139,Z1139⟩,⟨Z2146,(R Z7200 u123 123),Z2146,Z2146⟩,⟨Z3337,Z7661,Z3337,Z3337⟩⟩,⟨⟨Z336,Z5798,Z336,Z336⟩,⟨(R u96 Z1440 96),(R Z6860 u122 122),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2334,Z7320,Z2334,Z2334⟩,⟨Z3633,(R Z7795 u122 122),Z3633,Z3633⟩⟩,⟨⟨Z622,(R Z6162 u123 123),Z622,Z622⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),(R Z6973 u70 70),(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨(R u113 Z2613 113),(R Z7420 u122 122),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3980⟩,⟨⟨Z922,Z6430,Z922,Z922⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7082,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2829,(R Z7554 u122 122),Z2829,Z2829⟩,Z4877⟩⟩,⟨⟨⟨(R u3 Z150 3),Z5226,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨Z1187,Z6765,Z1187,Z1187⟩,⟨(R Z2185 u122 122),Z7228,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3413,Z7681,Z3413,Z3413⟩⟩,⟨⟨Z472,Z5998,Z472,Z472⟩,⟨(R u89 Z1498 89),(R Z6883 u123 123),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2376 112),Z7342,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3684,(R Z7813 u123 123),Z3684,Z3684⟩⟩,⟨⟨(R Z665 u73 73),Z6238,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1757,(R (R Z7006 u70 70) u122 122),Z1757,Z1757⟩,⟨Z2670,(R Z7465 u122 122),Z2670,Z2670⟩,Z4738⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z6482 u122 122),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1945,Z7108,Z1945,Z1945⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z7577,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩,Z4922⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5332,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u89 Z1281 89),Z6793,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2236 u123 123),(R Z7263 u123 123),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3465,Z7748,Z3465,Z3465⟩⟩,⟨⟨(R Z508 u73 73),(R Z6050 u70 70),(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u32 Z1533 32),(R (R Z6915 u70 70) u123 123),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u127 (R u112 Z2435 112) 127),Z7371,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3764,(R Z7832 u123 123),Z3764,Z3764⟩⟩,⟨⟨Z720,Z6309,Z720,Z720⟩,⟨(R Z1813 u67 67),(R (R Z7025 u70 70) u123 123),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u113 Z2725 113),(R Z7488 u123 123),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4768⟩,⟨⟨Z1030,Z6581,Z1030,Z1030⟩,⟨Z1998,(R Z7142 u122 122),Z1998,Z1998⟩,⟨(R u57 Z3003 57),Z7611,(R u57 Z3003 57),(R u57 Z3003 57)⟩,Z4957⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5474,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1350,(R Z6826 u122 122),Z1350,Z1350⟩,⟨(R u112 Z2287 112),(R Z7292 u123 123),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3525,Z7771,Z3525,Z3525⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z6102,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1603 96),(R Z6946 u70 70),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2507 113),(R Z7389 u122 122),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3854⟩,⟨⟨Z777,Z6366,Z777,Z777⟩,⟨Z1847,Z7056,Z1847,Z1847⟩,⟨Z2783,(R Z7528 u122 122),Z2783,Z2783⟩,Z4791⟩,⟨⟨Z1083,(R Z6646 u123 123),Z1083,Z1083⟩,⟨(R u48 Z2038 48),(R Z7171 u122 122),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3184,Z7645,Z3184,Z3184⟩,Z5067⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5172,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R (R Z1147 u70 70) u88 88),(R (R Z6729 u70 70) u123 123),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2156,Z7208,Z2156,Z2156⟩,⟨Z3373,(R Z7665 u123 123),Z3373,Z3373⟩⟩,⟨⟨(R Z348 u67 67),(R Z5954 u70 70),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1450 96),Z6864,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2340,Z7325,Z2340,Z2340⟩,⟨Z3644,Z7799,Z3644,Z3644⟩⟩,⟨⟨(R Z642 u5 5),Z6185,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6979 u70 70) u122 122),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2628,Z7429,Z2628,Z2628⟩,Z4124⟩,⟨⟨(R Z930 u81 81),(R Z6442 u123 123),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1912,Z7088,Z1912,Z1912⟩,⟨(R u127 Z2833 127),(R Z7562 u123 123),(R u127 Z2833 127),(R u127 Z2833 127)⟩,Z4906⟩⟩,⟨⟨⟨Z161,Z5249,Z161,Z161⟩,⟨Z1191,Z6770,Z1191,Z1191⟩,⟨Z2189,(R Z7235 u122 122),Z2189,Z2189⟩,⟨Z3420,(R (R Z7685 u122 122) u123 123),Z3420,Z3420⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z6014,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u89 Z1504 89),(R Z6888 u70 70),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2389 112),Z7356,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3712,Z7818,Z3712,Z3712⟩⟩,⟨⟨(R Z670 u73 73),Z6253,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1762,(R Z7010 u70 70),Z1762,Z1762⟩,⟨Z2677,Z7470,Z2677,Z2677⟩,Z4743⟩,⟨⟨Z992,Z6541,Z992,Z992⟩,⟨Z1967,Z7114,Z1967,Z1967⟩,⟨(R u57 (R u49 Z2904 49) 57),Z7592,(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩,Z4927⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5378,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6806,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2241 u123 123),Z7272,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3493,(R Z7752 u123 123),Z3493,Z3493⟩⟩,⟨⟨(R u3 Z517 3),(R Z6062 u70 70),(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u96 Z1548 96),(R Z6923 u70 70),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2464 48),(R Z7375 u123 123),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3810,(R Z7841 u122 122),Z3810,Z3810⟩⟩,⟨⟨Z745,Z6322,Z745,Z745⟩,⟨Z1818,(R (R Z7032 u70 70) u123 123),Z1818,Z1818⟩,⟨Z2749,Z7493,Z2749,Z2749⟩,Z4773⟩,⟨⟨(R Z1040 u88 88),Z6598,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2016,(R Z7150 u123 123),Z2016,Z2016⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z7620 u122 122),(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,Z4993⟩⟩,⟨⟨⟨(R u3 Z306 3),Z5490,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨(R u89 Z1388 89),Z6843,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2313,Z7302,Z2313,Z2313⟩,⟨Z3566,Z7776,Z3566,Z3566⟩⟩,⟨⟨Z579,Z6114,Z579,Z579⟩,⟨(R u127 (R u96 Z1607 96) 127),(R Z6952 u70 70),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u113 Z2516 113),(R Z7393 u123 123),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3861⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6378,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1854,(R Z7065 u122 122),Z1854,Z1854⟩,⟨Z2787,Z7534,Z2787,Z2787⟩,Z4804⟩,⟨⟨(R Z1093 u81 81),(R Z6677 u122 122),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z2083,Z7178,Z2083,Z2083⟩,⟨(R (R u127 (R Z3259 u123 123) 127) u128 128),(R Z7649 u122 122),(R (R u127 (R Z3259 u123 123) 127) u128 128),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,Z5078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z5095,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1102,(R Z6710 u123 123),Z1102,Z1102⟩,⟨(R Z2130 u121 121),Z7184,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7654,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u3 Z318 3),Z5561,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨Z1403,Z6851,Z1403,Z1403⟩,⟨Z2326,Z7312,Z2326,Z2326⟩,⟨Z3614,(R Z7784 u122 122),Z3614,Z3614⟩⟩,⟨⟨Z606,Z6134,Z606,Z606⟩,⟨(R u32 Z1642 32),(R Z6961 u70 70),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2554 113),(R Z7408 u122 122),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3874⟩,⟨⟨Z883,(R Z6394 u123 123),Z883,Z883⟩,⟨(R Z1866 u104 104),Z7072,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2817,(R Z7544 u123 123),Z2817,Z2817⟩,Z4818⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5212,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1163,Z6739,Z1163,Z1163⟩,⟨Z2167,Z7218,Z2167,Z2167⟩,⟨Z3392,(R Z7671 u123 123),Z3392,Z3392⟩⟩,⟨⟨Z354,Z5974,Z354,Z354⟩,⟨(R u96 Z1458 96),(R Z6871 u122 122),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2345,Z7334,Z2345,Z2345⟩,⟨Z3663,Z7804,Z3663,Z3663⟩⟩,⟨⟨Z652,Z6201,Z652,Z652⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6998 u70 70) u122 122),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7450 u122 122),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z4228⟩,⟨⟨Z936,Z6461,Z936,Z936⟩,⟨Z1923,Z7094,Z1923,Z1923⟩,⟨Z2844,Z7568,Z2844,Z2844⟩,Z4912⟩⟩,⟨⟨⟨Z182,Z5274,Z182,Z182⟩,⟨(R Z1198 u88 88),Z6775,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2217,(R Z7254 u122 122),Z2217,Z2217⟩,⟨Z3445,(R Z7738 u122 122),Z3445,Z3445⟩⟩,⟨⟨Z501,(R Z6034 u70 70),Z501,Z501⟩,⟨(R u89 Z1511 89),(R Z6896 u70 70),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2428 112),Z7361,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3755,(R Z7824 u122 122),Z3755,Z3755⟩⟩,⟨⟨Z694,Z6278,Z694,Z694⟩,⟨(R u3 Z1774 3),(R Z7016 u70 70),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u113 Z2712 113),(R Z7480 u122 122),(R u113 Z2712 113),(R u113 Z2712 113)⟩,(R Z4749 u126 126)⟩,⟨⟨Z1017,(R Z6558 u122 122),Z1017,Z1017⟩,⟨(R (R Z1976 u70 70) u104 104),Z7131,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u57 Z2952 57),Z7600,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4932⟩⟩,⟨⟨⟨(R Z244 u70 70),Z5422,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1333,(R Z6816 u123 123),Z1333,Z1333⟩,⟨(R u112 Z2274 112),(R Z7280 u122 122),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3501,(R Z7763 u122 122),Z3501,Z3501⟩⟩,⟨⟨(R u3 Z530 3),(R Z6074 u70 70),(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u32 Z1573 32),(R Z6928 u70 70),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2473 112),(R Z7380 u122 122),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3820,(R Z7847 u122 122),Z3820,Z3820⟩⟩,⟨⟨Z767,Z6346,Z767,Z767⟩,⟨Z1827,Z7040,Z1827,Z1827⟩,⟨Z2764,Z7500,Z2764,Z2764⟩,Z4778⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z6615,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2022,(R Z7155 u122 122),Z2022,Z2022⟩,⟨(R u57 Z3112 57),(R Z7627 u122 122),(R u57 Z3112 57),(R u57 Z3112 57)⟩,Z5058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5128,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1126,(R Z6719 u70 70),Z1126,Z1126⟩,⟨Z2136,Z7193,Z2136,Z2136⟩,⟨Z3328,(R Z7658 u123 123),Z3328,Z3328⟩⟩,⟨⟨Z330,Z5569,Z330,Z330⟩,⟨(R u32 Z1424 32),Z6855,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2331,(R Z7317 u122 122),Z2331,Z2331⟩,⟨Z3618,(R Z7791 u122 122),Z3618,Z3618⟩⟩,⟨⟨Z617,Z6150,Z617,Z617⟩,⟨(R u96 Z1648 96),(R (R Z6968 u70 70) u122 122),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2602 113),Z7414,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3878⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6418,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1873,Z7078,Z1873,Z1873⟩,⟨(R u127 Z2821 127),(R Z7549 u122 122),(R u127 Z2821 127),(R u127 Z2821 127)⟩,Z4865⟩⟩,⟨⟨⟨Z141,Z5216,Z141,Z141⟩,⟨Z1173,Z6751,Z1173,Z1173⟩,⟨Z2180,(R Z7224 u122 122),Z2180,Z2180⟩,⟨Z3397,Z7678,Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),Z5993,(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨Z1486,(R Z6879 u123 123),Z1486,Z1486⟩,⟨(R u48 Z2361 48),Z7338,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3675,(R Z7809 u122 122),Z3675,Z3675⟩⟩,⟨⟨Z659,Z6218,Z659,Z659⟩,⟨Z1752,(R Z7002 u70 70),Z1752,Z1752⟩,⟨Z2664,(R Z7458 u122 122),Z2664,Z2664⟩,Z4735⟩,⟨⟨Z971,Z6473,Z971,Z971⟩,⟨Z1934,Z7102,Z1934,Z1934⟩,⟨(R (R Z2887 u104 104) u128 128),Z7574,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩,Z4918⟩⟩,⟨⟨⟨Z187,Z5287,Z187,Z187⟩,⟨(R u32 Z1209 32),Z6784,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2228,Z7260,Z2228,Z2228⟩,⟨Z3451,Z7744,Z3451,Z3451⟩⟩,⟨⟨Z505,(R Z6042 u70 70),Z505,Z505⟩,⟨(R u32 Z1522 32),(R Z6909 u70 70),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2432 112),(R Z7368 u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3759,Z7829,Z3759,Z3759⟩⟩,⟨⟨Z716,Z6298,Z716,Z716⟩,⟨Z1799,(R (R Z7020 u70 70) u123 123),Z1799,Z1799⟩,⟨(R u113 Z2719 113),(R Z7484 u123 123),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4758⟩,⟨⟨Z1024,Z6570,Z1024,Z1024⟩,⟨Z1993,Z7139,Z1993,Z1993⟩,⟨Z2959,Z7606,Z2959,Z2959⟩,Z4940⟩⟩,⟨⟨⟨Z267,Z5455,Z267,Z267⟩,⟨(R u89 Z1339 89),Z6822,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u112 Z2281 112),(R Z7288 u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3519,(R Z7768 u123 123),Z3519,Z3519⟩⟩,⟨⟨Z557,(R (R Z6090 u70 70) u122 122),Z557,Z557⟩,⟨(R u96 Z1600 96),(R Z6939 u70 70),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2483 112),(R Z7385 u122 122),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3829,(R Z7851 u123 123),Z3829,Z3829⟩⟩,⟨⟨Z773,Z6361,Z773,Z773⟩,⟨Z1834,Z7053,Z1834,Z1834⟩,⟨Z2779,(R Z7509 u122 122),Z2779,Z2779⟩,Z4785⟩,⟨⟨Z1072,Z6626,Z1072,Z1072⟩,⟨(R Z2027 u104 104),(R Z7164 u122 122),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3163,(R Z7632 u123 123),Z3163,Z3163⟩,Z5064⟩⟩⟩,⟨⟨⟨⟨(R Z87 u70 70),Z5158,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z6726 u70 70),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2150,Z7202,Z2150,Z2150⟩,⟨Z3339,Z7662,Z3339,Z3339⟩⟩,⟨⟨Z342,(R Z5800 u126 126),Z342,Z342⟩,⟨(R u96 Z1444 96),(R Z6861 u123 123),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2335,Z7322,Z2335,Z2335⟩,⟨Z3635,(R Z7796 u123 123),Z3635,Z3635⟩⟩,⟨⟨Z628,Z6166,Z628,Z628⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6975 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2614 113),(R Z7421 u123 123),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3984⟩,⟨⟨Z923,Z6434,Z923,Z923⟩,⟨Z1899,Z7083,Z1899,Z1899⟩,⟨(R u127 Z2830 127),(R Z7558 u122 122),(R u127 Z2830 127),(R u127 Z2830 127)⟩,Z4878⟩⟩,⟨⟨⟨(R u3 Z151 3),Z5228,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨Z1188,Z6766,Z1188,Z1188⟩,⟨(R Z2186 u122 122),Z7229,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3415,(R Z7682 u122 122),Z3415,Z3415⟩⟩,⟨⟨Z475,Z6002,Z475,Z475⟩,⟨(R u89 Z1499 89),(R Z6885 u70 70),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2378 112),Z7353,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3697,(R (R Z7815 u122 122) u123 123),Z3697,Z3697⟩⟩,⟨⟨(R Z666 u73 73),Z6242,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1759,(R (R Z7007 u70 70) u123 123),Z1759,Z1759⟩,⟨Z2673,(R Z7466 u123 123),Z2673,Z2673⟩,Z4740⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z6486 u123 123),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1955,Z7109,Z1955,Z1955⟩,⟨(R u57 (R u49 Z2895 49) 57),Z7588,(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩,Z4923⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z5338 u126 126),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6798,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R Z2238 u123 123),Z7265,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3488,Z7749,Z3488,Z3488⟩⟩,⟨⟨(R Z509 u73 73),(R Z6053 u70 70),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u32 Z1535 32),(R Z6918 u70 70),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2436 112),Z7372,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3794,(R Z7834 u122 122),Z3794,Z3794⟩⟩,⟨⟨(R Z721 u70 70),Z6314,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R Z1814 u67 67),(R (R Z7028 u70 70) u122 122),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u113 Z2726 113),Z7489,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4769⟩,⟨⟨Z1031,Z6586,Z1031,Z1031⟩,⟨Z2002,(R Z7143 u123 123),Z2002,Z2002⟩,⟨(R (R Z3024 u51 51) u63 63),Z7614,(R (R Z3024 u51 51) u63 63),(R (R Z3024 u51 51) u63 63)⟩,Z4969⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5477,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1359 u122 122),(R Z6827 u123 123),(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2295,Z7295,Z2295,Z2295⟩,⟨Z3531,Z7772,Z3531,Z3531⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z6106,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1604 96),(R Z6947 u70 70),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2509 113),(R Z7390 u123 123),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3857⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6370,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1848,Z7059,Z1848,Z1848⟩,⟨(R Z2784 u126 126),(R Z7529 u123 123),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z4794⟩,⟨⟨(R Z1089 u81 81),Z6650,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u48 Z2039 48),(R Z7172 u123 123),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u127 Z3251 127),Z7646,(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z5069⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5198,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1148,(R Z6730 u70 70),Z1148,Z1148⟩,⟨Z2159,Z7209,Z2159,Z2159⟩,⟨Z3375,Z7667,Z3375,Z3375⟩⟩,⟨⟨(R Z349 u67 67),(R Z5955 u70 70),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1451 96),Z6865,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2341,(R Z7329 u122 122),Z2341,Z2341⟩,⟨Z3654,(R Z7800 u122 122),Z3654,Z3654⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z6186,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1712,(R (R Z6980 u70 70) u123 123),Z1712,Z1712⟩,⟨Z2645,(R Z7431 u122 122),Z2645,Z2645⟩,Z4164⟩,⟨⟨(R Z931 u81 81),Z6446,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1918,Z7090,Z1918,Z1918⟩,⟨Z2836,Z7563,Z2836,Z2836⟩,Z4907⟩⟩,⟨⟨⟨Z178,Z5258,Z178,Z178⟩,⟨Z1193,Z6771,Z1193,Z1193⟩,⟨Z2203,(R Z7236 u123 123),Z2203,Z2203⟩,⟨Z3424,(R Z7686 u122 122),Z3424,Z3424⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z6018 u122 122),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u89 Z1505 89),(R Z6889 u70 70),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2403 48),Z7357,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3715,Z7819,Z3715,Z3715⟩⟩,⟨⟨Z671,Z6258,Z671,Z671⟩,⟨Z1763,(R Z7012 u70 70),Z1763,Z1763⟩,⟨Z2678,(R Z7471 u122 122),Z2678,Z2678⟩,Z4744⟩,⟨⟨Z993,Z6542,Z993,Z993⟩,⟨(R Z1971 u104 104),(R Z7115 u122 122),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 (R u49 Z2907 49) 57),(R Z7594 u122 122),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩,Z4928⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5379,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,Z6808,Z1307,Z1307⟩,⟨(R u48 Z2253 48),Z7273,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3495,Z7753,Z3495,Z3495⟩⟩,⟨⟨Z518,(R Z6065 u70 70),Z518,Z518⟩,⟨(R u96 Z1556 96),(R Z6924 u70 70),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2467 48),Z7376,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3811,(R Z7842 u123 123),Z3811,Z3811⟩⟩,⟨⟨Z747,Z6329,Z747,Z747⟩,⟨Z1819,(R (R (R Z7034 u70 70) u122 122) u123 123),Z1819,Z1819⟩,⟨Z2754,Z7494,Z2754,Z2754⟩,Z4774⟩,⟨⟨(R Z1041 u88 88),Z6601,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2017,Z7151,Z2017,Z2017⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z7621 u123 123),(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,Z5015⟩⟩,⟨⟨⟨Z308,Z5543,Z308,Z308⟩,⟨(R u89 Z1389 89),(R Z6845 u122 122),(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2315,(R Z7304 u122 122),Z2315,Z2315⟩,⟨Z3589,Z7777,Z3589,Z3589⟩⟩,⟨⟨Z590,Z6118,Z590,Z590⟩,⟨(R u127 (R u96 Z1608 96) 127),(R (R Z6956 u70 70) u122 122),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R Z7395 u122 122) u123 123),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3863⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6381,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1858,(R Z7066 u123 123),Z1858,Z1858⟩,⟨Z2797,Z7535,Z2797,Z2797⟩,Z4805⟩,⟨⟨(R Z1094 u81 81),Z6685,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z2084,Z7179,Z2084,Z2084⟩,⟨(R (R u127 (R Z3260 u123 123) 127) u128 128),(R Z7650 u123 123),(R (R u127 (R Z3260 u123 123) 127) u128 128),(R (R u127 (R Z3260 u123 123) 127) u128 128)⟩,Z5085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z5106,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨Z1105,(R Z6715 u70 70),Z1105,Z1105⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z7185 u122 122),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7655,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z320,Z5563,Z320,Z320⟩,⟨(R Z1411 u123 123),Z6852,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2327,Z7313,Z2327,Z2327⟩,⟨Z3615,(R Z7785 u123 123),Z3615,Z3615⟩⟩,⟨⟨Z612,Z6138,Z612,Z612⟩,⟨(R u96 Z1643 96),(R Z6964 u70 70),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2555 113),(R Z7409 u123 123),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3875⟩,⟨⟨Z894,Z6402,Z894,Z894⟩,⟨(R Z1869 u104 104),Z7073,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u127 Z2818 127),Z7545,(R u127 Z2818 127),(R u127 Z2818 127)⟩,Z4821⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z5213,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1164,Z6741,Z1164,Z1164⟩,⟨Z2169,Z7220,Z2169,Z2169⟩,⟨Z3393,Z7673,Z3393,Z3393⟩⟩,⟨⟨Z378,Z5978,Z378,Z378⟩,⟨Z1466,(R Z6872 u123 123),Z1466,Z1466⟩,⟨(R u48 Z2351 48),Z7335,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3665,(R Z7805 u122 122),Z3665,Z3665⟩⟩,⟨⟨Z653,Z6202,Z653,Z653⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6999 u70 70) u123 123),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7451 u123 123),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z4652⟩,⟨⟨(R u3 Z942 3),Z6462,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1924,Z7097,Z1924,Z1924⟩,⟨Z2865,Z7569,Z2865,Z2865⟩,Z4913⟩⟩,⟨⟨⟨Z184,Z5277,Z184,Z184⟩,⟨(R Z1199 u88 88),(R Z6776 u122 122),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2219,(R Z7255 u123 123),Z2219,Z2219⟩,⟨Z3446,(R Z7739 u123 123),Z3446,Z3446⟩⟩,⟨⟨Z502,(R Z6037 u70 70),Z502,Z502⟩,⟨Z1512,(R (R Z6898 u70 70) u122 122),Z1512,Z1512⟩,⟨(R u112 Z2429 112),Z7362,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3756,(R Z7825 u123 123),Z3756,Z3756⟩⟩,⟨⟨Z703,(R Z6282 u122 122),Z703,Z703⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7017 u70 70),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2713 113),(R Z7481 u123 123),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4751⟩,⟨⟨Z1018,(R Z6562 u123 123),Z1018,Z1018⟩,⟨Z1977,Z7133,Z1977,Z1977⟩,⟨(R u57 Z2953 57),Z7601,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4933⟩⟩,⟨⟨⟨Z261,Z5424,Z261,Z261⟩,⟨(R u89 Z1335 89),Z6817,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2275 112),(R Z7284 u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3505,(R Z7764 u123 123),Z3505,Z3505⟩⟩,⟨⟨(R Z535 u9 9),(R Z6078 u70 70),(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u32 Z1574 32),(R (R Z6929 u70 70) u122 122),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2476 112),(R Z7381 u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3821,(R Z7848 u123 123),Z3821,Z3821⟩⟩,⟨⟨Z768,Z6349,Z768,Z768⟩,⟨Z1828,Z7044,Z1828,Z1828⟩,⟨Z2770,Z7502,Z2770,Z2770⟩,Z4779⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z6617 u122 122),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z2024 u104 104),(R Z7156 u123 123),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3115,(R Z7628 u123 123),Z3115,Z3115⟩,Z5059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5148,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1128,(R Z6722 u70 70),Z1128,Z1128⟩,⟨Z2144,Z7196,Z2144,Z2144⟩,⟨Z3333,Z7659,Z3333,Z3333⟩⟩,⟨⟨Z334,Z5610,Z334,Z334⟩,⟨(R u32 Z1426 32),Z6856,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2332,(R Z7318 u123 123),Z2332,Z2332⟩,⟨Z3619,(R Z7792 u123 123),Z3619,Z3619⟩⟩,⟨⟨Z618,Z6154,Z618,Z618⟩,⟨(R u96 Z1650 96),(R (R Z6969 u70 70) u123 123),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2604 113),Z7416,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3881⟩,⟨⟨Z920,Z6422,Z920,Z920⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7079 u122 122),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u127 Z2822 127),(R Z7550 u123 123),(R u127 Z2822 127),(R u127 Z2822 127)⟩,Z4868⟩⟩,⟨⟨⟨(R u3 Z146 3),Z5217,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1185,Z6755,Z1185,Z1185⟩,⟨(R Z2183 u122 122),(R Z7225 u123 123),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3399,(R Z7679 u122 122),Z3399,Z3399⟩⟩,⟨⟨Z459,Z5994,Z459,Z459⟩,⟨(R Z1489 u25 25),(R (R Z6881 u122 122) u123 123),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2364 48),(R Z7340 u122 122),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3680,(R Z7810 u123 123),Z3680,Z3680⟩⟩,⟨⟨Z660,(R Z6221 u122 122),Z660,Z660⟩,⟨Z1755,(R Z7004 u70 70),Z1755,Z1755⟩,⟨Z2666,(R Z7459 u123 123),Z2666,Z2666⟩,Z4736⟩,⟨⟨Z980,Z6478,Z980,Z980⟩,⟨Z1942,(R Z7104 u122 122),Z1942,Z1942⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z7575 u122 122),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,(R Z4919 u126 126)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5318,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1210 32),(R Z6790 u122 122),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2230,Z7261,Z2230,Z2230⟩,⟨Z3456,(R Z7745 u122 122),Z3456,Z3456⟩⟩,⟨⟨(R Z506 u73 73),(R Z6046 u70 70),(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u32 Z1523 32),(R Z6910 u70 70),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u127 (R u112 Z2433 112) 127),Z7369,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3761,(R (R Z7830 u122 122) u123 123),Z3761,Z3761⟩⟩,⟨⟨(R Z718 u70 70),Z6301,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1808,(R Z7021 u70 70),Z1808,Z1808⟩,⟨(R u113 Z2720 113),(R (R Z7486 u122 122) u123 123),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4760⟩,⟨⟨Z1025,Z6574,Z1025,Z1025⟩,⟨Z1994,Z7140,Z1994,Z1994⟩,⟨Z2962,(R Z7609 u122 122),Z2962,Z2962⟩,Z4942⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5464,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u89 Z1341 89),Z6823,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u112 Z2285 112),(R (R Z7290 u122 122) u123 123),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3521,Z7769,Z3521,Z3521⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z6094 u70 70) u123 123),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1601 96),(R (R Z6943 u70 70) u122 122),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R u112 (R Z2487 u104 104) 112) u128 128),(R Z7386 u123 123),(R (R u112 (R Z2487 u104 104) 112) u128 128),(R (R u112 (R Z2487 u104 104) 112) u128 128)⟩,⟨Z3830,(R (R Z7852 u122 122) u123 123),Z3830,Z3830⟩⟩,⟨⟨Z774,Z6362,Z774,Z774⟩,⟨Z1843,Z7054,Z1843,Z1843⟩,⟨(R Z2781 u126 126),(R Z7510 u123 123),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z4789⟩,⟨⟨Z1076,Z6634,Z1076,Z1076⟩,⟨(R Z2028 u104 104),(R Z7167 u122 122),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3181,Z7643,Z3181,Z3181⟩,Z5065⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5161,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z6727 u70 70),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2151,Z7205,Z2151,Z2151⟩,⟨Z3340,Z7663,Z3340,Z3340⟩⟩,⟨⟨Z346,Z5907,Z346,Z346⟩,⟨(R u96 Z1445 96),Z6862,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2338,Z7323,Z2338,Z2338⟩,⟨Z3639,Z7797,Z3639,Z3639⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z6177,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6976 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2617 113),Z7425,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4052⟩,⟨⟨Z926,(R Z6437 u122 122),Z926,Z926⟩,⟨Z1901,Z7086,Z1901,Z1901⟩,⟨(R u127 Z2831 127),(R Z7559 u123 123),(R u127 Z2831 127),(R u127 Z2831 127)⟩,Z4904⟩⟩,⟨⟨⟨Z158,Z5230,Z158,Z158⟩,⟨Z1189,Z6767,Z1189,Z1189⟩,⟨(R Z2187 u122 122),Z7230,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3417,(R Z7683 u123 123),Z3417,Z3417⟩⟩,⟨⟨Z478,Z6006,Z478,Z478⟩,⟨Z1500,(R Z6886 u70 70),Z1500,Z1500⟩,⟨(R u112 Z2385 112),Z7354,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3708,(R Z7816 u122 122),Z3708,Z3708⟩⟩,⟨⟨(R Z667 u73 73),Z6245,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1760,(R Z7008 u70 70),Z1760,Z1760⟩,⟨Z2675,Z7468,Z2675,Z2675⟩,Z4741⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z6534,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1956,Z7111,Z1956,Z1956⟩,⟨(R u57 (R u49 Z2898 49) 57),Z7589,(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩,Z4924⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5374,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z6803 u122 122),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2239 u123 123),Z7268,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3489,Z7750,Z3489,Z3489⟩⟩,⟨⟨(R Z510 u73 73),(R Z6054 u70 70),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u96 Z1546 96),(R Z6920 u70 70),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u127 (R u112 Z2437 112) 127),Z7373,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3795,Z7836,Z3795,Z3795⟩⟩,⟨⟨(R Z723 u70 70),Z6317,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R Z1815 u67 67),(R (R Z7029 u70 70) u123 123),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2731,Z7491,Z2731,Z2731⟩,Z4770⟩,⟨⟨(R Z1036 u88 88),(R Z6590 u122 122),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2014,Z7144,Z2014,Z2014⟩,⟨Z3054,(R Z7615 u122 122),Z3054,Z3054⟩,Z4971⟩⟩,⟨⟨⟨Z300,(R Z5479 u126 126),Z300,Z300⟩,⟨Z1360,Z6839,Z1360,Z1360⟩,⟨Z2308,Z7297,Z2308,Z2308⟩,⟨Z3536,(R Z7773 u122 122),Z3536,Z3536⟩⟩,⟨⟨Z565,Z6110,Z565,Z565⟩,⟨(R u127 (R u96 Z1605 96) 127),(R Z6949 u70 70),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u113 Z2511 113),Z7391,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3859⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6373,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1852,Z7061,Z1852,Z1852⟩,⟨(R Z2785 u126 126),Z7531,(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z4799⟩,⟨⟨(R Z1090 u81 81),Z6657,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u48 Z2048 48),Z7175,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u127 Z3252 127),Z7647,(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z5070⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5200,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1159,Z6732,Z1159,Z1159⟩,⟨Z2162,(R Z7212 u122 122),Z2162,Z2162⟩,⟨Z3376,Z7668,Z3376,Z3376⟩⟩,⟨⟨(R Z351 u67 67),Z5958,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1452 96),(R Z6866 u122 122),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2342,(R Z7330 u123 123),Z2342,Z2342⟩,⟨Z3658,(R Z7801 u123 123),Z3658,Z3658⟩⟩,⟨⟨Z646,Z6193,Z646,Z646⟩,⟨Z1723,(R Z6981 u70 70),Z1723,Z1723⟩,⟨Z2646,(R Z7432 u123 123),Z2646,Z2646⟩,Z4196⟩,⟨⟨(R Z932 u81 81),Z6453,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1919,Z7091,Z1919,Z1919⟩,⟨Z2840,(R (R Z7564 u122 122) u123 123),Z2840,Z2840⟩,Z4908⟩⟩,⟨⟨⟨Z179,Z5259,Z179,Z179⟩,⟨(R Z1195 u88 88),Z6772,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2204,Z7248,Z2204,Z2204⟩,⟨Z3434,(R Z7687 u123 123),Z3434,Z3434⟩⟩,⟨⟨Z497,(R Z6022 u123 123),Z497,Z497⟩,⟨Z1507,(R Z6891 u70 70),Z1507,Z1507⟩,⟨(R u48 Z2405 48),Z7358,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3733,(R Z7820 u122 122),Z3733,Z3733⟩⟩,⟨⟨Z676,Z6261,Z676,Z676⟩,⟨Z1765,(R (R Z7013 u70 70) u122 122),Z1765,Z1765⟩,⟨Z2679,(R Z7472 u123 123),Z2679,Z2679⟩,Z4745⟩,⟨⟨Z999,Z6546,Z999,Z999⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z7116 u123 123),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z7595 u123 123),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩,Z4929⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5380 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1325,Z6810,Z1325,Z1325⟩,⟨(R u48 Z2261 48),Z7274,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3496,(R Z7756 u122 122),Z3496,Z3496⟩⟩,⟨⟨Z519,(R Z6066 u70 70),Z519,Z519⟩,⟨(R u96 Z1557 96),(R Z6925 u70 70),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2469 48),Z7377,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3813,(R Z7843 u122 122),Z3813,Z3813⟩⟩,⟨⟨Z749,(R Z6338 u122 122),Z749,Z749⟩,⟨Z1820,(R (R Z7035 u70 70) u122 122),Z1820,Z1820⟩,⟨(R (R Z2756 u50 50) u53 53),Z7496,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z4775⟩,⟨⟨Z1042,Z6602,Z1042,Z1042⟩,⟨Z2018,Z7152,Z2018,Z2018⟩,⟨(R (R Z3103 u123 123) u128 128),(R Z7624 u122 122),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩,Z5024⟩⟩,⟨⟨⟨Z309,Z5548,Z309,Z309⟩,⟨(R u89 Z1397 89),(R Z6846 u123 123),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2316,(R Z7305 u123 123),Z2316,Z2316⟩,⟨Z3594,Z7778,Z3594,Z3594⟩⟩,⟨⟨Z593,Z6121,Z593,Z593⟩,⟨(R u32 Z1634 32),(R (R Z6957 u70 70) u123 123),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u113 Z2549 113),(R Z7396 u122 122),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3866⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6386,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1859,Z7067,Z1859,Z1859⟩,⟨(R (R (R Z2808 u51 51) u53 53) u63 63),(R Z7536 u122 122),(R (R (R Z2808 u51 51) u53 53) u63 63),(R (R (R Z2808 u51 51) u53 53) u63 63)⟩,Z4806⟩,⟨⟨Z1095,(R Z6694 u123 123),Z1095,Z1095⟩,⟨(R u57 Z2089 57),Z7180,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u127 Z3261 127) u128 128),Z7651,(R (R u127 Z3261 127) u128 128),(R (R u127 Z3261 127) u128 128)⟩,Z5088⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27116 ok27116)
