import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s24983 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 7527109338470707314718) (lf 1204357) (lf 1204357)) (node (lf 11879686313) (lf 137449758998536) (lf 11879686313) (lf 11879686313)) (node (lf 12617996333166656897094) (lf 111060607123476) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 1144052860663513306)) (node (node (lf 936845490254913676) (lf 9298113870836938735660) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 3825541145) (lf 1157540563290570778) (lf 3825541145) (lf 3825541145)) (node (lf 8389369947) (lf 137452242026566) (lf 8389369947) (lf 8389369947)) (lf 3424553)) (node (node (lf 50031738740763) (lf 9372080996614564446262) (lf 50031738740763) (lf 50031738740763)) (node (lf 516153) (lf 1098987171535028294) (lf 516153) (lf 516153)) (lf 66528037642281) (lf 1144027568137027662)) (node (node (lf 29689901285415) (lf 9371909873022863589454) (lf 29689901285415) (lf 29689901285415)) (node (lf 61028197556239) (lf 1125997771565187080) (lf 61028197556239) (lf 61028197556239)) (lf 68727597867061) (lf 7526983236581629083676))) (node (node (node (lf 4899086345) (lf 8043735266125826129950) (lf 4899086345) (lf 4899086345)) (node (lf 1089973376620331187) (lf 747686058359308302) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 5973401625) (lf 97866870046746) (lf 5973401625) (lf 5973401625)) (lf 1153060609204125884)) (node (node (lf 28589181566997) (lf 7896134300734210031662) (lf 28589181566997) (lf 28589181566997)) (node (lf 67623924949019) (lf 1157522971909570598) (lf 67623924949019) (lf 67623924949019)) (node (lf 8523604059) (lf 9076843030437243453514) (lf 8523604059) (lf 8523604059)) (lf 3457353)) (node (node (lf 85837127663781805736230924) (lf 9371909862027747311674) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1450145) (lf 1157562557281550418) (lf 1450145) (lf 1450145)) (lf 1117020815994978472) (lf 7379454313390888255504)) (node (node (lf 128104447402149) (lf 9372081013107238862932) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781587041621250719886) (lf 97865930522636) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 9298276040563618513108) (lf 6715425576528734748700))) (node (node (node (lf 112711552868493) (lf 9371783751342576058408) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322573477) (lf 1157560353694859278) (lf 134702322573477) (lf 134702322573477)) (node (lf 51133398278219) (lf 111061680865316) (lf 51133398278219) (lf 51133398278219)) (lf 2105473)) (node (node (lf 117110136283269) (lf 7822338320538517733428) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094074909) (lf 1157560355305472038) (lf 4094074909) (lf 4094074909)) (lf 17114587295) (lf 3539313)) (node (node (lf 122606218076303) (lf 9150512912042392404040) (lf 122606218076303) (lf 122606218076303)) (node (lf 57729259986953) (lf 666610811518697480) (lf 57729259986953) (lf 57729259986953)) (lf 61580100878382) (lf 9298275985030361579536)) (node (node (lf 11879686309) (lf 9298276037806919712880) (lf 11879686309) (lf 11879686309)) (node (lf 16174948553) (lf 7453223274187839537166) (lf 16174948553) (lf 16174948553)) (lf 140204444672183) (lf 9297996768450533867548))) (node (node (node (lf 113811198828687) (lf 9150566937645734903848) (lf 113811198828687) (lf 113811198828687)) (node (lf 11437260579666835947558) (lf 1157540562887917588) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 138003676356819) (lf 9002920926362240368678) (lf 138003676356819) (lf 138003676356819)) (lf 3457297)) (node (node (lf 14429905055) (lf 9372080995515052818484) (lf 14429905055) (lf 14429905055)) (node (lf 4228309039) (lf 17248632906) (lf 4228309039) (lf 4228309039)) (lf 1777873) (lf 3408255)) (node (node (lf 99517413531813) (lf 9371900864724097204300) (lf 99517413531813) (lf 99517413531813)) (node (lf 113263389532354) (lf 1071946878649925640) (lf 113263389532354) (lf 113263389532354)) (lf 1153054011731607728) (lf 8043618169236979400728)) (node (node (lf 11745419407) (lf 88521021014024) (lf 11745419407) (lf 11745419407)) (node (lf 64327672045651) (lf 127552879132686) (lf 64327672045651) (lf 64327672045651)) (lf 113643749955257345633878072) (lf 9372026939125384740892)))) (node (node (node (node (lf 10000375941) (lf 8043618172535514284062) (lf 10000375941) (lf 10000375941)) (node (lf 16174686377) (lf 747686058225090572) (lf 16174686377) (lf 16174686377)) (node (lf 14564384967) (lf 134150351650836) (lf 14564384967) (lf 14564384967)) (lf 1144052310303523002)) (node (node (lf 14161191059) (lf 9372026947921477763116) (lf 14161191059) (lf 14161191059)) (node (lf 12416639145) (lf 1157560354500165658) (lf 12416639145) (lf 12416639145)) (node (lf 8389369885) (lf 134153975529546) (lf 8389369885) (lf 8389369885)) (lf 3359023)) (node (node (lf 120407060603027) (lf 8043699252721969889338) (lf 120407060603027) (lf 120407060603027)) (node (lf 466993) (lf 1126008769299300422) (lf 466993) (lf 466993)) (lf 65978214719528) (lf 1117024662070427760)) (node (node (lf 12215189671) (lf 9371927887421373104206) (lf 12215189671) (lf 12215189671)) (node (lf 131405666967751) (lf 15570108424) (lf 131405666967751) (lf 131405666967751)) (lf 68177774944308) (lf 8043492070646436053020))) (node (node (node (lf 22541666230281) (lf 9298140884738121613342) (lf 22541666230281) (lf 22541666230281)) (node (lf 1482805) (lf 10805690382) (lf 1482805) (lf 1482805)) (node (lf 5973286937) (lf 115459056353306) (lf 5973286937) (lf 5973286937)) (lf 69827243663455)) (node (node (lf 99516071190675) (lf 9371873826633658515502) (lf 99516071190675) (lf 99516071190675)) (node (lf 16845873339) (lf 1157533967026012198) (lf 16845873339) (lf 16845873339)) (lf 6376054815) (lf 3391829)) (node (node (lf 8117414157133615939732) (lf 9371927876426256826426) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630403) (lf 1126027460996972648) (lf 1630403) (lf 1630403)) (lf 7583932461) (lf 8043618164838932889616)) (node (node (lf 1044936280432255142) (lf 9150666042126304673878) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 5436465225) (lf 115458116829196) (lf 5436465225) (lf 5436465225)) (lf 9298276040562678857908) (lf 8855247889082935050268))) (node (node (node (lf 112711552966797) (lf 9298059825442386935848) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702591025301) (lf 1157509776561881108) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232909905947) (lf 9002902910864219226148) (lf 52232909905947) (lf 52232909905947)) (lf 1056881)) (node (node (lf 7822230218758660702340) (lf 9298086853637220974644) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8389107741) (lf 891810593559330866) (lf 8389107741) (lf 8389107741)) (lf 1056857) (lf 3449251)) (node (node (lf 270367) (lf 9298239987019668127816) (lf 270367) (lf 270367)) (node (lf 128107132035271) (lf 1107963581577674760) (lf 128107132035271) (lf 128107132035271)) (lf 132507191861423) (lf 7379400274593406222360)) (node (node (lf 12684992653) (lf 17247248392) (lf 12684992653) (lf 12684992653)) (node (lf 6040485971) (lf 9224110705267177717774) (lf 6040485971) (lf 6040485971)) (lf 140204310192311) (lf 8043699236229295472668))) (node (node (node (lf 927837191354318991) (lf 9372026945722454507560) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639143) (lf 1157559254585868308) (lf 12416639143) (lf 12416639143)) (node (lf 138003407855819) (lf 111062620389426) (lf 138003407855819) (lf 138003407855819)) (lf 3408153)) (node (node (lf 117659959279768) (lf 9371864823832450269238) (lf 117659959279768) (lf 117659959279768)) (node (lf 8523341871) (lf 17248927854) (lf 8523341871) (lf 8523341871)) (lf 1712289) (lf 3539327)) (node (node (lf 125905424130181) (lf 9298140910026889052236) (lf 125905424130181) (lf 125905424130181)) (node (lf 6241755211) (lf 11140382728) (lf 6241755211) (lf 6241755211)) (lf 16846332147) (lf 9371864807339775852568)) (node (node (lf 16040452239) (lf 141299189956616) (lf 16040452239) (lf 16040452239)) (node (lf 121510330785941) (lf 137448483930126) (lf 121510330785941) (lf 121510330785941)) (lf 2056315) (lf 8043537107742221467678)))) (node (node (node (node (lf 122889) (lf 9371783745845017919518) (lf 122889) (lf 122889)) (node (lf 3892740147) (lf 945844441829752844) (lf 3892740147) (lf 3892740147)) (node (lf 16577650899) (lf 9002902902068126203924) (lf 16577650899) (lf 16577650899)) (lf 8389615709)) (node (node (lf 12013756563) (lf 9297996778346138517550) (lf 12013756563) (lf 12013756563)) (node (lf 12416622745) (lf 17248321572) (lf 12416622745) (lf 12416622745)) (node (lf 14832853149) (lf 130855977467986) (lf 14832853149) (lf 14832853149)) (lf 3359035)) (node (node (lf 981871590655615122) (lf 8043708259921224646714) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564833) (lf 1157559258209747018) (lf 1564833) (lf 1564833)) (lf 128108474212521) (lf 7379382255796850196496)) (node (node (lf 57727112241189) (lf 9372062995410194464846) (lf 57727112241189) (lf 57727112241189)) (node (lf 113813078204559) (lf 16778215432) (lf 113813078204559) (lf 113813078204559)) (lf 139104664576181) (lf 9371657643955939688476))) (node (node (node (lf 1155085) (lf 9298275992726942973982) (lf 1155085) (lf 1155085)) (node (lf 64324987412517) (lf 1157536164438687758) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711885015) (lf 135250265948186) (lf 16711885015) (lf 16711885015)) (lf 115457138711704186634616894)) (node (node (lf 86321931657349) (lf 9371927869829187059758) (lf 86321931657349) (lf 86321931657349)) (node (lf 12550824091) (lf 1157540564095877158) (lf 12550824091) (lf 12550824091)) (lf 14967070935) (lf 3440993)) (node (node (lf 52228882915343) (lf 9298276008120105762874) (lf 52228882915343) (lf 52228882915343)) (node (lf 47834058006599) (lf 1126030759531855982) (lf 47834058006599) (lf 47834058006599)) (lf 7516815404) (lf 9150485859658302554128)) (node (node (lf 12483674284) (lf 9372062999808240975958) (lf 12483674284) (lf 12483674284)) (node (lf 7583965201) (lf 8781596011980690964492) (lf 7583965201) (lf 7583965201)) (lf 66528440148023) (lf 9371765730346996776988))) (node (node (node (lf 918828892453732493) (lf 9371864816135868874792) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 6936804533563976614036) (lf 1157516373631746068) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 67626072694811) (lf 108862791794726) (lf 67626072694811) (lf 67626072694811)) (lf 2105585)) (node (node (lf 12282175635) (lf 8855419039062914973748) (lf 12282175635) (lf 12282175635)) (node (lf 16980091067) (lf 945853789087875122) (lf 16980091067) (lf 16980091067)) (lf 1827033) (lf 3375485)) (node (node (lf 1319071) (lf 9372081006510169096264) (lf 1319071) (lf 1319071)) (node (lf 1044953874766045382) (lf 909808493555515400) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 131957436039342) (lf 8043492068447412797464)) (node (node (lf 1433647) (lf 141302814277665) (lf 1433647) (lf 1433647)) (node (lf 133605361377491) (lf 7453286324582622838798) (lf 133605361377491) (lf 133605361377491)) (lf 1144050661371592886) (lf 8043735265026314502172))) (node (node (node (lf 26939175854089) (lf 9371765739143089799212) (lf 26939175854089) (lf 26939175854089)) (node (lf 16577388723) (lf 747686059164614682) (lf 16577388723) (lf 16577388723)) (node (lf 9224371956933029675210) (lf 134152364916786) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3522841)) (node (node (lf 84628054252200188107194376) (lf 8855401025763917086774) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17114325179) (lf 17248993398) (lf 17114325179) (lf 17114325179)) (lf 1990851) (lf 878304192522305566)) (node (node (lf 810742502202318980) (lf 9298276018015710412876) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 990906280989769868) (lf 11945787400) (lf 990906280989769868) (lf 990906280989769868)) (lf 16577880275) (lf 9372080980121890029592)) (node (node (lf 3288719377) (lf 111061479538696) (lf 3288719377) (lf 3288719377)) (node (lf 9003002018649834406036) (lf 84672327663636) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 69827243499579) (lf 8043564129339985739806)))) (node (node (node (node (lf 581647) (lf 8855355976573503766558) (lf 581647) (lf 581647)) (node (lf 102816619585683) (lf 1157559254048997388) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002144061571270) (lf 90170288537626) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 114852675792889672658288700)) (node (node (lf 29139004497941) (lf 8043699246124900122670) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622809) (lf 1157555957124677668) (lf 16711622809) (lf 16711622809)) (node (lf 16980353229) (lf 137454523727976) (lf 16980353229) (lf 16980353229)) (lf 3473729)) (node (node (lf 15944730714125) (lf 8043744288718243676218) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548449) (lf 1157552661676752978) (lf 1548449) (lf 1548449)) (lf 136904835670185) (lf 8043483056850111528976)) (node (node (lf 89464347826477860678582280) (lf 9298239993616737894484) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 122609439662223) (lf 1098993765584617480) (lf 122609439662223) (lf 122609439662223)) (lf 136905641074869) (lf 8043555121041219354652))) (node (node (node (lf 42334217805837) (lf 8043618178033072422952) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568025198314593222676) (lf 1157555955648282638) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16711885001) (lf 9224119724561060380708) (lf 16711885001) (lf 16711885001)) (lf 9445881521099734106302)) (node (node (lf 117108257235077) (lf 9372080992216517935150) (lf 117108257235077) (lf 117108257235077)) (node (lf 9224227824150620029082) (lf 1157555957258895398) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 17114587351) (lf 3539297)) (node (node (lf 10551960982613844549646) (lf 9150503904843137646664) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 113263121064130) (lf 1157562559563251828) (lf 113263121064130) (lf 113263121064130)) (lf 69826572574767) (lf 8043708236831480463376)) (node (node (lf 1417261) (lf 9372026973210245202010) (lf 1417261) (lf 1417261)) (node (lf 14027448465) (lf 84671925010446) (lf 14027448465) (lf 14027448465)) (lf 65978684325942) (lf 7896044218846057807900))) (node (node (node (lf 25840603766799) (lf 9150512894450206359592) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 10805739540) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 130853024677926) (lf 121510733439131) (lf 121510733439131)) (lf 3514795)) (node (node (lf 14429905049) (lf 9298239976024551850036) (lf 14429905049) (lf 14429905049)) (node (lf 4228341815) (lf 1157559256599134258) (lf 4228341815) (lf 4228341815)) (lf 1810649) (lf 3506557)) (node (node (lf 1351717) (lf 9298086866831360507980) (lf 1351717) (lf 1351717)) (node (lf 5235114059) (lf 11006148616) (lf 5235114059) (lf 5235114059)) (lf 7584210993) (lf 7379508360984463310872)) (node (node (lf 11879702671) (lf 88520215609352) (lf 11879702671) (lf 11879702671)) (node (lf 8929206032956583854226) (lf 9224173755661961019406) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 66528440393817) (lf 9150566931048665137180))) (node (node (node (lf 82209907429036952849055752) (lf 8043699245025388494892) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825655833) (lf 10805788698) (lf 3825655833) (lf 3825655833)) (node (lf 9224362949183415074970) (lf 127556637229126) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3408159)) (node (node (lf 1269787) (lf 9150666024534118629430) (lf 1269787) (lf 1269787)) (node (lf 12819226783) (lf 1157540566243360838) (lf 12819226783) (lf 12819226783)) (lf 16443547813) (lf 981894683016511560)) (node (node (lf 1026919682631049348) (lf 8043744299713359953998) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535523139655) (lf 1044932977064558600) (lf 44535523139655) (lf 44535523139655)) (lf 16309182643) (lf 6641539521041959993372)) (node (node (lf 11879702701) (lf 141303216979976) (lf 11879702701) (lf 11879702701)) (node (lf 1761367) (lf 91269397528596) (lf 1761367) (lf 1761367)) (lf 140204578857179) (lf 6863008537417445982238))))) (node (node (node (node (node (lf 1597573) (lf 7600896314765679738910) (lf 1597573) (lf 1597573)) (node (lf 11879686289) (lf 725157614727577612) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856315822150) (lf 115458653700116) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 1144052860663513274)) (node (node (lf 1220755) (lf 8855419034664868462636) (lf 1220755) (lf 1220755)) (node (lf 8120639529) (lf 1157552657918656538) (lf 8120639529) (lf 8120639529)) (node (lf 6241869853) (lf 115462277578826) (lf 6241869853) (lf 6241869853)) (lf 3457321)) (node (node (lf 49481915793435) (lf 8043681238323460374586) (lf 49481915793435) (lf 49481915793435)) (node (lf 516145) (lf 1157559257941311558) (lf 516145) (lf 516145)) (lf 62129453998121) (lf 981902379597906006)) (node (node (lf 100617059377319) (lf 8855419053356566134862) (lf 100617059377319) (lf 100617059377319)) (node (lf 61028197523471) (lf 13288128520) (lf 61028197523471) (lf 61028197523471)) (lf 66528305913909) (lf 7600770212876601507868))) (node (node (node (lf 2751668233) (lf 8043744273325080887326) (lf 2751668233) (lf 2751668233)) (node (lf 1089971177462849682) (lf 1157516373229092878) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8120901717) (lf 7305712378589747757082) (lf 8120901717) (lf 8120901717)) (lf 2089087)) (node (node (lf 46182978224149) (lf 8855364992568851546158) (lf 46182978224149) (lf 46182978224149)) (node (lf 11585104751533025091634) (lf 11141390374) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6376087583) (lf 9076897073632771997770) (lf 6376087583) (lf 6376087583)) (lf 3539273)) (node (node (lf 86322065875085) (lf 8855419042361449857082) (lf 86322065875085) (lf 86322065875085)) (node (lf 2105521) (lf 1157555961688080488) (lf 2105521) (lf 2105521)) (lf 1117024664621220008) (lf 7379472327789397770256)) (node (node (lf 128105521160359) (lf 9150566962934502342742) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092566125297806) (lf 7305712370893166362636) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9298276040563618513076) (lf 6862999529118679597084))) (node (node (node (lf 95118293049477) (lf 7527172394363048755240) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322573461) (lf 1125988427059118094) (lf 134702322573461) (lf 134702322573461)) (node (lf 67626206978123) (lf 115459727441956) (lf 67626206978123) (lf 67626206978123)) (lf 1056895)) (node (node (lf 6641530511650192507012) (lf 8855355988668131672116) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8389107765) (lf 1125991177113255974) (lf 8389107765) (lf 8389107765)) (lf 778329) (lf 3375481)) (node (node (lf 12819095695) (lf 9371873840927309676616) (lf 12819095695) (lf 12819095695)) (node (lf 12101532535098593321030) (lf 801718802353078280) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 69276682272814) (lf 9372080975723843518480)) (node (node (lf 11879686285) (lf 9372063014101892137072) (lf 11879686285) (lf 11879686285)) (node (lf 14027399313) (lf 8560027918612425900046) (lf 14027399313) (lf 14027399313)) (lf 136905775308983) (lf 9371783744745506291740))) (node (node (node (lf 95668115996815) (lf 9298140890235679752232) (lf 95668115996815) (lf 95668115996815)) (node (lf 11437512784544570728498) (lf 1157552657516003348) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 138003676356811) (lf 9224281855247157641254) (lf 138003676356811) (lf 138003676356811)) (lf 3490065)) (node (node (lf 100066162573458) (lf 8043618185729653817398) (lf 100066162573458) (lf 100066162573458)) (node (lf 4228309023) (lf 17248698450) (lf 4228309023) (lf 4228309023)) (lf 2105561) (lf 3441023)) (node (node (lf 95119098552453) (lf 8855401037858544992332) (lf 95119098552453) (lf 95119098552453)) (node (lf 119860459299010) (lf 1107975676205760520) (lf 119860459299010) (lf 119860459299010)) (lf 9445818464106941382832) (lf 7527172385566955733016)) (node (node (lf 16040452263) (lf 91270269943816) (lf 16040452263) (lf 16040452263)) (node (lf 64327135158293) (lf 130851414065166) (lf 64327135158293) (lf 64327135158293)) (lf 9445854497302812229816) (lf 9298275991627431346204)))) (node (node (node (node (lf 11074117765) (lf 8855274911780210950174) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 801729253753634828) (lf 1466419) (lf 1466419)) (node (lf 122609976631495) (lf 135249863294996) (lf 122609976631495) (lf 122609976631495)) (lf 2072701)) (node (node (lf 1269907) (lf 9298276000423524368428) (lf 1269907) (lf 1269907)) (node (lf 12416639129) (lf 1157562553523453978) (lf 12416639129) (lf 12416639129)) (node (lf 14832853205) (lf 135253487173706) (lf 14832853205) (lf 14832853205)) (lf 3424565)) (node (node (lf 120409073885339) (lf 9298077849736501100602) (lf 120409073885339) (lf 120409073885339)) (node (lf 96718788214909369626001440) (lf 1157562556476244038) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 61579698176040) (lf 1144046259834699888)) (node (node (lf 12215238823) (lf 9150666037728258162766) (lf 12215238823) (lf 12215238823)) (node (lf 114912858267791) (lf 15972810760) (lf 114912858267791) (lf 114912858267791)) (lf 65978550091828) (lf 8855148809891132719132))) (node (node (node (lf 40133852274697) (lf 9371927861033094037534) (lf 40133852274697) (lf 40133852274697)) (node (lf 64325255864371) (lf 17248141326) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120901657) (lf 127553684439066) (lf 8120901657) (lf 8120901657)) (lf 69827243663423)) (node (node (lf 117108257235091) (lf 8855392014166615818286) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819325107) (lf 909818394999078950) (lf 12819325107) (lf 12819325107)) (lf 8523604047) (lf 3359063)) (node (node (lf 8117414157133615939724) (lf 9150666026733141884986) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663171) (lf 1157562558757945448) (lf 1663171) (lf 1663171)) (lf 8389238829) (lf 7527172381168909221904)) (node (node (lf 1044936280432255140) (lf 9298239994716249522262) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 5436465169) (lf 127552744914956) (lf 5436465169) (lf 5436465169)) (lf 2023543) (lf 9371756723147742019612))) (node (node (node (lf 774704907479523460) (lf 9371846801737359360040) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 103915996881045) (lf 738678859507204116) (lf 103915996881045) (lf 103915996881045)) (node (lf 67626341195803) (lf 9076707901557701165092) (lf 67626341195803) (lf 67626341195803)) (lf 2105599)) (node (node (lf 7822230220957683957892) (lf 8855392017465150701620) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685107381) (lf 1157533967831318578) (lf 12685107381) (lf 12685107381)) (lf 729121) (lf 3473785)) (node (node (lf 270365) (lf 9372026963314640552008) (lf 270365) (lf 270365)) (node (lf 128107668906183) (lf 801722100888010760) (lf 128107668906183) (lf 128107668906183)) (lf 140203773255855) (lf 8043483061248158040088)) (node (node (lf 97318390243469) (lf 88520216551438) (lf 97318390243469) (lf 97318390243469)) (node (lf 6040502355) (lf 91268994875406) (lf 6040502355) (lf 6040502355)) (lf 1144050661371822294) (lf 8855355975473992138780))) (node (node (node (lf 113261375897743) (lf 9298275998224501112872) (lf 113261375897743) (lf 113261375897743)) (node (lf 135802102669479) (lf 1157560354097512468) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 115460666966066) (lf 120410684874907) (lf 120410684874907)) (lf 3424537)) (node (node (lf 117659959279762) (lf 7896134305132256542774) (lf 117659959279762) (lf 117659959279762)) (node (lf 8523341855) (lf 16375881844) (lf 8523341855) (lf 8523341855)) (lf 9445732885817342951584) (lf 878288799225069596)) (node (node (lf 99517413499013) (lf 9150666036628746534988) (lf 99517413499013) (lf 99517413499013)) (node (lf 5167996941) (lf 909818389160312840) (lf 5167996941) (lf 5167996941)) (lf 16443662547) (lf 9298113859841822457880)) (node (node (lf 131403384938639) (lf 1318920) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470319253) (lf 9002920913168100835342) (lf 134704470319253) (lf 134704470319253)) (lf 69827377979483) (lf 6862963501421172195358)))) (node (node (node (node (lf 319497) (lf 8043681222930297585694) (lf 319497) (lf 319497)) (node (lf 3892756531) (lf 1157540562351046668) (lf 3892756531) (lf 3892756531)) (node (lf 14967038151) (lf 9076689878363098628116) (lf 14967038151) (lf 14967038151)) (lf 8389615677)) (node (node (lf 14161240211) (lf 9371783754641110941742) (lf 14161240211) (lf 14161240211)) (node (lf 16711622837) (lf 1157533966891794468) (lf 16711622837) (lf 16711622837)) (node (lf 14832804045) (lf 134154512400466) (lf 14832804045) (lf 14832804045)) (lf 3375425)) (node (node (lf 981886983952629915) (lf 9298086856935755857978) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105535) (lf 1157560357721391178) (lf 2105535) (lf 2105535)) (lf 136905372803273) (lf 5829873768000938803216)) (node (node (lf 57727112241161) (lf 9372081009808703979598) (lf 57727112241161) (lf 57727112241161)) (node (lf 131406606491851) (lf 1098987168514752520) (lf 131406606491851) (lf 131406606491851)) (lf 139104933028069) (lf 6862945485923151052828))) (node (node (node (lf 24740957921293) (lf 9372080983420424912926) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987412501) (lf 945844441963970574) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564384921) (lf 137449289236506) (lf 14564384921) (lf 14564384921)) (lf 115457138711704186097745982)) (node (node (lf 99516339658901) (lf 9298239972726016966702) (lf 99516339658901) (lf 99516339658901)) (node (lf 16845856947) (lf 1044926383820439590) (lf 16845856947) (lf 16845856947)) (lf 14967070927) (lf 3473761)) (node (node (lf 52231030431771) (lf 9372062984415078187066) (lf 52231030431771) (lf 52231030431771)) (node (lf 5839118407) (lf 1157562559160598638) (lf 5839118407) (lf 5839118407)) (lf 8322121772) (lf 9371846788543219826704)) (node (node (lf 1425580) (lf 9372081014206750490710) (lf 1425580) (lf 1425580)) (node (lf 14027448525) (lf 9224317869750525509644) (lf 14027448525) (lf 14027448525)) (lf 69826975031351) (lf 7379535384781250838556))) (node (node (node (lf 918828892453707908) (lf 7896134297435675148328) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9002857885867424759972) (lf 801729254290505748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 67626072629275) (lf 111061815083046) (lf 67626072629275) (lf 67626072629275)) (lf 3416479)) (node (node (lf 14429659283) (lf 9150566944242804670516) (lf 14429659283) (lf 14429659283)) (node (lf 12685058221) (lf 1157540564901183538) (lf 12685058221) (lf 12685058221)) (lf 1827025) (lf 3391869)) (node (node (lf 1319069) (lf 7822347340931912024140) (lf 1319069) (lf 1319069)) (node (lf 127557846040777) (lf 1071938082556772360) (lf 127557846040777) (lf 127557846040777)) (lf 139654017433774) (lf 7379454317788934766616)) (node (node (lf 11142328850567662002190) (lf 137449759055994) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 120410953375891) (lf 7748434229762512535566) (lf 120410953375891) (lf 120410953375891)) (lf 1144050111280234678) (lf 8043744272225569259548))) (node (node (node (lf 82209907356971112272592904) (lf 8043618180232095678508) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12819292327) (lf 1157516374034399258) (lf 12819292327) (lf 12819292327)) (node (lf 8191345281055680184474) (lf 9002902918560800620594) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3391773)) (node (node (lf 12416393365) (lf 9298122883533751631926) (lf 12416393365) (lf 12416393365)) (node (lf 12819292335) (lf 17249026170) (lf 12819292335) (lf 12819292335)) (lf 16242213058) (lf 981891931754414110)) (node (node (lf 1026919682631073957) (lf 9372062994310682837068) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 990906280989769868) (lf 891810587452260360) (lf 990906280989769868) (lf 990906280989769868)) (lf 16577880243) (lf 6198817663272125448220)) (node (node (lf 3288702993) (lf 115459526115336) (lf 3288702993) (lf 3288702993)) (node (lf 1098997070630109332) (lf 7305604288900155785236) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 68177976049722) (lf 6862999530218191224862)))) (node (node (node (node (lf 581671) (lf 9298077834343338311710) (lf 581671) (lf 581671)) (node (lf 133603213631667) (lf 1157560353560641548) (lf 133603213631667) (lf 133603213631667)) (node (lf 5973401685) (lf 7305649328194964455450) (lf 5973401685) (lf 5973401685)) (lf 139105067245757)) (node (node (lf 46731190542357) (lf 9298077843139431333934) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 1157559255659610148) (lf 1531963) (lf 1531963)) (node (lf 14832738461) (lf 137454926381166) (lf 14832738461) (lf 14832738461)) (lf 3506497)) (node (node (lf 51129237069845) (lf 8855401027962940342330) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105533) (lf 1157555960211685458) (lf 2105533) (lf 2105533)) (lf 1117024664621449416) (lf 6862900443329807499280)) (node (node (lf 89464347826477860678565896) (lf 9372026969911710318676) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 131405532684431) (lf 78074720927756) (lf 131405532684431) (lf 131405532684431)) (lf 139104664461525) (lf 6715398554930970476572))) (node (node (node (lf 86321394720901) (lf 8855274917277769089064) (lf 86321394720901) (lf 86321394720901)) (node (lf 101716973740197) (lf 1098966829294845966) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564270233) (lf 97867541135396) (lf 14564270233) (lf 14564270233)) (lf 9445881521099733975230)) (node (node (lf 117110136316053) (lf 7822239241346715402292) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094124085) (lf 1098969579348983846) (lf 4094124085) (lf 4094124085)) (lf 14967038111) (lf 3457393)) (node (node (lf 10671579279) (lf 9298077857433082495048) (lf 10671579279) (lf 10671579279)) (node (lf 117661167575234) (lf 1126035157578367094) (lf 117661167575234) (lf 117661167575234)) (lf 62129856700463) (lf 9371873810140984098832)) (node (node (lf 4094009381) (lf 9298276025712291807322) (lf 4094009381) (lf 4094009381)) (node (lf 14027432137) (lf 7305604285601620901902) (lf 14027432137) (lf 14027432137)) (lf 69277219209270) (lf 8043618171436002656284))) (node (node (node (lf 43432789811215) (lf 8855392010868080934952) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339772796967) (lf 9933168660) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 134151559610406) (lf 138003542139083) (lf 138003542139083)) (lf 3547567)) (node (node (lf 12282224787) (lf 9372026952319524274228) (lf 12282224787) (lf 12282224787)) (node (lf 4228341807) (lf 1157560356110778418) (lf 4228341807) (lf 4228341807)) (lf 1810641) (lf 3539325)) (node (node (lf 2953117733) (lf 8855392030659290234956) (lf 2953117733) (lf 2953117733)) (node (lf 6040420427) (lf 891802890870751240) (lf 6040420427) (lf 6040420427)) (lf 7584161873) (lf 7379517368183718068248)) (node (node (lf 16040468655) (lf 141296773742600) (lf 16040468655) (lf 16040468655)) (node (lf 8929206034056095482002) (lf 108861181181966) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 66528440393785) (lf 9298140883638609985564))) (node (node (node (lf 97316511015053) (lf 9150503889449974857772) (lf 97316511015053) (lf 97316511015053)) (node (lf 8120639543) (lf 17248239642) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956382669815962) (lf 130855172161606) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3440927)) (node (node (lf 32437673631771) (lf 9372026953419035902006) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325167) (lf 1044943976006484038) (lf 17114325167) (lf 17114325167)) (lf 134155989721252) (lf 1144026468625399884)) (node (node (lf 1368103) (lf 8855401038958056620110) (lf 1368103) (lf 1368103)) (node (lf 52232104534087) (lf 1071954575231434760) (lf 52232104534087) (lf 52232104534087)) (lf 9224480056519836713138) (lf 6715326497336932417564)) (node (node (lf 11879702697) (lf 134151224066056) (lf 11879702697) (lf 11879702697)) (node (lf 48934106587207) (lf 97866467393556) (lf 48934106587207) (lf 48934106587207)) (lf 140204578857147) (lf 8043600158137004769310))))) (node (node (node (node (node (lf 1597587) (lf 7822257243650597011486) (lf 1597587) (lf 1597587)) (node (lf 16174686381) (lf 1157506477490077708) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748167) (lf 127553281785876) (lf 119311441748167) (lf 119311441748167)) (lf 1144052860663316666)) (node (node (lf 10403094675) (lf 9298140892434703007788) (lf 10403094675) (lf 10403094675)) (node (lf 8120639513) (lf 1157555956453589018) (lf 8120639513) (lf 8120639513)) (node (lf 8389369941) (lf 127556905664586) (lf 8389369941) (lf 8389369941)) (lf 3506473)) (node (node (lf 102815008792731) (lf 8855337977568157040698) (lf 102815008792731) (lf 102815008792731)) (node (lf 1056831) (lf 1107994370789785670) (lf 1056831) (lf 1056831)) (lf 66527500509225) (lf 1080983770423492698)) (node (node (lf 100067236446375) (lf 9150566958536455831630) (lf 100067236446375) (lf 100067236446375)) (node (lf 100949364644900102929432590) (lf 13556596744) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 68727329169461) (lf 7822131141761518780444))) (node (node (node (lf 4899151881) (lf 8855419026968287068190) (lf 4899151881) (lf 4899151881)) (node (lf 1089973376486105234) (lf 801729253887852558) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 5973385241) (lf 108861986488346) (lf 5973385241) (lf 5973385241)) (lf 69827243729007)) (node (node (lf 46182978256917) (lf 9150512897748741242926) (lf 46182978256917) (lf 46182978256917)) (node (lf 12685107379) (lf 17248337958) (lf 12685107379) (lf 12685107379)) (node (lf 6376054863) (lf 9224471026222716846154) (lf 6376054863) (lf 6376054863)) (lf 3359055)) (node (node (lf 103914386137229) (lf 9150566947541339553850) (lf 103914386137229) (lf 103914386137229)) (node (lf 2105505) (lf 1157559260223012968) (lf 2105505) (lf 2105505)) (lf 8389533773) (lf 9371765723749927010320)) (node (node (lf 828759099802173604) (lf 9298140915524447191126) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8781650092566125265038) (lf 108861046964236) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9298276040563618382004) (lf 7822230220953321111580))) (node (node (node (lf 112710479093893) (lf 7600959370658021179432) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716973625493) (lf 1157562552718147598) (lf 101716973625493) (lf 101716973625493)) (node (lf 67626206978075) (lf 127554355527716) (lf 67626206978075) (lf 67626206978075)) (lf 1056893)) (node (node (lf 7822122132367603810436) (lf 9150503893848021368884) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094009373) (lf 1157562554328760358) (lf 4094009373) (lf 4094009373)) (lf 778321) (lf 3408249)) (node (node (lf 8191210140627843104910) (lf 8855419050058031251528) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485877768) (lf 9529573384) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 140203907735759) (lf 5829873772398985314328)) (node (node (lf 12684992677) (lf 9372081028500401651824) (lf 12684992677) (lf 12684992677)) (node (lf 1728595) (lf 8781388847497343172622) (lf 1728595) (lf 1728595)) (lf 140204310421719) (lf 7527172387765978988572))) (node (node (node (lf 113260302041231) (lf 9371927866530652176424) (lf 113260302041231) (lf 113260302041231)) (node (lf 11437512784544570728486) (lf 1071945231933227028) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 122610245001371) (lf 9224471006431507546150) (lf 122610245001371) (lf 122610245001371)) (lf 3522833)) (node (node (lf 117658348617874) (lf 9297996782744185028662) (lf 117658348617874) (lf 117658348617874)) (node (lf 8523341879) (lf 15570575464) (lf 8523341879) (lf 8523341879)) (lf 1777825) (lf 3473791)) (node (node (lf 125905692598437) (lf 9298122895628379537484) (lf 125905692598437) (lf 125905692598437)) (node (lf 119860593516738) (lf 1125990074983677960) (lf 119860593516738) (lf 119860593516738)) (lf 1153054011328954544) (lf 7822320290746845429784)) (node (node (lf 12819226767) (lf 141298384551944) (lf 12819226767) (lf 12819226767)) (node (lf 102762974726248130400632852) (lf 134149948997646) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445854497302006923448) (lf 9372080982320913285148)))) (node (node (node (node (lf 11074183301) (lf 9150422816960100646942) (lf 11074183301) (lf 11074183301)) (node (lf 32439284441139) (lf 10805673996) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116164807) (lf 137448886583316) (lf 135804116164807) (lf 135804116164807)) (lf 8389615733)) (node (node (lf 1466515) (lf 9372080991117006307372) (lf 1466515) (lf 1466515)) (node (lf 16711622839) (lf 1157522971775352868) (lf 16711622839) (lf 16711622839)) (node (lf 14832853197) (lf 137452510462026) (lf 14832853197) (lf 14832853197)) (lf 3359031)) (node (node (lf 120409073901723) (lf 9371864826031473524794) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564861) (lf 1157540566511796298) (lf 1564861) (lf 1564861)) (lf 65977744687144) (lf 1144052856904466556)) (node (node (lf 1384489) (lf 9298239990318203011150) (lf 1384489) (lf 1384489)) (node (lf 122609439695047) (lf 16375513096) (lf 122609439695047) (lf 122609439695047)) (lf 68177573347380) (lf 9150296715071022415900))) (node (node (node (lf 40134926016521) (lf 9298239963929923944478) (lf 40134926016521) (lf 40134926016521)) (node (lf 64325524299827) (lf 891801246435426318) (lf 64325524299827) (lf 64325524299827)) (node (lf 14564384981) (lf 130852219371546) (lf 14564384981) (lf 14564384981)) (lf 69826975227999)) (node (node (lf 117108525670547) (lf 9371900848231422787630) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819325083) (lf 1157536166049300518) (lf 12819325083) (lf 12819325083)) (lf 6375989279) (lf 3375457)) (node (node (lf 8117414157133615890572) (lf 9298239979323086733370) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1728707) (lf 1157559260625666158) (lf 1728707) (lf 1728707)) (lf 8322416716) (lf 7822320286348798918672)) (node (node (lf 12550791341) (lf 9372026971011221946454) (lf 12550791341) (lf 12550791341)) (node (lf 5436448841) (lf 9076689873965052117004) (lf 5436448841) (lf 5436448841)) (lf 69827109511255) (lf 6863008536317934354460))) (node (node (node (lf 918820095555379332) (lf 8855355982071061905448) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 134702859460773) (lf 1157515274120101908) (lf 134702859460773) (lf 134702859460773)) (node (lf 67626072694859) (lf 97867675353126) (lf 67626072694859) (lf 67626072694859)) (lf 2105597)) (node (node (lf 7822230220957885309060) (lf 9150539922645040398388) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12685107373) (lf 909824992068845618) (lf 12685107373) (lf 12685107373)) (lf 106390194915959185433296928) (lf 3506553)) (node (node (lf 270361) (lf 9298276015816687157320) (lf 270361) (lf 270361)) (node (lf 1044953874766045382) (lf 9932275720) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 139654084813006) (lf 6862900447727854010392)) (node (node (lf 103915460010125) (lf 88520619204628) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410953392339) (lf 97866064740366) (lf 120410953392339) (lf 120410953392339)) (lf 1144050661371822262) (lf 9371864809538799108124))) (node (node (node (lf 9346855575561) (lf 9372062974519473537064) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282388647) (lf 1157562553120800788) (lf 12282388647) (lf 12282388647)) (node (lf 138003407855771) (lf 127555295051826) (lf 138003407855771) (lf 138003407855771)) (lf 3473689)) (node (node (lf 10330573028833030774804) (lf 9150512902146787754038) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819325111) (lf 17248977012) (lf 12819325111) (lf 12819325111)) (lf 1990885) (lf 878304192388087836)) (node (node (lf 125906229502117) (lf 9298239989218691383372) (lf 125906229502117) (lf 125906229502117)) (node (lf 121509793849485) (lf 945847186716147720) (lf 121509793849485) (lf 121509793849485)) (lf 16443662515) (lf 8855419023669752184856)) (node (node (lf 8781505959783715618958) (lf 2105352) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1098999269854716114) (lf 8560235084195285319694) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 69827377979451) (lf 8043555122140730982430)))) (node (node (node (node (lf 581641) (lf 9150485867354883948574) (lf 581641) (lf 581641)) (node (lf 102816619602099) (lf 1157552656979132428) (lf 102816619602099) (lf 102816619602099)) (node (lf 16577716439) (lf 8560199058696801173524) (lf 16577716439) (lf 16577716439)) (lf 8389566557)) (node (node (lf 14161436819) (lf 7600959373956556062766) (lf 14161436819) (lf 14161436819)) (node (lf 12416524441) (lf 1157540563961659428) (lf 12416524441) (lf 12416524441)) (node (lf 16980353237) (lf 135254024044626) (lf 16980353237) (lf 16980353237)) (lf 3408193)) (node (node (lf 981886983818403986) (lf 9371873833230728282170) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1548473) (lf 1126010968322555978) (lf 1548473) (lf 1548473)) (lf 136905372803241) (lf 6862891436130552741904)) (node (node (lf 57727112224777) (lf 9150566961834990714964) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532717199) (lf 1107996566926999560) (lf 131405532717199) (lf 131405532717199)) (lf 139104933028053) (lf 8043537106642709839900))) (node (node (node (lf 42333143965709) (lf 9371765736944066543656) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325524299813) (lf 1157540562485264398) (lf 64325524299813) (lf 64325524299813)) (node (lf 14564368585) (lf 91270471270436) (lf 14564368585) (lf 14564368585)) (lf 115457138711701987074490430)) (node (node (lf 117108525703317) (lf 9372026949020989390894) (lf 117108525703317) (lf 117108525703317)) (node (lf 138001260109979) (lf 1157552658723962918) (lf 138001260109979) (lf 138001260109979)) (lf 17114587355) (lf 3490145)) (node (node (lf 10551960982613844549658) (lf 9372080998813587701818) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 118211393167559) (lf 1108019659557224564) (lf 118211393167559) (lf 118211393167559)) (lf 1957999) (lf 9298077826646756917264)) (node (node (lf 1523884) (lf 9150666044325327929434) (lf 1523884) (lf 1523884)) (node (lf 14027448521) (lf 81373390077966) (lf 14027448521) (lf 14027448521)) (lf 69277286588502) (lf 7600896313666168111132))) (node (node (node (lf 1171471) (lf 8043708250025619996712) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 1157522970701611028) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510733439179) (lf 115459861659686) (lf 121510733439179) (lf 121510733439179)) (lf 3449251)) (node (node (lf 12282224793) (lf 9298140896832749518900) (lf 12282224793) (lf 12282224793)) (node (lf 12684992669) (lf 1157552659529269298) (lf 12684992669) (lf 12684992669)) (lf 2105567) (lf 3416479)) (node (node (lf 1319065) (lf 8855365009061525962828) (lf 1319065) (lf 1319065)) (node (lf 1663051) (lf 1098959680723648520) (lf 1663051) (lf 1663051)) (lf 7584211049) (lf 7379481339386699038744)) (node (node (lf 91277957943850287122137102) (lf 88520081375240) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8043744303020015894674) (lf 8781451897892126474254) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2039929) (lf 8855401011470265925660))) (node (node (node (lf 82209907429036952849072140) (lf 7527172396562072010796) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16577388711) (lf 801729254693158938) (lf 16577388711) (lf 16577388711)) (node (lf 9224371956933029675162) (lf 111063962566726) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440925)) (node (node (lf 14563877013) (lf 8855419040162426601526) (lf 14563877013) (lf 14563877013)) (node (lf 12819292319) (lf 1157536168196784198) (lf 12819292319) (lf 12819292319)) (lf 16443580645) (lf 1144021519950659638)) (node (node (lf 1026915284316102788) (lf 9372081008709192351820) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 120960239378572) (lf 909824986230177800) (lf 120960239378572) (lf 120960239378572)) (lf 16846315731) (lf 6346391615862070296604)) (node (node (lf 3288670225) (lf 141301337702408) (lf 3288670225) (lf 3288670225)) (node (lf 1098999269653364884) (lf 90169885884436) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 69277487677498) (lf 7822230222052832739358)))) (node (node (node (node (lf 1677860873) (lf 8043708244528061857822) (lf 1677860873) (lf 1677860873)) (node (lf 133603213598867) (lf 1157506477624295438) (lf 133603213598867) (lf 133603213598867)) (node (lf 5973401673) (lf 91269800181786) (lf 5973401673) (lf 5973401673)) (lf 1153060609606975676)) (node (node (lf 46732801155093) (lf 9371864819434403758126) (lf 46732801155093) (lf 46732801155093)) (node (lf 67624059232283) (lf 1157560355171254308) (lf 67624059232283) (lf 67624059232283)) (node (lf 6376087639) (lf 137455463252086) (lf 6376087639) (lf 6376087639)) (lf 3522881)) (node (node (lf 85835946946058649289785356) (lf 9150548933142830039098) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1515681) (lf 1157559258746617938) (lf 1515681) (lf 1515681)) (lf 1117024664621449384) (lf 7379409277394614468624)) (node (node (lf 97318121824421) (lf 9298276022413756923988) (lf 97318121824421) (lf 97318121824421)) (node (lf 8781650092566125297862) (lf 7748326142271943819276) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139104664461493) (lf 6862972507520915324956))) (node (node (node (lf 95117487743109) (lf 9150422822457658785832) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915996995749) (lf 1157559254183215118) (lf 103915996995749) (lf 103915996995749)) (node (lf 16711884953) (lf 7305712384087305895972) (lf 16711884953) (lf 16711884953)) (lf 9445881521099197104318)) (node (node (lf 117108525670533) (lf 9371765743541136310324) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094124061) (lf 1157559255793827878) (lf 4094124061) (lf 4094124061)) (lf 17114587343) (lf 3482023)) (node (node (lf 12819095707) (lf 9371864833728054919240) (lf 12819095707) (lf 12819095707)) (node (lf 117661570228418) (lf 1157562559697469558) (lf 117661570228418) (lf 117661570228418)) (lf 69826438094895) (lf 9298239956233342550032)) (node (node (lf 3020201997) (lf 9372063002007264231514) (lf 3020201997) (lf 3020201997)) (node (lf 16174948557) (lf 90169483231246) (lf 16174948557) (lf 16174948557)) (lf 136905775538391) (lf 8855274910680699322396))) (node (node (node (lf 43433863553039) (lf 9371909852132142661672) (lf 43433863553039) (lf 43433863553039)) (node (lf 65425170161715) (lf 17248190484) (lf 65425170161715) (lf 65425170161715)) (node (lf 138003542139035) (lf 135251071254566) (lf 138003542139035) (lf 138003542139035)) (lf 3383707)) (node (node (lf 14429708435) (lf 9298276004821570879540) (lf 14429708435) (lf 14429708435)) (node (lf 4228341791) (lf 13288874054) (lf 4228341791) (lf 4228341791)) (lf 2105565) (lf 3359103)) (node (node (lf 3489988645) (lf 9150539935839179931724) (lf 3489988645) (lf 3489988645)) (node (lf 6040436811) (lf 909817289648668680) (lf 6040436811) (lf 6040436811)) (lf 111225898279995991730552880) (lf 9371765728147973521432)) (node (node (lf 131403519221927) (lf 88520618311688) (lf 131403519221927) (lf 131403519221927)) (node (lf 1744981) (lf 111060204470286) (lf 1744981) (lf 1744981)) (lf 113643749955258445950812216) (lf 9371927859933582409756))) (node (node (node (lf 7674638256168252850316) (lf 9371864818334892130348) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825639449) (lf 1157533966220705818) (lf 3825639449) (lf 3825639449)) (node (lf 6241869909) (lf 134153707094086) (lf 6241869909) (lf 6241869909)) (lf 3490079)) (node (node (lf 50029859676187) (lf 9298276005921082507318) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325151) (lf 1157552660871446598) (lf 17114325151) (lf 17114325151)) (lf 1908841) (lf 981897981551394894)) (node (node (lf 30239724216359) (lf 9150548944137946316878) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028197556295) (lf 1098976173398310920) (lf 61028197556295) (lf 61028197556295)) (lf 2007157) (lf 6862900449926877265948)) (node (node (lf 11879702673) (lf 141303619682312) (lf 11879702673) (lf 11879702673)) (node (lf 65427317907539) (lf 7305712375291212873748) (lf 65427317907539) (lf 65427317907539)) (lf 140204578660539) (lf 9371765731446508404766))))) (node (node (node (node (node (lf 13020315780) (lf 7896044219945569435678) (lf 13020315780) (lf 13020315780)) (node (lf 11879653521) (lf 1157509776025010188) (lf 11879653521) (lf 11879653521)) (node (lf 135804250415303) (lf 130851816718356) (lf 135804250415303) (lf 135804250415303)) (lf 1135045111048782010)) (node (node (lf 12013707411) (lf 9150666019036560490540) (lf 12013707411) (lf 12013707411)) (node (lf 12416639157) (lf 1157559254988521498) (lf 12416639157) (lf 12416639157)) (node (lf 6241820701) (lf 130855440597066) (lf 6241820701) (lf 6241820701)) (lf 3391789)) (node (node (lf 102814874558611) (lf 9150485882748046737466) (lf 102814874558611) (lf 102814874558611)) (node (lf 499769) (lf 1157560357452955718) (lf 499769) (lf 499769)) (lf 65978214719560) (lf 1144034165206794330)) (node (node (lf 11678318759) (lf 9298140911126400680014) (lf 11678318759) (lf 11678318759)) (node (lf 114912858300615) (lf 14093533192) (lf 114912858300615) (lf 114912858300615)) (lf 68177774944340) (lf 7895918118056491204636))) (node (node (node (lf 4899282953) (lf 9150566932148176764958) (lf 4899282953) (lf 4899282953)) (node (lf 1089973376620322962) (lf 1157522970298957838) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8120901705) (lf 111061009776666) (lf 8120901705) (lf 8120901705)) (lf 69827243728959)) (node (node (lf 86321931657363) (lf 9298086850338686091310) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685107355) (lf 891803996489564198) (lf 12685107355) (lf 12685107355)) (node (lf 8523604055) (lf 9224480033421971603530) (lf 8523604055) (lf 8523604055)) (lf 3539279)) (node (node (lf 6936696433977169445004) (lf 9298140900131284402234) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9445588753034933305504) (lf 1157560359734657128) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 8389533741) (lf 7379535378184181071888)) (node (node (lf 8560118009301034123428) (lf 9371927891819419615318) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8781650092016033906830) (lf 111060070252556) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9150688575524852891828) (lf 8043591149838238384156))) (node (node (node (lf 112711552835717) (lf 8043681228427855724584) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025317) (lf 725164212334313492) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232909905995) (lf 134151425392676) (lf 52232909905995) (lf 52232909905995)) (lf 1056889)) (node (node (lf 7822230220957885309074) (lf 9371864822732938641460) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8389107757) (lf 17248436274) (lf 8389107757) (lf 8389107757)) (lf 761945) (lf 3424633)) (node (node (lf 1318945) (lf 9150566955237920948296) (lf 1318945) (lf 1318945)) (node (lf 12101532535098593320968) (lf 945833992576417800) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 140203907735727) (lf 6862891440528599253016)) (node (node (lf 11611185293) (lf 9372081032898448162936) (lf 11611185293) (lf 11611185293)) (node (lf 5772050515) (lf 9076536752677232869390) (lf 5772050515) (lf 5772050515)) (lf 135805995245751) (lf 8043681221830785957916))) (node (node (node (lf 113261375783055) (lf 9298239969427482083368) (lf 113261375783055) (lf 113261375783055)) (node (lf 101717107957927) (lf 1157555956050935828) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003676356763) (lf 108863597101106) (lf 138003676356763) (lf 138003676356763)) (lf 3375385)) (node (node (lf 117659959230610) (lf 9371846809433940754486) (lf 117659959230610) (lf 117659959230610)) (node (lf 4228243487) (lf 17248878696) (lf 4228243487) (lf 4228243487)) (lf 2105553) (lf 3506559)) (node (node (lf 125906229469349) (lf 8855419052257054507084) (lf 125906229469349) (lf 125906229469349)) (node (lf 1679437) (lf 801731996492808200) (lf 1679437) (lf 1679437)) (lf 16577896691) (lf 8043681219631762702360)) (node (node (lf 16040583343) (lf 97867339808776) (lf 16040583343) (lf 16040583343)) (node (lf 12544308438262711230484) (lf 135249460641806) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 9445854496202495295672) (lf 6862945487022662680606)))) (node (node (node (node (lf 90169886736517) (lf 9297996769550045495326) (lf 90169886736517) (lf 90169886736517)) (node (lf 3624304691) (lf 17248124940) (lf 3624304691) (lf 3624304691)) (node (lf 14430134471) (lf 8781541973183208931348) (lf 14430134471) (lf 14430134471)) (lf 68727732084797)) (node (node (lf 1728659) (lf 8043618181331607306286) (lf 1728659) (lf 1728659)) (node (lf 12416622761) (lf 11007172644) (lf 12416622761) (lf 12416622761)) (node (lf 16980353243) (lf 127557442535506) (lf 16980353243) (lf 16980353243)) (lf 3522871)) (node (node (lf 837756402579759250) (lf 7896134307331279798330) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564849) (lf 1157555959674814538) (lf 1564849) (lf 1564849)) (lf 136904835899593) (lf 6198790635077291409424)) (node (node (lf 22542605918217) (lf 9298276019115222040654) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532717255) (lf 16509747208) (lf 131405532717255) (lf 131405532717255)) (lf 139104664576213) (lf 9297870667660967264284))) (node (node (node (lf 40134926082057) (lf 9372026940224896368670) (lf 40134926082057) (lf 40134926082057)) (node (lf 29140480991253) (lf 1157533965415399438) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564384969) (lf 134150754304026) (lf 14564384969) (lf 14564384969)) (lf 115457138711704186634747966)) (node (node (lf 117110136283283) (lf 8855419035764380090414) (lf 117110136283283) (lf 117110136283283)) (node (lf 16845889723) (lf 945847192018108454) (lf 16845889723) (lf 16845889723)) (lf 8523603999) (lf 3408225)) (node (node (lf 34636696870927) (lf 9372026955618059157562) (lf 34636696870927) (lf 34636696870927)) (node (lf 1630279) (lf 1157560360137310318) (lf 1630279) (lf 1630279)) (lf 8322416684) (lf 8043681215233716191248)) (node (node (lf 12483674284) (lf 9298276023513268551766) (lf 12483674284) (lf 12483674284)) (node (lf 5436416017) (lf 9224263826554996965388) (lf 5436416017) (lf 5436416017)) (lf 69827109511223) (lf 8043600157037493141532))) (node (node (node (lf 918828891648401540) (lf 9298077839840896450600) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702322458773) (lf 747686058761961492) (lf 134702322458773) (lf 134702322458773)) (node (lf 50033349713947) (lf 7453286337776762372134) (lf 50033349713947) (lf 50033349713947)) (lf 2105593)) (node (node (lf 10671562899) (lf 9298113875234985246772) (lf 10671562899) (lf 10671562899)) (node (lf 12685107357) (lf 1157536166854606898) (lf 12685107357) (lf 12685107357)) (lf 1827037) (lf 3539321)) (node (node (lf 270353) (lf 9372062992111659581512) (lf 270353) (lf 270353)) (node (lf 118761216090310) (lf 891794094777597960) (lf 118761216090310) (lf 118761216090310)) (lf 139654084812974) (lf 7379409281792660979736)) (node (node (lf 846773498580074636) (lf 2105377) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 133605361361107) (lf 7305712371992677990414) (lf 133605361361107) (lf 133605361361107)) (lf 1117028513516011702) (lf 8043708243428550230044))) (node (node (node (lf 26939175854093) (lf 9372080988917983051816) (lf 26939175854093) (lf 26939175854093)) (node (lf 135801968418983) (lf 1157515274522755098) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407790235) (lf 130853829984306) (lf 138003407790235) (lf 138003407790235)) (lf 3490073)) (node (node (lf 10330573028833030774792) (lf 9371900852629469298742) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325103) (lf 16510099574) (lf 12819325103) (lf 12819325103)) (lf 1876163) (lf 981891931620196380)) (node (node (lf 125905692565637) (lf 9372026965513663807564) (lf 125905692565637) (lf 125905692565637)) (node (lf 120960239378634) (lf 1125991174495322120) (lf 120960239378634) (lf 120960239378634)) (lf 16846348531) (lf 9372026936926361485336)) (node (node (lf 3288719405) (lf 108862456250376) (lf 3288719405) (lf 3288719405)) (node (lf 990910679573217428) (lf 8781596013080202592270) (lf 990910679573217428) (lf 990910679573217428)) (lf 68727731871803) (lf 6862972508620426952734)))) (node (node (node (node (lf 319503) (lf 8043699237328807100446) (lf 319503) (lf 319503)) (node (lf 100617462112403) (lf 1157555955514064908) (lf 100617462112403) (lf 100617462112403)) (node (lf 16577650887) (lf 9224281845351552991252) (lf 16577650887) (lf 16577650887)) (lf 8389566525)) (node (node (lf 1220629) (lf 7600977388355065577518) (lf 1220629) (lf 1220629)) (node (lf 16711622825) (lf 1157552658589745188) (lf 16711622825) (lf 16711622825)) (node (lf 14832803997) (lf 137453047332946) (lf 14832803997) (lf 14832803997)) (lf 3440961)) (node (node (lf 981886983952621714) (lf 8043735281518988918842) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1548465) (lf 1157562556744679498) (lf 1548465) (lf 1548465)) (lf 132506789159081) (lf 7379400270195359711248)) (node (node (lf 57727649128457) (lf 9298140914424935563348) (lf 57727649128457) (lf 57727649128457)) (node (lf 131406606491847) (lf 1126010965704917000) (lf 131406606491847) (lf 131406606491847)) (lf 139104933028021) (lf 7379472334386467536924))) (node (node (node (lf 42334217707533) (lf 7379535391378320605224) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987297813) (lf 1157552657113350158) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564368537) (lf 7453232293481722200100) (lf 14564368537) (lf 14564368537)) (lf 140204578889967)) (node (node (lf 99516071190661) (lf 9298276001523035996206) (lf 99516071190661) (lf 99516071190661)) (node (lf 16845856923) (lf 1071947981584711718) (lf 16845856923) (lf 16845856923)) (lf 14967038159) (lf 3514795)) (node (node (lf 86441664369572614550798350) (lf 8855355999663247949896) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 963883583378350274) (lf 1157560360539963508) (lf 963883583378350274) (lf 963883583378350274)) (lf 69826572574799) (lf 9371864802941729341456)) (node (node (lf 1523886) (lf 9298239996915272777818) (lf 1523886) (lf 1523886)) (node (lf 16174948559) (lf 7305577264003856629774) (lf 16174948559) (lf 16174948559)) (lf 69277286588470) (lf 7822257242551085383708))) (node (node (node (lf 2080514063) (lf 8855364989270316662824) (lf 2080514063) (lf 2080514063)) (node (lf 9002857885867424645268) (lf 9932382228) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 138003542139091) (lf 127554489745446) (lf 138003542139091) (lf 138003542139091)) (lf 3482023)) (node (node (lf 14429708441) (lf 9371927873127721943092) (lf 14429708441) (lf 14429708441)) (node (lf 16980091053) (lf 1157555958064201778) (lf 16980091053) (lf 16980091053)) (lf 1826977) (lf 3473789)) (node (node (lf 1319057) (lf 9150512914241415659596) (lf 1319057) (lf 1319057)) (node (lf 49483258363979) (lf 10334978056) (lf 49483258363979) (lf 49483258363979)) (lf 7584211025) (lf 6715425574329711493144)) (node (node (lf 11879702695) (lf 141296639508488) (lf 11879702695) (lf 11879702695)) (node (lf 8929188018558074372242) (lf 9076599803072016171022) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 66528440393833) (lf 8855419025868775440412))) (node (node (node (lf 82209907429036952849072136) (lf 7600977387255553949740) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9076653869361651925158) (lf 1157522971104264218) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 115462009143366) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3359007)) (node (node (lf 972878685320454292) (lf 9298140897932261146678) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 17114325175) (lf 945864784204152902) (lf 17114325175) (lf 17114325175)) (lf 15638241445) (lf 981891933633462330)) (node (node (lf 1026919682362613892) (lf 8855392031758801862734) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1695823) (lf 945853783786012680) (lf 1695823) (lf 1695823)) (lf 16846315699) (lf 6420178592157042720796)) (node (node (lf 7583703057) (lf 141302814277640) (lf 7583703057) (lf 7583703057)) (node (lf 1098999269854716052) (lf 7305649324896429572116) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 140204713140467) (lf 8043591150937750011934)))) (node (node (node (node (lf 2751602697) (lf 9371873817837565493278) (lf 2751602697) (lf 2751602697)) (node (lf 837769598330101906) (lf 725164211931660302) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 8120901719) (lf 7305658335394219212826) (lf 8120901719) (lf 8120901719)) (lf 1153060609606779068)) (node (node (lf 46732801187861) (lf 7822347324439237607470) (lf 46732801187861) (lf 46732801187861)) (node (lf 67624193450011) (lf 801732003941990438) (lf 67624193450011) (lf 67624193450011)) (node (lf 6376087631) (lf 9002956972751445442630) (lf 6376087631) (lf 6376087631)) (lf 3547567)) (node (node (lf 85837127663781805736280076) (lf 9298122885732774887482) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105529) (lf 1157560358258262098) (lf 2105529) (lf 2105529)) (lf 1080992018976014504) (lf 8043492064049366286352)) (node (node (lf 101716168335525) (lf 9372062998708729348180) (lf 101716168335525) (lf 101716168335525)) (node (lf 8191291231262545068174) (lf 91268860657676) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139104664330421) (lf 8043564128240474112028))) (node (node (node (lf 112709673787525) (lf 9297996775047603634216) (lf 112709673787525) (lf 112709673787525)) (node (lf 99517816152213) (lf 1107974028549603342) (lf 99517816152213) (lf 99517816152213)) (node (lf 1794139) (lf 108862657576996) (lf 1794139) (lf 1794139)) (lf 9445881518900173848766)) (node (node (lf 117110136348821) (lf 8043618184630142189620) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107771) (lf 1107976778603741222) (lf 8389107771) (lf 8389107771)) (lf 14966972575) (lf 3506545)) (node (node (lf 14966579355) (lf 8855365006862502707272) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 9395339272) (lf 1646665) (lf 1646665)) (lf 69276749652046) (lf 9372026932528314974224)) (node (node (lf 11068316686594672459788) (lf 9372081016405773746266) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027432081) (lf 7305649321597894688782) (lf 14027432081) (lf 14027432081)) (lf 140204444672215) (lf 9150422815860589019164))) (node (node (node (lf 113811198713999) (lf 8855419032465845207080) (lf 113811198713999) (lf 113811198713999)) (node (lf 65424633258023) (lf 1157533965818052628) (lf 65424633258023) (lf 65424633258023)) (node (lf 122610245066955) (lf 137450094542886) (lf 122610245066955) (lf 122610245066955)) (lf 3440913)) (node (node (lf 14429905043) (lf 9372062981116543303732) (lf 14429905043) (lf 14429905043)) (node (lf 8523341883) (lf 17248600134) (lf 8523341883) (lf 8523341883)) (lf 1810593) (lf 3383707)) (node (node (lf 3490021413) (lf 9298113888429124780108) (lf 3490021413) (lf 3490021413)) (node (lf 120410416455883) (lf 1044925280483049480) (lf 120410416455883) (lf 120410416455883)) (lf 1153054011731804336) (lf 7379535382582227583000)) (node (node (lf 12819226791) (lf 141297176444936) (lf 12819226791) (lf 12819226791)) (node (lf 64327403610195) (lf 115458251046926) (lf 64327403610195) (lf 64327403610195)) (lf 113643749955258445145505848) (lf 9298239962830412316700))) (node (node (node (lf 936845490254913678) (lf 7896134299634698403884) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 8120639541) (lf 1157536165243994138) (lf 8120639541) (lf 8120639541)) (node (lf 6241869901) (lf 135253218738246) (lf 6241869901) (lf 6241869901)) (lf 3522847)) (node (node (lf 50031738724379) (lf 9372062982216054931510) (lf 50031738724379) (lf 50031738724379)) (node (lf 516157) (lf 1157555959406379078) (lf 516157) (lf 516157)) (lf 66528037642313) (lf 1135020368882270286)) (node (node (lf 3691323431) (lf 9298122896727891165262) (lf 3691323431) (lf 3691323431)) (node (lf 43435743043599) (lf 1107983372787269640) (lf 43435743043599) (lf 43435743043599)) (lf 68727597867093) (lf 7379409283991684235292)) (node (node (lf 16174686383) (lf 141303753916424) (lf 16174686383) (lf 16174686383)) (node (lf 65426781003847) (lf 108861583835156) (lf 65426781003847) (lf 65426781003847)) (lf 138005018534075) (lf 7379535385880762466334))))))
set_option maxRecDepth 524288 in
private def p24983 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x68436ac9fd00262af205fc5b1078d02ee327864b12e619344ba831f063615f42c0857f118e258412b8097017e02ec3e6876902961224164812108560a1407886bb8ce61b5433446a18cae1aea2d4c6bd0d4116962d484ed0b491d7604e809b0f551c96005800681570c8c18f81a880831944326864b120223ec673864b0ca223ec326890100823582054c09707ed0106325864f11fe02a43ae8285029a02ac47384270ca223ec3d8883500821c940fb8d6b1abd20d627384dd06e91ec632580a90eba02ac473802b1ab21c92054cd6301511bd604780068153192c47784dd09ce192c32689010ca223ec05588e70a4a23a41ba80310c9e23fc27f86f5063e0c6c29388710082011c02487250f6235b4141828504fe20d43ae88bd02c2001c054808d04a135be328864f09ea146a055c64b0ca223ec3268901015635826b4c40f01cd1ff60048006815f022c00340ab8c96193c47f865111f6193448086f509ce138c26e85271ad221c46ac872506ea0d4c0188047009213f43d88d6d11de02ac3fe857d0b020fdc05788bc8157192c32788ff0dea138c192831f08561d7405580f68ffb193432589010592122432888fb076207dc0a7864f11fe190419287fc9adb193432589010592122432888fb076207dc0a7864f11fe1904192857f08461ff62f086c50d8e194c32a86730cbe1ac408f8075099a03e409880551a721ff26b5c65f0caa19ac0774d698c96193c47f86f509c60c9418f828504fe1d7445e8d6781ee359605b8cd69abf00c40208725029e357a6b1c64b0dea138c192831f01ee02e4055c0ab000d358629288e89abf0ec403c4d5d88a62c326adc6d50da5356627383250646010404043e587ca1aa43624d578c9e194428e4a4f8036293a6aac56b09e519c632d86709aa701246a74d51825202440034d4f89ba0c9418d812d010a04aa6a6c31b0626032c15c4d458aea35126a5c577056a02441134d4996160df45994cbf89f215b465f4d4789ce138c1a94d458c9a192c300846d0195350e2078d3c9a83024c0034d3f846e057a694c20102c234a2170c41f0c8e09ec17085b10616177c68e86969a7b0ca419e4d3b87760d3a69cc31309aa0512083c107000d34de26686310dba1ab269ac153059e0bb41934d338ad213ca698c43507e1159632883c10ac928365068a0f064d293632885649497293452583269a5f1a541854d2d8aaa1502695c3d507ae15d423b4d298316069268dcd1b0615349e0b081aa9a4b159c2e64d238652001a690c4f1000d347e32d86b89a3b195436346b5899a19cc36a86ae8d531b5435446598cb21ad42664d1b8d261b7636f86dc9a3310e42f24d1795222a3c1934d158a32179a345c6c90d15344e2b784f29a23058416982529a1f0b4c1008326949f293c52883269a1b09140cf81769a1715dc2794d0986560d92348c6df0d21341e15981b6866f0ca419b46358c8618d2682c64509120c2c09086951a071b543394d018c92157418586bb0d7a1a6267fc4f909e533f636f86aa8d4b1b7c3524cfb849e05e244ec6510c9a192c45c88b50a4a227241ec4dd09aa025404884749077139c1928323008201f241bc6510c9e20f441b84ff107532e62b88cb899cb0ddc1ae40cb819632ee326864b19c9032e06586510c9e19343258cbb0ade180465c854f0b9610fc1fc81e9079633de00b8a349977032c0bd86510c9a192c18f831304ee32ec276854d0a9e18040f484d506260c940a280cb09ba0e7c67b8472873f139c26a8469011e0e7c67cc40f01d532ee06586510c9632ec2a64cf586fe0d7265dccbb01961944326864b19ea181414d854f03d2331c00b8a4099eb032c67a839519ef0e3c6644cf589ba1354678847299e7003400348f98ca2193c281850511f133c61968cef8aea13ca675c6510c96153265dc0cb0ca2192c2a781e9002e289a065c64d0c9632ec302860109da15a42b785750aee2b1c26e84e307da0c6c14d832519d6331c6618a6b010608446628229153a032c006812b19db071c0bc4ceb966e097c1098ad894ef2b3c2278a7699d3084c56d4ce78a4e21c2668c0e901d6020c07b4cbb8c9a192c6688cbb09da180c1598ac69977334426e84d5197611cc19584f30aee2b1a672c5770566180a057c0af000d338e08c81028183030466b4ce187f20f2a66fc3ff079533760068cd699b716041084cd38b0a0f22668ccbb19a615a42b785ff19a2004c4fa4cd98ca2193c32588ff11f214dc4764cd189ba1354239843f19a22cdc0bd831306560c8c0db81ed07960fe41ff8b0307220cf2668ccd902f6082c189831f04ee10fc327864d041e33441e44cd984be2bc266bc083000d334e327864d0c96180c14d821304b2097c2e68af0997710fc0bd864d0c960c7c189832d0aea11a4301829b056632e413b8ac71976334c66ac01b15e9334e1ae8cc7165e0df45834cd18b06161447e4ccf813a29a2065c00d019533361b5835a9997138c26e800d07ed029608c80a49993005c00d8a2e998f097c1094cc584620842661c233042133062d88990997f193c32682410b4532f6327864b081a172a65dc4e3064a0c7c047840f07ae039c00380b901ed32e6327864b196f10442e54cb5811a001a659ca85161e113c58d4cb1881e0f6a657c5290a5626da656c6510c96078c2a74cab89ce138c654c3350699) (q (ReplayFast.packedGroup 6 0x3b452a8a1d13be19ac12e80710caa361e34b830a9aef1944325870b10d2001c18d8009063e002c12888db014e1dbc04c87e10086011405f48698c96193c32889c310d216c406e89ac90d3022c369475d95b61944325831f0636002c0048251153a29ac11788da8da7065c0bd864b0c9e19444e180a70ede0a14215864d138a190426e832506360c4c041875d025215f43f085dd09120b2436186c50cba194c34686d304ca186416c85e9057224ba0cbc6510c961c2c32789c31b0e001c046808b032e20bc06d80dd008226b42e885b115122b0456d80cb1a9a2cf4150892e832f19343258651138a0c6c6c3870b000e022c26e8325010604a43f082c9014e1dbc3ae857d011a193c4e18285085605343208323063e0c4c6c586530cd21a5436280ef0bc2177427e85ab035209dc4348041032e35da6c5c64d0c9619444e2831b1b0e1c2c003808b09ba0c9404181290fc20b2424480a70ede1d742be808f029a00c432084d50ce61b4c08f861901fa17a423a89b8817f02fc05d475d8c9a192c32889c50c9e270c27184dd064a0c7c18d8083011a023c045825507e204a446d899b0eba16045344d89863e0c6c129808704ad361e3258651014e1dbc32689c50c9e270c27184dd06460c7c18d800b0012069437d8d470a3a13d43e6c3f704ae1a3e4cd87cd11b5034e328864b0a9d03460a680f100f2033e33586c90cbd029e6c386510c9619344e2864f1386190406780a701a60344046808b105e1f844d680410ba2107c2d8827b05c62a2456d80fb19b624bc2ee8d4d0d9e099432d868e9b0f3604328864b1b0b1c2c0034d838dbe1a326c0c4e3064a0c7c00480f6814f1374192831b014e022c09446b58d6a047a6bfc6cd1afb1adc33749738a0625ca6bdc6510c9607ac2a74d79810a001a6bbc2e3061535d616481209a5302241eb484b8ca2192c42584ff1a51212e328864b1096252a693c323063e349a6b9cd710d59198633586c90d61195e32b86609ae31b7c33b4d6f95be2b9c1a089ec927b193c32585670b96093e1fc83c6816f193c32580b68487193c325831f062609dc2b380b7882e172a017c02f0486138c273834f017627b456f8ae7068202da121c4e309ce0d3c6b740b78ca2193432589510a4a252a017c0bb0c9e193418f8313065200bc27a80b70486093c2d1856715e235c417082770f622a92127c0bb0652093a05fc6510c9a192c05f893d1389093e1278d719ac635b6191831b1ad7073c05f89609ac7002466b4243958e02de327864d0ada090c2d1402f865202ec01780831ac602dc0034d638c9e19342d28d618172001a694c50510d1333e27c8176939333cc0d5402f86520c8c18f802f19ba06aa017c4e709c60d4c327864d0c961bec29289c712a21dc443784ff005d212e280884a92e700b44fb496f8c9e193432589c70b6226ca4b0c64d0c9619444e283230636073c49ec529111902fe328864b017d1bee328864f0a46192c4e1876f10d2252c282802f805e27da05fc5250a56222205dc64b0df602ec0038083017d22f6328864f10fb139c2718769869e146a05fc8bd0ed213d4328864f0a3a02ec05f864b0ca225bc32689750a4e21f437d8007117a1da427a831b0646357c32784e709ba0c9418f893d0ada02442d18129042e013403f81a503c234a249ec8bd0ed213d405f88ff86360c7c12888fa918f0c6c189818301160ae40db47698ed2192c05d86fb19691f362c08cce8f5709d42e847698c9e192c4b9864d12ea02fc18f831b04a6231c2c08a9b15b208bc53480bb0df6335a39bc4f50a3902ee05f864b0c9a25d4328896f06460c6c3d587cd117a13f405f864f0c9625cc32689750ca225bc32084e3064a0c7c01880090176272407b85270ed221f42158285007a178439b86cf03ee0ec403c88518cb619923e6c64b0c9a25d4328896f1abe23fc327864b12e60c9418f84e31abe002407b8769117a2584428864d12ea19444b7802b127a1444293887d00861f346b088c711f6160404c8a689ac30c6c05f864b0df60c7c12882570ada13ca6afc323017e192c32689750ca225bc18d87aa92c302fc325864d12ea19444b78323063625843d5c1cf0f552586325864d12ea19444b784e3064a0c7c00480f70ed200a447fc737007a1eaa45ec0bf0c9e192c4b9865112de0c8c18d88bd039e2584428850111fe351c01e893d13ee00b439b48ff8c9623fc37d800699cf063c55a48ff811a020c327864b12e619444b7896110a2140456a80bf152e0c7c18d8a6304a223fa4b0c0bf121b0c8c18f81aa91ff08bc46340bf8c9619344ba865112de1eac0e380be91f7193c32684e309ba168c2d2856b07dd23be04a800691cf02bc09440bf91ce02fa474c55514cd239e327864b12e619444b784ff127a13f46a348bd8c9619444b7864d0f5625d244ec4e7064a0c8c04048718c060adc06540bf95ce13dc32786510a3a192c05f88c70c9a25d4328896f02c21eae293887c85c313dc328864f0342147205fc64f0c9619341148ae709ee19444b784e7064a0c8c18f83130f5632fc2d185670ad614740d0808104ee1cdc020814f03ee08a4326864f0b4a0f74325865112de25d4293887d058625cc05f820d121a06b444e82e1078e2b8a05fc3dd15b602fc56947b184be01023d5c64f0c9625cc32689750b022b9c27b86510a3a) (ReplayFast.packedGroup 6 0x1c2e20780e484bb159c49e83dd0b41090e0428cf28213090c194832306360424042825c8da30534142842b01da35fc2f046778ace13ca084c6d104860ca408480af02d705ac47d4673827607b2121c32906360c4c1218673057215b433b867f906a02fa339c8350ad20ca433b80be8487137418d832502560ca4326864b0d8a19fc12186730caa2a2c38587e50fba17bc3e146558caa1f743e181010f2119ce27384dd064a34e433983708e170ca4362867f048606dc0da806f0c96139c26e832506460c6c1898373039e3424339838f1a7207b417086fb0cab195440880fd12511bee54285551505090e26e831b064a04ac037864d0c9602ec1b1870b0a4a1bec121470b80de193432585250fc91bee4df80ff12691b46191831b09f2073a362c64d0c9615a4301467f89ba135423a856b0cfe06d234ac32909e51a1e50a8a830232298a33fc3290cef33fc084467386520e441b246698652023c2b58cb08cb7196c33f465d80de193c32589330a02210232ac0ff01f620aa329c55500dd0426191831b039d029e55a8b2704be2b52037c109017e1374053831b064a192c328806f0fc204b46a7870b0646097667981ce848729fc1b58a06832f0f341f7406f80de0426053883480df01bc0538323063635ac05d407d81160ae2038c08b08e901be328864b00de194c084899b09ce19cc271807d032e01c41a941978c961944192831f09c6025c07b876f0132236c2738323014e020439f894b0df6065c0b08033111101f6325865109ce0c8c19280a701021cfc32689c50912052c26e807c8213192c32884e706460c9405380810e7e19cc32689c50912052c26e810900fb01f46ba41098ca2192c2718325063e025c04d8108832f192c32884e706460c9405380810e7e19344e282c90912052c271831f0242275c04b802b021303dc3b7407185c2192c32884e706460c9405380810e7e01bc32986730c9a2714164848909c613741a7807100fb00d41ba8d5e80e3052c27184dd064a0c7c090809701ee0fbc1fb808f081e32fc12180e680df192c328814b014e193c4e1864109ce138c26e8325064619a4362806f0ede10ac14280ef01da025c04d808113361cfc015894b06a60fdc2be84fd0bc101be325865100de236c3858d6509c60c9418f80f680df1a5433c86690c9a192c32889c50592052c053864f138619042738325064609fc084876f032e130c20f89ad01ae0364417804105c60c2c09c805500fa1cfc03886510c960c0c037813901ae20ba038c64b0ca2193c4e18197083e26b4261866902121dbc13f86950cf219344e282c90296029c32080d701b220bc02082e3061604e403889d6832f192c3278651138609fc32689c50b02190436285e10cd204243b784e3064a0c7c07b84fd0c96193c32889c30e160c8c18f80831a8e2724425410984fe052c215809901d9029e326864b0ca2271432789c30062029c3b7814d08560a140cb88db0eba1954325865104ba20bc053876f029a1c2c26e832506361a1c09480f9020e1f34003892f0da2042416e865d137219dc25181348f9b19343258651138a193c4e1819711b6160416186550e1619040838007125e04244dc84810bde186239bc14d091202646ba46bd9506175c54441bf8c9e192c13785730b99065e0cb808d0c96194432a8d84832f065c328864f063e0c6c0df87cd05c21cdc12946838d7a1a0a3e6c1bf1a8e029c37d41bf837e1a1e32a864b0ca21c2c66b41bf8caa192c328825d032e029c27384dd064a0c8c18f831b04a205640b08889037e062c071808b0252012c0f0807e858f193c3258d2483df15ac2d041bf8c9a192c32889c5058e097441781970c9e270c053876f050a05340188641030622d417381ef06161a543298687037d1b1e364866a8cab192c32880a70ede0c8c18f831b001600243e68d77035613d447d82510c96193c32889c3014e1dbc00580090f9a15f4142842b0c820c8c18f8d77035613f42f086c70caa1a5c361865d0d1a13d447d825d105e065c0bd820b1af2010417182608f9b19343258651138a193c4e184e309ba0c7c18d87cc84bb1944325870b04ba023400380090c961944385825d011a001c00580a70ede19344e2864f1386138c26e831f06361f34434825d0ada32fc2be864b0c9e19444e180a70ede0a14215864d0c82138c26e8323063e00046bb81ab09fa13d42f085a1117a1b1c1f786550d2e35a46bcc1970c96193c32889c3014e1dbc142814d0c9a27143208215030624bc45a82bf05b60c2c0f881ef0e7e00f44444d77814e194432786fb0e6e351a434c25d0ada32fc053864f0c9a0c8c18f88690b45097605386510c9619344e2870b0c9e270c191831f0636097406d80070016002412888db0b021b4c47d886989ea351c0d586fa8da72a6c534822f15b11a3e0048d7884bb192c32880a70ede1c2c327804104ba16ac2e685670ae21a3c0048007010a1b4a347c64d0c9619444e2864f1386138c26e831f063609541f8868e84bb0104325864f0ca2270c053876f050a10ac0a680310c9a271438584dd064a0c7c18d8869000e002c004825111b60974094875d8fc2122404c8d750d7603b212ec64d0c9619444e2831b0e1621a40038009063e002c12888db05861d7432789c3014e1dbc142842b029a19042738325064604ec03f873f1aee))) (q (ReplayFast.packedGroup 6 0x2112436c64f0c96212c43648a38c4a150a44ac6510c9e229445184ff112922d64c0853912f522c609d806a814f0c7c1898277014e0102446c9a50bda269a444c9c110ce14144a448778c9a010447185eb11c921be2f885ef005d21a642089890bda261a420c64d0c96244448a85eb122520ce32680bb121617ac484482b80362b123f2c01b16151f8666a8aac8ee321cc2f688848edf14f429d806e8e872a142298b328e1b005c55646ab80b601743f846a380de14ec458468d88a60d6a33ac96912ce149c43c466f8176194432689550cd714dc43b852712b119860a5809b050203c22c7c58f0b3613ca05ec0bd05aa04722aec4b50c7d0eee1dd848d09d51006324855c868f193414985970bc504760a9812c819b15cc04a83da818f033400080c681ab13346b98138817f08c411b8bfc808b0a1421584cd0cc203b2017c02f0c9a192c32789c7064a139c27184dd06460c6c08e80810e86053c05f8771050a10ac02286c90cd603b404b83f7025a035205fc4e709c6192c3268323064a04740408743005e193c4e3870d09ba0c7c07b8d650106238400380b101721f944d08583143200d41ba8974808b192c32684e706460c9408e80810e8601bc1d881f7029e011402a84dd0cbe01dc37a802910de0dd44ba80bf1ada058c415411d8ede193432583470e1a10043f2811d000d1006017831f0636192c32684e309ba0fdc4d0864f138e10042c188e104aa0c941a3870d1aa11006325864d064a0c7c27180f70ee200bc26e83f713420d1c386831b14d2026c47387e4868f002c00487e084c315bc301411d805e1934325870d09c6137418f831b07ee268408e809f11c232d412a411d805e1934325864f138e0c7c18d8a69023a26842c188e1011a095208ec02f09c6137404783f081af07840db40d59342026c3f2404594561a8c326864b0e1a193c19284e709aa0c8c189807f0e861f8408e8045028a035c06a89010ba225bc4ff806d0d1e286a022c6a3008a1f8419280830c961934273832300fe1d0c38684dd062620cc02c805b1172264c13081ed071e0dbc4ba87fd12c10986326864b10660d1c02284e706460c9403f874300b6264c19a86a30fc20c7c08e808301d600bc386831b04da094c4708d610d461f8419280830c961934273832300fe1d0c017864f138e1c344d0858313da01b43fe8a18823b1a8c18f83230c9619343b884e7064a01fc3a1840113da00a443781a502f600bc18d84dd09c60fb4434825304163624036864f138e10ac14287e1012e053c26a831304da03b448080e30cce19ac0a286df0d9203e4346867504c20bfc16c811d126a04143f244018c9a192c32789c70ee210ac14286a3008a21043f0809700de139c191832500fe1d0c1d881f7029e13f4197864109aa0c4c1e28089081e350c07689b301ca199c33781450dbe1adc35586bf0802157424e8535137e11ac1d148698c96193447087710d4621043f0809709fa193c4e386411342160c36847e1805e1934325832509c6137418f831b04ae03dc3f083f711c21dc4534809d13412106326864b0c9e271c03788410a0221bc351890c90831a8c326864b06460c7c54b89f703562104673886e90831a8c4208323063e09b40d58188908300bc5928a970c9a192c18f831b04a62b5411888e0868f27b4326864b12a20c94273832300fe1d0c03683470ede283a351c64d0c961c3466e86a2905f28f451b85d7148120ae018864d0c961c3427384dd105e0dd43f2803512e91d76141819a8d471934325832509ce0c8c351807f0e851a8e3ae800b0d4629723eec57119791a8e326864b00620d1c4a88325063e138c07b8771005e137442086a2868f192c3268325063e138c07b87710c9e271c1a3806e8ebb192c3268325063e138c07b8771005e137418d812d0cca1a8e3f2809b0fb90116017864d0c961c3419284e709c61374191831f063601fc3a180450d461d7407b812d0ee21f94332809b0132268447083f111de09523aec75d0d470114351800d09ce193432584dd06ea25844ba46a3808a192c32684e706460c9403f874309ba0c6c096882b0fc9199650289df00da2872022c64d0c961c346b1864d0c9601143f284e706460c9403f882b0e850d1e21583b103ee053c27f802b00f20d1c332869f0d4520ae325864d064a0c7c27180f70ee200bc27384dd069e0fdc4a889a10056026c4ef40458c9a192c3868869000e0114021882b111921a604180010c961934192870d09ba0c6c4734841805e1934325870d064a138c26e831f0636025c07b81290ee2001c04980911a6209544d0809d11c120be6a780069057192c32689750a5201ba3f0c02f0c9a192c32789c709c6137418f831b04ae0fdc470858313411f761fb89a08cc71adc33146f583ee0ec403a402f8fba13f43f0802f0afa1934325864f138e190419284e709c61374191831f063603dc3b8882b0da223ec1a781091aae1bd4000800b04a206942b6826d0b42039c20783ee8deb192c32687710e1a0c9427184dd063602bc09487e50136268437a83ee9057193c3ee87e10ca2146a408c16104a11f8627a87dd8c9a192c32789c700de139c2718ae709fe0d4c4a847cd9ac620d2017c76f005d1f0e2b3879189ea13ca3b7c0090ebb1934325870d19ad1cfe27c8cfa8cff0784035402f906a00ba084c1090cfd) (q (ReplayFast.packedGroup 6 0x269c0db81b503c20e941b2883d04da0624693821e934f216427384dd09aa0ac410d84751a120e944d1c1e1031521c627184d5083217a419284dd08e209b4046818b01d6039c0f08d390562045411380b11a41217627184d508321be4191831f156a2b044d4862510e221742eb81a7197e2af24a0c85915d1247619584f290e317a4327864d0c96137426a89af136217b42f5891d13461c0e15884748df3193432586f909da1c0c00d88711615210654b80ca8e071be4276864f0c96006c38185cd0b9609641fc8841159632e457c8849842621bc1e548418c9e1be4276864b00362504381c8590bd21c0a3f2c85910ad1be637c884106562124279856f0fc9212637c8841065613cc2b389a710b2006c57e8b03197a0d841b388490c1a14b265ec85915fe0ddc12181b703a221242a0424395960a6c6a68211198a08cc549824314bd24560038065122a29fe07185c701c9210642086f900362c2c0658869856e0982339c3230626022c33942618c9a192c130484180362bd437c8cb915f2113457e885909ba13542f48471108221244a5484180362bd437c8cb915f2113442c8afd09ba13542f484710ca20a6c42489210e0a19dc581470189ba13542f4847109ce21641ce86ff12f20df45678a3111c2137426a85e908e2192c4a88a7f12960a8429b89288dff210443788688dfb193432586fd0dfe17ac38049a78df22416327864b134d21a6326864b10d1029e0378555014d1be642c817b0df2351419684f30af224124decad704be2cba381caff160e2bf458588490c4a01ba37cc85902f6139c27189bd069a1c0c37c8cbd09c6139c1a6817b0e0633040db4cbd82f60c4c18f827709c6135420c832319f51be60bd80cb0df11c0e002832b10b2137426a8323062632ec23886f9056219ce08b8673036d1be626e84d5065611c432586f915fe2c1c585862512a21c1a37cc4dd09aa0cac23884e7073a138c20c882b12a21be437e83310e0526f627184d5083221640bd8323063e0c4c65e89bd04ee339c0db8cfb91ca07b2673c17b10b2032c48249bd89e62164327864b09ba135465d856d137a32f427184d5083205ec42c8323062602440db81ed19ab04ec08780e50162001a096c091025932f665e8cc182f621646a682b7120b006c4824cbd89e62164327864b09ba135465d82b10ada26f623a801b15fe2c1c57e8b0b14fa2be458186250bae11444de4cb186562a025fec01914452a5e326864b056e25fc3024a8189e624fe27b893e943b193c32684dd09aa032c6a6847500362c2c5658a7d16062be450cc2a108a2249466d8926942b10fc1e54a0599722a845588a73156a193c27384e309ba135418d831305722b1423a82a108a2252c49284ff069a240a49fc6510c9e139c2718323063e069449f49c9939229024d3c573128309c42e6493f869e148a42cccad0c9619442a781e910b2005c4d3481f82c6001a39dc81f00b21cea476c64f0c9623b4660804091db16b42d988ec920f0c94273832300fd21262aa8afe8e632224425864f0c9a1cc448385010bda212240ac5d70b711cc640a805b0e612116328884512821414280893e92831944327898b0a0625024fbc46b06c9277e27384dd038e0dd24ebc64d0c9622a623486008173001c05c80e4914b193c32588a90b5a22924e4c0171581271e19284d50626022c0a2497f88de032a369c5810da5243e328864f0c9a192c487897b130225f44bf88530a0217b459548eb91d626024c9c993165d271627384e3069926ce45089b316652116328864f1089270e02a8313064607b426a84e7074a138c20c890511e60e0c45049bf88de1802483c64f120e20da4cdcb0b13362cf24d4c9a9158121fe328864d12f625fc293887e934b2bf459383ff16312186327886092f326944bc8afe90c3217c423c86109fe211a4d9c64d0c96137426a898112fe247c2f684750562243a4d6c32509c60c7c07b80e493532aa41ff8ab0934f006455449a587020e0c57a49a18c1a2c0a4cdc3ff16410dfe26a84e700aa0e945998aff161e264c1bf891e93272bfc1ff8b1a92f30dfc5874975965e2bfc66f8b1a92df04ec4b0c0e5122a018a4aac03d039d25464a88d5d15012546228844d14fd2196327864b00de26f42808864929f137426a8477012611c247bc8e7148921de43b886f0c9a010443b85ed11ed252e328864d00de26dc2f68922924318342f9491f8c9a192c4bf89810bd625e2446c64d0c96223443789210bd6247a49ec44f12f124d631285f49267149405d492f88a60d72446c64d0c96223448c492b8536084a48acd81113902c66c0832509ba0c6c058485f8ca2193c4a289b50a0a217a483c501120d23ce189831f04ee19345998ab9165e2b5c58d825f07fe010447989138bd60f2a485c0f704860692482c313063e09dc57f8b0b160e2aa43d88aca916b14e44c548a18ca2192c45a88a091d723ac2d7897c91e3194432789a90b5e23c2480c3ef0b4123be13680ea9113212c328864f10da17b441b892b0a0a2412436c6510c9e1934444484b8c9e192c037884b10da140c4a748e786260c7c13b8a391446290451387b18c4a1ec2472c08b027603aa42ec64f0c9601bc4d8850110b92386045812d8276045a058c0b10259236e2d782129173096410948599992288a42bc01b1571211642b885909fe) (ReplayFast.packedGroup 6 0x2ac19580c1120a1be45028ac515422ac409d808b000e21141fc884914fe02c442aca1502212126327864b0b9a096442448458116193c32585d119aa1b1612c892a8157030405583d384ea268a055c4dd09aa11c42738859073a1be4328864f15722ad45628ab1155a11341be8983130a140405588548183193432580c1108a0f4c2ba88a887a7211436280c107a61be418d8313158a32f415c81b703c221fa422c8a513022164060832b116a0d9421f88a515fa2114429c383146a337c520484590b222d4452885315fa13542718419123e139c271835110892296060832b116a0d9427184d508321b141e986f91252214c45289910bfe13ca494c895158922d6060832b0d8a138c26a841909ce21641d28853112a07840db88b50bfe0d8c4d181b3030e0c8c18f892901b6356403148b590b2030426a84e7074a214c0f0832b0366061c191831f12ea13ca44ac1e1036e0c6c18989610571214e37c882f802a2792362c0c106560f4c37c8cbb158a250c37c83d319762b1442c8b3309ce13544b783a5148a0e0c42940c187a61be442c84e709aa0e7447580c10d8a20bc444c0150032276a422c7310ca2193c42288890306228444a85ad116921fe00c8a44905f0cb418d8313134e229415c8575132213ca362c9c50df20f4c47584e710b213541ce864d0c96138c20c885d1076214c43f82b70d8a18140db843f105e1cc41ae8b12905f138c26a841909ce060c41789a506a22112417c64f12fa0064417487f87a6216437c88eb138a217441d887f163e2c4c544897b889e0d7243fc3d309ce216426a839d0df223ac4e280c110ba20ec429864b0c9a137423986050536138c20c873104b221fc1ff893d84262b4a43fc8a1035a21fa429c4e309aa1064328864f167a2cac4cd873112fa22844bd85010306214a42ec4e710b213541ce864d0c960c9426e832303c2268c0358067134e036c239890f0c0206cc278885c921f139c26a839d162e352449e40c18df20f4c4758cbb01820f4c65d8b3d138a1be447584e710b213541ce84e308322a1441d899b136624f439881830562243a49ec4d509ba11cc2718419162e2c844cd893d15152a1627184d50832139c42c839d03c2341c58b899b1a9226ca4e2c6f907a623ac42c864d0c962ccc58788ed065a15d42798601087e264467a8a3893230c8c18f81e10366061c4bac165035523b642c8afd09ce216426a839d134e32cc4ba48eb89ce216426a839d0c9a192c271831f06262ae45608aad158a0df465d82770e6210642ba87438c021cee21f835c8e6323b4327864b11d50f4e42c84e709aa0c8c18d83130bd21cec19683d30e621d0c4c88cbd057206dc0da81e1074a0d8404789df106f20dc003499187a61d0c39d832d12870c8c18f8579012a13cc1368007031205a40d548898c9e192c037899109fe250a3a1c6f9156a194c560473187a61cec19686f910b2139c26a839d0e86222439888a583c2268c03580db1149222644486f907a6139c42c84d5073a1d0c2f4831b06260ae44d3873190761cc44c0c019146d1cc6660864f0c96139c271873091131be439d83d309ce216426a839d0e8617a4060c579012a030241dc97906fa28c23a1c64f0c96139c2718ab515822ab4312837d0e6301bc4c884ff069a250a1e9c73b065a17a437c885909ce1354191831b06262ae44c08743197a0ae40db81b503c20e941b283610e620f441e984f3000e05bc41bc047039d1cc637c885915721cec59189810e8617a418d8313197a0ae40db81e1036a0cb426a84e7074a0d8441d8325028a28e456b8a850542023c0758183138a20dc44488450a061cc265ec32d10b2139c26a8323063e024c4fb83a503c206cc0c38929800e058c0d5474390b22b5c59785e90c9e192c26e84d506360c4c5878cbd08ee0ae45428743054224a446d8924997b216427384d5073a269c57e498190b21be455c8afd12df09b44d140c1818226c2452c32509ce0c8c0f08067035e2176003884b807a0202060c0950af20cb419284e309ba135418f8313056211dc1ec826d1346088c0a280c101ee038a39dc96f10ba216427384d5197e26044d2873b036e07841d289c5123e18941ff884b146a060c1c188ec8e7721744b78cbf1302269465e832b09c6135420c85e910b2139c18d83130572258404583a506ca241c4e2810d01d6247c325862507fe212c51a818307061cec452498190ba25bc65f8cbd09c6135420c885909ce339c0db81e1074a3304325806f13020e0c2aa8a3699cf0cac27184d5083217a442c84e706360c4c14d82b912c20e941b2843f0bea3306312891e92c307844d18187118e04ec4b08006997f1be45608625014d32f64b7885d09c6135420c85e90df2216427384dd06360c4c1ce8471132622344d287010572269c48f86538c4a194a48fc01914812236273885909aa0e742f4831b0626247c446897906fa0ae451889a783c222c24c9c4dd09aa17a423884e3083226a4556837d123d25be42e84e309aa10642f486f910b22ae458d8993134e25bc0db81e115fb006451c496f8656216427384d506360c4c15c83cb011610fc0038d09074a07844b749a796362c3c4a0c44d0795217627184d508320c9418f894110ba21c419589a704da02340738d67044526c61368226934f250442e8871065613542f4885909ce)))) (q (q (ReplayFast.packedGroup 6 0x18721b2c33f0a0d06660cc830b0d2e0d3e3648680867b182c30343258616133468f869c84c31a4c185424386161a7c34e412d82760192086c32907360cf2055c3a709a60e82036c06d19722b7c08680ab00da0cb42ba84f309ee192c326860108d2139c42c84d5073a35142f488eb011e2224191831b03c2001c0d9895500cd04360558859025a2bfc5858b070c4a00bc08688bc825b22241a7806d065a023c00389a303c2211407084f0821b13d44d04103937a2ae2058c6df0d1101b6055864f0c9a192c26e84d500da02c42b782610c02173415b847304ea32c2058c06d197602ac42c832509ce138c26a8313083202c40868af91596090c195837f074a0d9421f846f14fa05141e4810305361a8c096437f80da02c40868cbb1596268c36280d6848701b4058810d10b22c1c65d8acb09c6135420c85e909ce0e7442e86f9145d043642c84e709aa043419582430ce60e941b2843f10a601b433980ab016232ec1bf8259115224ac351c6510c9e19343258603036e13b40c1851c86ff19cc26a84e710b20e94271841906fd19ce0368cbb015602c44d180d704b20a6c339843f19d2337c49e46738c9a192c30084ed1179090e42c801513f1043605580b109c6135420c806d0bd22164328864f0c9a192c27384dd073a2174086883b048611cc15b8603036e13b428e818306ff1cc448f424390b202c403685e919762174086883b09ce13541ce80ab09c61064328864f0c9a192c19283130c0a180414d82b709da051428e812d04b2060c450893d07fe33a2096c32509c60c7c668410d91da02c627184d5083201b465d885909ce0c7c189827701622bfc5658b071552097c0658041152e0e743988cd90a6e16b447840b180da32ec189831f04ee138c26a841910b2139c058832b021a0e941b2897f15722b0451183830e6104360368cbb06260c7c13b84e309aa106447280cb105d02c603685e9003623aa036c0ab10b2194432684e709aa0c7c18d806d15fe2c2c0588905159604341708a93048604b41d2832b0f862c0c12982310c1a00bc46c8537119104b60368243145e2be4058890515962c2c42c8aff0156193c32684e709ba13541ce8af508e2113409689790dfe26144c3829b19b61f0c5814243821a0f4c058410d80da2aa4664806d10b22be405889051552043419580ab0f862c0c1218a1d0ce6022c21f8ce119a90436058890500da2c2c57c885909ce137426a839d15ea11c4226885915fe2c2c086812d8ca2192c37e87070a6e1c12086c85915fe2aa456580ab0f862c0c12186ff0ce6252c53e8537054217d2058c85909ce138c26e84d508320d3c058832b108a0e9408640b1869e01b4585885915fe2c1c3128af90c96139c26e84d5073a2bd423880b1089a28bc4c481e10d4501b605586510c9e192c036812d04ea1734276887c825b20ac096832b10b2139c26a837f074a0d8405586510c9e138c65884ed1a76146a1bfc12d065601b405586510c9e0c942718323063e0dfc045813b150213b453f890b0a3913c619284e7064606cc425806286ff01b4482812d01560cac3e1864f0c9a137426a831b062611d415c801b15622a8455e8a1914e504b6415885906260c8c09681ed09ba135423884e7073a01b448280ab0ca2193c18f831b10ae06dc41d82b90dfa022c1bf81b309da147440f81a4825b20ac036890509ce216426a839d0156194432784e306360c4c42b8701057204b41bf84ef0ed10dfe54080aa825b04ec04584f1122901b642c84e709c6137426a8419025a0e9438187ab00da0cac086c36106ca11d427384dd0116001c1ba80471b0206d408680e480db21fc42c837f1076137426a847109ce0e94271841906360c4c44686ff0dfa1cec14d82b90116001c036825919d2139c26e8625005e01bc292836f017501b6483873101ce2c7c5208d81089a27fc50d806d0e711eae055870305c213542738859025a0e9426e832306361eac195836106ca11d441e82b1106e06d23d5c4d509ce21641d284e308320dfc438883b167a09b4398437f89ba135423884e308322cbc1bf8a388e072164096870311ee1ec44e14703825a2164189832303da135427383a509ba1eac19583650e0606da3d5c12d10b20c4c19181ed09aa139c1d284e308321eac599899b107622823d5c7ab0fc904b627184d5083204b4195834f108b268c13688948f63006c4d4434f81561944327834f127e146a1a7c4e709c60d3a096c85909ce135418d8313073a04b44d180d704da269c15c412d89ba135423884e710b20e742718419025a23cc4158313063e09dc4c9884506fa2c4c3d88ace908b138c26a84190dfe23946a6412d89ba135423888590fca1eac48782b102591eae26a84e710b20e7400d89928e772c4c1ff8b0c815702ac56f4103842608440818259013e03ac0418a5e8df319343258af512f21cc412c821305361cec30240c1889a0d72058cb0b15f2192c26e84d515ea11c44bc844d131102ae327864b018202ac2b88cb68157030437c864f0c9a192c055856f0c0217342e5843f07f209d41e58ab081570304327864b015602c442287ab07f209d42e6818b09e2260426a84e710b20e944528365087e00641e58a349153006451348a583a2216441d8d2c8f5702c4060864f0c961eaa422c85901562bf2058c0ab0df22ff2055c0c107a6) (q (ReplayFast.packedGroup 6 0x184430981050c1a137426a847100de1944327864d0c962b84576836b0ad6168408f83cd0b961f54085c5ad15e1041632887d7023e0dac57040b3858a18442138641075a1a4c6b886590a0a14ac306850300de17ac2f4833f0ca2137426a80b3021611c44a5810515e22094313813482170b14281806f0bd619442da81050216209417581348b6b0b14306850300de17ac2f685e90ca2193c326894b15e216b448d83d1079a168457640b38d9a17a426e84d50b561774142827b04fe02cc65c84708167194418f831b10c2252c441876d11ea2344059821510210b16281806f0bd21944327864d0c82137426a89c1084e16d423889b710de12844a8892d01f214b429783ad08fe0b143ef810515be20b2162c14b058a00e435a4adf82920bac09a865b8cb61332445c9b710de24b22dac33f11e213f46b7450395c20cfc27f85030aaa1834292806d11162b7c597833906ee0d5c2f585b506752b7e37a8cea911701b4194888b01a632b40f484f30ace283a445c06d065219dc596450395c213fc327864d09ce1374281888b0a520dbc4b84a0f957a005c51e488b89fa1554299836b0c9a193c4458ae9141e0c8c18f81c7195a069a562caa501962bca522cabd01962ce2281c33f0c9e1934436850309fe21aa517c23702b9235e46b8aec8ffb0ca43fe48d795c60f8c52e486980da1f7426e84d508e221a423948d58c9e193432588d311aa28bc46b43cd89ba13541e68470926332b40f48865958a005c522483f84da062232ec83f0cb9218e1ae8ae08cbb19744378864820f0004036832909ba0c6c18981070572021c094483f8ca2193c326886310de17ac49689310a0220fa431c64d12962b3c28088630bda20e2567c64f0c9a26ec2f689248d7b1af454349d78aea275a4cfc02f0b0a267a565c40f07b52aa669e83d11a112a6e328864b071e153254bc1b902b5290627384dd09aa0c8c6848475027602040324a398c4a286e520801113fd27e651c801113f1285e50b862514352a4e27184dd079a0fb2459cd5b0d2d00ee087803b00c522b629b88b291570adc0db489f8ca2192c45688ab0a6e227a545c4171a792a1620b833a95030cec2e3840f0af51cfe54d8ad90e7e29a2536c4e314d929fe58f8625164129f615881b694db0d4c19c4a6b94da18945354a5f965618945934a2f8bda336a515c5eb06b90c262a5861e829f053c34d86990cae1b1c03b830901e1288e2458476943b2864030836094330be40a24a13852a03da298c5550a6128465148a2b09d528162d7850893cb175c28449db80ca07f404049c580262e1a4e1c013170526f660e89b380262d5a4d6c21702e126a619f833a934f10cc07b49a58c32356c69749a184b206224cdc1a10311264e00d8c669323006c5d24989865a35024c3c01317250b4e16981f9064d261600d8c9e8b6b0fe42da498194262844193497d8bae14324bcc01316e525d612f818092df097c10745898bae16221dec3bd1499258620c80e492ab0dac5cf4943840a158249fc01516d124ae0098b7692530edc19c491f8342061a48acd1b0c65243e1208222903f113c40f490b887e0f22482c33f07f20cea47bc3590a52150222bc40f1a860cec1da833b11920d2c22b42d18c121804168862091e70a342f146238c16188c30048f1881e0cea476c01b18ed118600a8b6c88af115c23084ea91d7181c310830d0c3d23262ba83da80f701ec02548bd834622d61348188915308a410748a5877a1582450c3b70ac122562aa850a911b30bc1f18bf08f2315a43c84889831e056a33ec67d061521fe0098b4490fb00445b4487184b206340c4485d8bae162a42cc15502a2039242bc13b00c5214e227835a848f091c0cf8cce909708cc1074845877e01fa41dc24b02f120de0ce8186905f0edc1048a4c905706540ad481f8d661f961ae86f987f21be23d8c44f19ca0ce23d5c39b06711da616b86208e7f08bc107473b87c60f1a39cc33f0e630ddc19c47078462083a381c26d03151c062bb808d13611bfe0c681d1030d1bf632c86e68df30ddc69e46f586ee0d6236fc577056a1b4604882248d9315a467f46b9865202ba35bc36b06b11ace22783ca8173020c05c4045829a0112358c32d1a551abe0a58d048d5b00344d64661884a1982351c6470da105ae27c816a8d3f0a3c687469d8c9e34522f0c6470bc1177e32385de823f052c08f412182960482318c6430c6118ce32186328c5f190c3174073829e01ca2eec6470bb901e60a7807880eb053c03a40f1829a03c2076c14d01d903be0a680ee8c33191430c467d8d6e19f2266c6b909991a6e35984cc8d331ac426646978d5e1332349c6ad09990c2e34d830a8d131a641854135829204d209bc149026d01de0a780768273052409c40bd808602f22aec64b0ab91a063278d18819b0cb40664673801a1cfa31fc14f0de918f61968d288c770a3c6884639801a3432040c157010101fe0ab807e8253054c094412782a6049a095c15302550d8619583608ac719442b145618ca215822afc6510abd0f5e19683d687ab0cb41ea433b86520cea19cc32906710f6619683d887b70cb41ed40f782aa03da1b1c32b06c5188632686208bcf193c2f3461f8c9618fa2f2c64f0bc9178e32785e2828b05440a2461d8c9618f2278c64b0c750e9e32586388743193430f437f8c9a) (ReplayFast.packedGroup 6 0x25b21a1c3ad068513ee32686510cde14ac4c6864f138200bc036850509f613d457885ad135632ac4368ae689f719343278651138200bc27d8af10a4616b419a89aa8e130b1435ac4e709ba0dba337c52b00da141457484ed0ca2193c3ea86b509f6148c337806f0e122bc4312874315e51c26328864f0c96138c26e85cb0fba0cd41f6898b12ee15fc576466f89ce0b1426e836f09da193c326864b09c6149405d85390ede172c3ee833507da225c337895712a606b42bf86030e122ce23b7c52509ce0b1426e836f0176189c57984ed0c9a192c3b746b58faa139c16284dd06de2ba427a87df0aaa149405d86b50e0a297a35acae90fbe155427a852509ce0b1426e836f017615f403684ed0c9e193432585cb0fba21a41fc86b50c02244c59547df8fbe1f5429587428fbf01bc295806d15d21f7c3138af28fbf13d457384dd058a13543ee847109da192c32785cb00de1f7c2f58af28fbf19444c1833510bd1c2631285eb166e1f743848b1c8e87192c32684ed0e851dbe300843f06ad16e627780068a5714ac273837714da01b2295c4e7058a13741b787d500da141457484f50b721f7c1c0876f06ee0c8c18f831b0626345c27382c509ba0dbc328882d102214ac42d482d89da19343258aed0c1a2bcc69e8a930c01204627384e309ba13542958811113d1cc668e86988a572bb439885850a56057a2dcc3810ede0ddc328864d09ce138c26e84d5005e16e429b88671522204650889ed031e078455247df8a6e24ca282c2c50a0a2b823eac2c515c1141627b8ae90a0a2b9a382c64b0c9a13b4300843f0a6e0d5a282c4f9058a1944327864d09ba13542aa850515da01b43d889c10bae2bc43ee870515c62bcc238844d136d1ec618f832306260c6c1b58a0d09f22bb4328864f0a561834579870515e2175c0e388868e0b192c32684ed0c0210fc32785cb0fba0fe41e58ae28a0b155427382c509ba0dbc27b84f90ca2193c271870512d621342828937069a2bb4328864f12d6138c26e85d70e620fb43b6c7dd15e11cc6328864f12d615fc4ad47058ca2193c326896d109e14044b845b58246014a162c2c5153601b2162c2c515d10d962778cd6858b0d941628ae28b4b06e439843658b4a06e41b285b50aaa1c14398c52d06ce06d41b1829b087e17ca382c3650b6a1554037862515e2155403785eb0e1116d61b285a509da193c32585b509ea1cc4293860d00de18942f58705166d1cc61b2802f0c4a168457845b9805e194432688ad114d16d62d281b906ca06d42da802f0c4a2c9c276864b0c9e172c1fc829b10922b5415885f308a22a0a2dac4ed0c9e192c293806f0c4a17ac3828b268b4b16e42d283650b7200bc30685b48d6b2c6427a8b1c8b730b1457185b90d6a0d9438485eb0a651c26276864b0c9e1c1667085ca8d6b13b4325864f0b72172c1fc8367142a0d8a2dcc3650b72184c313c62515e1184e0378525005d16e62818625005e18342d285b589ea2bb22d2c06f0aaa2b9a283c22907ba1692281c531164e14cc27a860d166d0d961b2864b0c9a13b43008af286cb140c1b282c509ba135465d847486cb168421f82c509da193432584dd09aa140c23a860312fe0a6c03683650a0e2b1c27b821304b216d41e583f90b7229140c48511067516e66628a908b6b2c746628a948a0f141c109821104b216d458f8ab116322c740c48555031a27922dac6510c9e19341e583c90b6a155403785b3166e334c2c189c08b6b2c945938cd30b6600ba283cadb15a62b5456c83cb0aaa175c1fc89a90a0d0d9627a85b515b62b4c56a83cb0aaa0fe4037833b0b5a0d922dac64f0c9a084c1088259045216941ee83c9163e2ac458c81890aaa0634502806e8a07140c57945a189da02dc0364509811a23ba281c4ed0c9a192c4df43cf88d60d8a162c2c51a8601b2162c2c5081e01b21e6c5a509f50b1627384e3058a13d4036835f86a60cea162c08f09de13b41ed800706be11ac1eb84e309ba1354191831b07ee02e46658009143a073c0d941ef86ea0d8a08fcb2f0fba2c6a082c617064902ce03680b315e604146758377023e0cfc326864b195a07bc15b8605087e218a0f7c0cb14e62ac43d88aac82fb071c0058174820b0ca419f831f062604142798cbb0ad215bc56b8b2d165e05f455c810304ee032c47c88ab03a225d20bec4e709aa0cec19c83f90746205412c89a2820b05f408f8105067e1cc4328864f0aaa137426a8d2d0a1207440c688ab030e032c2398a731562113c4da417d8652041419f8b0f0aaa1cc419d83f909e615bc5898d2d0a1216e40e8818d02fa061c556411f865233ba085c4e709aa32b40f083a2820b02cc579806d065213cc2b4856f15da175c57840b38ca2193c32684e709ba13542f4850300de0b142f5860d016604141b7896708e2042c1ad81ef1621042e32884e709ba0dbc26a896708e201bc327864b079e0f342e5810b12c50416328864f09ce13741b7896a81670b14306850300de17ac2f486510c9e02cc4da84dd09aa11c432786510e1213cc2b58aec81670b14295860d0a0601bc2f585e90ca2137426a831b062602cc07c84770e0a252c44182b9035a034c27985730ada2bc43128b2c8167140c162806f016612ac0378a2b15c102ce1628a7b139e109c1d686110c821a5c0598d030bd2140c03782c50bd6))) (q (q (ReplayFast.packedGroup 6 0x11cc09483f104aa26ec3f1899d11ba027c524844f14c111b625782eb1a6d110e1bb835915c1109e04f8a6885070a0c54343cd87f21cea1d6c02d19dd0e7e085818a86af1f2440b80fb12110ad6328864d0cd6206407e87ca84bb1dd43f680ff0fd504de11983e3119d047e15b81b4816700b4327864d09c6137418f831b04ae09442b480b31201034e244812081671934325846d056a1812037c0b309ce1374036806f06de00b4328864f06460c7c28e85e915c2135405d862501a6069408f8af106861f742388ae3089a071c05b411f81a602cc27384dd00da0dbc05d86250bd2135408f835708e21f744ff80131581047e06980b309ce1374036806f06de02ec31586290a6a00b4328864f0a362b84326864106460c4c22184530bd625b44b885390aae14dc44d895903da018419a8055103625940a48137083e196a069c0b309ce1374037836f0176189417080d3152102ee30980ba816f194432680b710f22214292888281a7047c03782e100da0c7c18d80d315e21f740df8ae3158e09745768253046223521abc65101760d5c1d68967035a14e444c411f80da2b842268af10fba2b8a069c4dd00da17a426a876d08e102de0dc86510c9a32bc1ab40b38c9e1944016806f0a3a0c8c18f80b3034a32b457440b380de0b844f68013154901be036806f0fba2bc4059806f016e194c574806d065200b465680d303d213cc2b58a0e81671834017806d00de1f7405b839f0c4e01b403780b7005a02cc1e285e909ba135408f85d70a1a16242c3818d04520f741e68ad7012a15e423b8224879b08a401682330462299c54c800d02ed0e7e01680b300da1f7419486510c960c7c1898cad01a607a4279854d0af209dc4e4802f0c9e19342eb88fd129a16cc19a89ae816f01b403787dd164e0e7c592860d005e189405b439f80da01bc19482c7805a3552037c06f15cd02de5918cad01a62ad40f484fa80df02dc03782c6816f00b4059839f09ba17a426a847115c202dc2268ae2858f0b1c1e6425d805a193c326825c879b2ba4328864b0a9a0ddc43142c780da1ae44a8406f805a02cc328864d058e155403785eb1a8e2522163c02d01660e7c26e85e909aa11c403683290ca2193405b83cd0aaa001c037894b136e29fc14d860d163a0b1c12c821912790f3603683cb07f2351c19d439f873e2b841a1835a873f139c26e837315c219443268323063e0c6c189844d163226041b580bb0bd625b42aa835916360ddc67542c586ba0ddc083cce11a7902de328864f06460c7c6a3800b128e25140d58501108d02b620b827680a3249c07d87da805b0b1402886510c9600b42a680ad14620e6c6bd87e0815b00b41628051195a1c32028c0ad0c9613b4326860300a21944325802d1262153a056c0510ca2192c016854f03d232b41cf886480a302b416284e709ba17a4028836f0016071c08381b480a300b4656806d015a192c328854d09da193c32684e309ba0c8c18f831b0626109c00080091b02069405b805104ee09440738335081e148c1f783cc80a31944325802d0a9e07a42138907015a0024000870909da014411385030449014626e831b035a0ac409480508a0701b4191802d195a0c7c0568427034a00242f482c509ba135418d8257042a13d46a3833b081e11c432e8ae688ef0ac423b83d8884f13bc00385e9084e1c24083802d195a0b1418f831301161684046827710ee023c4a883ad15e2184c2d78ace89f7005c51b4107815a1944325802d0a9e13bc0d68053020e001a0b3c16712d5109e16284ef129e001a1d6c64d017625a42f68832873f0adc26e864b0c9a13b430082c509aa11cc328802d0a9e153418f8313195a07a465d8869028a09dc1cf43578ca2193433a43459a4601b2056c0ad06870c8c18f831b06260dac50640ad8c96194401686f50a9900b601684e3015a14442738352837709b407140ad815a1f520adc1bd02b502b605684f7005a0634191831f06360c4c036833906ee06ec0d981d115d2345c47b815a837702b401681b9031a13dc18f831b06460c4c0ad8d16815b00b4191831f015a13e40d540ad95ce02b457441678c9e19344b8852710f502b6576802d0376059c27382c509ba0dbc0b4816509de1944327864d09c60c8c18f831b06261554036828306d61ec450688d91382160c0038053133202b41fb42838ca2193c326896d12d6160446141bb921a00b202fcad5037e297a016c343005a14a4574866f005e155429585050faa2b9c27a8a9115da27b43a18af302be22243128231154a2bc40df8ac6805b0b145708ae90cde00bc1a185390aaa1564295806d0a0a0b14276864f0c9a192c32084e709aa00b438489591136213c4b883a3066a018414185cb12ca206c2d6841f094e05241758a9d0bbe1b0c36786dd048618c40dd8502805b19bc0178ae9068614e429582c50ca2193c32684e709aa148c016898f10d622dc4a683a300be25cc3a0402d8ca2193c291866f058a193427384dd005a0dbc49d402d95d20d0c2aa89d10cde00bc29c85570a5601b419782c50c82109c01685a90e0a2cac1ab862908861a6a016c64d09ce137426a834506de256444d884f0746017c0168734868719bc295806d065e0b1427686510c9e193432584e709ba27044c68867050613ec2d585cb066a252443684270bbe1b2c2d4834306de) (ReplayFast.packedGroup 6 0x4ec520803f00c9017e017806d01b601bc195832306360c4c0f681b3036e0ae4045805f079e01c6023800680bf00bc67b8ab0805f01bc0b3832b005e06dc0c581870436017c463800680bf01bc0b3802f036e0c4c18d806d0316086c15c82590366061c06d84e309ba0c8c0238163079e073c0048d8100fa0fc446b8ae90af616ac18f831b04aa2bcc06f873e805f01b406d806f02ce0cac191831b03c2017c00380710af215b42b9802f019606d40e78163107d032e03680db03c201bc0b3832b00be001c03885790ada15cc01784e709ba1354158847503dd00be579864d09c6137418f831b0012002c1f688d704ae2ba4065860d005e233c3128a6b046e2a72065ca3d002227f2038c06d00de059c195805f000e036c57984e309ba0c7c18d80710b56159c2b880cb0012002c6c083ed04aa235c5748aed01bf1944327864d0c82183401788cf133226743b5862b0aaa156413f814d0856177c3678243046a08b454640cb80e201b4037832b00be001c01686510c9e192c27384e309ba0dd41b080cb0ba20cec0c1851d06a5032e0b38567063e032c06f802d0ca2193c19185c7066a062428d81aa81bf059c2b8856715e6194432684e709ba0034665837511ae2bb43068881133214a44af40cb82ce139c27183230636073c170816306a62a040c4407180da01bc0b3832b00be078427184dd06360c4c03881b50572032c2bd846b081e0f3c1ea83f70d1e20d2065c06d00de0cac02f800703c200b406580df001223fa06fc0db021227e451c8af28197032c036806f0656017c00380db09ce138c26e82e1001604241ba835306c60cec21f83f9079629fc58d407180de059c195800706460c6c023836300e20f3c2bd807d039e00340b5407d8012037a038c16709ba1354191831b0626051423a83d10d5a03946c081ce80bf059c18d831300be087403e405f85060f1426e84d5058e01c4141805f01060f140b3857b00de06d40df81e1138e01b406d8af30c9a0c8c18d8363026e354c06f8113039e0b8437d84510687014441442c7800201bc1958cb4837f023414183c509ba1354038831b062601f40b3806f06c60a0c02f8083078a15ec0f089c700da036c579865106460c6c0da8d530226037c0e7810905c217b42f58a1712461eec37d8687023223a206fc02d038e23fa02fc1670ace017c579860d15d9017e0b38567037e0a0c02f808b15b20f14579864d09ba135418d831305722a1c23a84510542249a02fc1bf05060f1403784dd09aa0c6c189805f010a0ae423a81b506c606e406f41378ca21934445405f805e059c2b381bf05060f1400081e100da036c328864d09c6137418f831b04aa0fc409b8ad714aa0b1c1f1823713322a342aa82e100bd04de27184dd078a0fc403680db0c9a0d0c09b8a66868700b4328864d09ce0c8c18f831b06260b1c119823114960b840bc8a63038e155403f86650e790b1e27184dd078a0fc432688d7119d0ad607e87c08507023c571404789ce1374023837482cf01bc195802d09e5042e44888930bd6223a06fc3670a65036e54d806e819701bc19582c6816f193c32683c70a0e083a059cd091a7a10fc670406f816601bc57940b380da0ca435a83ad0c9a192c26e84d5016611cc30280cb01b6002c004806f15c200b453d8ae3158a2a4422780b7035a32ec0c588ff158e09643838aec8167032c06d84e309ba00241f7800b005a194432680b30dbe23ec46b80df14ba2bb456382331196149446740df8c9e19344af895d0da6230206dc0cb00da00b4328864f09ce138c191831b01be036c0e781630a3a0d4c221833881b7037c05d806d06522b8401680db021606f427981b5056e17fc05b8167050629bc2278a9482cf19443278166850700b4036832909e615a465d81b5056e35342b78ae10506113c53982e10d79042e05d864f10f6042c141c06d065200b465d84f3036a2b4c2b7829b11b62c7a085c64f10f602ec570806d065200b465d84f3036a15bc14d82b70bfe02dc2278a7711b62a2206dc323063e0c6c189898100da0ca4570802d09e606d415b85ff01b6281a06fc34315c1036e22780b681970d142138d4f09ce13741b9806d06522b84016864d0c96135418f831b011e022c046808308e6032c27986050ad20a6c12a834301be036c1418aa081b7139c26a8cad02160e7c1d180db113a018a141c64f157a294423b82331189037e016806d065213cc2b4831f011a0c6c04182550c9a192c26e808b09aa023c239860500de34f467580df01ba0a0c0d6818b15890a0e26e84d508e602ec32680b7196619ac15a8282884f01b41948ae1005a193432584e709ba1354191831b084e023c045808d010611cc065812909e618142b4829b09f634f406f80dd0a0a11dc33f818b035a01fc02544fb811a020c047808b09f6141652a8ad315b229dc281c3e3079113ee26e8083011e022c26a847315c211dc45c839e88ef138c26e83f10c9a2ac455e8a7314a2113c1f18cdb132d109e23b802d00da0ca42798569075a32ec326864b09c6137426a831f0636022c041847302520fc412a86050536109c27d8a6115a6330c58e44fb863e0c6c12a8ae10c9e113c53b8a49150e0f8c11988cc884f193c4ca87d911a61614213447780da0ca4570802d0c9e193427184dd09aa0c7c18d8cbb075a13cc2b4808b0106)) (q (ReplayFast.packedGroup 6 0x7c38e81550e22054c38b80230012000418889dd10b2027c0cb872d090e109407180bb02420c1c09a8a47095e043c10a8732860f055c0a8871d02a61c5c18880fb0e4e085439984af002204e217fc6c71b0d048633c867b1a061b1c090830701d908562e484dc81770bfc18080bb0241027e0ab81510e3a054c38b81110e5e03f4523401f8046002400f8a5880af0b2430c401f804615040aa81510e9e054c3a4800102ae027c087875f01f6278400f801300ae1d4c5388a1f0a9a038a04fc001001600240aa81510e9e054c3a4809f02221d9c07e89e102ae0544009805714e20b1c50f409f82aa054c3a4831d02a20c6407280e3032e1d9404f82150eb1150600e89ea8a6706e40af40238a8200040ab815102aa038c2a1853313aa00440118a030e4215360c180628a87150400e89d48a83055c0a881550e221d3c29985430a821d6c3aa81830ea6007c4ea4543800205440aa85428a83055c0a88540832f139426f81968a6714cc504454384b2038a2a0c1d100b2018c50145338026275210ac21504a10a3e14782870311047609d88e10116043c248811c8a5f07dc1d88400819f0a1421580ef019e01da295c05905ce04e2294c28903f6060c0d44435850a1772216c435085a0cea205c40b1a79101e2e985cd080e179a0e6c4cf09b60e8a0e5c1cb039a00ba291c56512522932290c3391a7a10bc1a9451b84e6062a288c18905e60a1c016450d838e06d21bfc37f0c42133c247861f0c11141e1dc80808a0b0a2c0c444fb836a06dc0e281c109d7077c017428d83420a340c444e7835a247a0bec1c702f90ede1db827f03660704526417d836606d403f817c89c7133c1ba44dd896a17f427844d585f60bc40db44bd85e60bb40db44bb8c0a110e30485690c410bde25e82f709e101be1b08d09067234f4258806e886312ec50c417d8016071c0be8431088605e2265c60d0b1911de459861888870b2c2214457856e0452221c1fb005d10f60bc828f02e910c60e3800b02fa0a3c0bc41eb83d6062a213c4bd0c390c2625e830887fb0a5407143e18a3206aa1efc1e106470c8c06b43bb836e0b340d943ad83ae08240c3439f83c606ca037c42f00dd0dce1c0835c868b0aa40da4327836e0c8e0c381b305da0a24100431f897e02ac1d183b501c20cea100c201059a00ba18dc4530be90c4e0d08520837705440aa81ba85c305440a982b1021d0b4e0ab8151058f0784031429787da19cc1f74283802a006c5b5427f876e15240ff8562846b078c0c5422d885a12dc020422b8a9e154c4178186843b11a41b141ef848208820dfc08103fa06ca0b5c4310bc9059e26384c9099617b416f89a48293023c208857107ad04de14b869c821309fc2c085dc807312e417b85c909e100de01b803500721c8a01bc797006e1c5a083c51109e5040e52680df8742036e3c886208197002406140bb8d7603b205bc43d0bcd02ce27b8172814f1644279407f83660bbc0da407d891a124c1ec404d80a60134101807e805b00b41694071805a115a037c02d0775017e016869e808f00b469a4041805a13aa017c327005b01bc01789d7108200b45588047146a00444fa402d805e00b4037832b09e615bc02088411582011c50d40418082017a036c1d11a59017e017802d00de0cac279856915d9011e016806f065600bc279807100d90106016806f065600bc279884100da01040238aa100be01c606b83910bfe342202fc041008e289c00889e8808f01b406d806f005e210402f829b008e2ae406b89f8808f017c14d807107c20f7c326802f0c96181421f806d01b601bc0db81d1036a011c016832b09e6193c32084d506460c4c1e5807d07f20ff40a281ed1a7a029c1bb82bb0456334c2c185410a8620c42ab855905be052419240a7805e15a4020864f0c96083c12c85b30b62062431d88de80e31934017864b00be0a6c485860480bf00bc016806f065613cc2b489d709c6137402f85ff06c601c41f880a70c9e192c10985b30b62267c10840a780de00bc4eb802d065613cc2b488d7078d01c6037832b0f99017e02f821100da036c037832b046208cc54c8cdd14cd017e326802f0c96181421f806d020e1934017864b0c0a10fc0db81d106ee084c2a185b30795011e017806f0c9a192c23782b70c090106037802f065600b4685403f887e0ddc684402f82ce01bc19584dd09aa0c8c189806d01b600bc01f8579008207b40d981b714fa087423a807106c501060b3803f0af201bc036832b09ba13541c88d0906c220f423a80070562011c0da403f805e00fc065804100da017c191802d0ca2193c18f851d034a2bcc06d831300fa07b447381b3002e277c5608625017501f6036806f072202ca02fc041007e0f140b380cb0af6017c0178af300de193c32680a714be155403e85ed0bd6084428383c8808300fc1e28167019615ec18f802f062609dc02f8af300da036c327864d165e040c55c8041198e17b447e85ad016d032e0b3856715e6032c30680de8197032c06fc02f0da9032e0178af300da036c03783230626032c0dc853306ce0d8c1b0843f072224840f6829b036d032e017806d01b601bc5798323062606d40d9829b03da24841c8843f1a11017e017805f154101f62d2852e80bf004c4f4403f80de01b40b3832b09ba135402f83911a120d845548475015e) (ReplayFast.packedGroup 6 0x3342788655095e0c1427e8a4d0fae07dc2aa8914860b05440a98789095e19140ab8719028e0c143eb81f70762090c19286cf0c2a1782182c15102a61e24257864502ae1c640a384e90642158429a86330dc61b9c3748d1d048617840f886150f3e19642a483ab0f9d0336322815302ae1c640398151028e13a42d580cd09fa177c36186cf0dba090c0f981f103ee1e643cf87d71286151c29a862f0ca903362d580730c8a054c0ab871909ca05440a384e909be0c845268b290fae15540fb85010a4e090c3ca87990dd21b3c31785dd0846042432a857d0fa21e9c31d83ed0ae6025411385c90199042e15f86450c1605440a9878905ba055c38c819900e6139418e814709d20c8408586050caa0c1452685e50bce2ca43eb85ab0afa15540fb862f0dc21ba46ad82430c3209f424287a70b321f42182c07302a6055c38c8a01005600a43e385190f29098e0148a008217182c27284d7063a0c4408584f10bc615a4303410b82a20554131407389ae054418881550bd201cc278810b04c717042df80e8821701cc26f83190bd20e840a881530216098c08080ff0bde1e3a131c5e909ae0c4427885ab0c3a055c0a9853704c6111418280fd0e2a0ec41d587bd0a8a1ed2222c29d08560a1426f83190bd20e8415a8645089611140ab814702a613a4190814f0cb213f43668a4d0bba183c192841b01fa1c540fb87bc8837055c0a8871b03ee202a131c4df063217a41d082b5053a135c188861d09e216ac20d82628a6f05440a9880d01fa1efa15ac15102a60ad220dc15702a60c1407e82e70e2a1e741d885470f790c160ab81510e360ec41d5880b0a8a200a14ec15102a605543a380fd0e99098e1808305089611140a3842b0cb21b34131410b8bd2135c188807309e216ac26f83190742055c0a8814709d20c840aa810b149a14e414e88090e52249c3b08925124619141648285085607dc20d88510ce2090c097829f8c7e0464076429d82ae05440a3829d053e066407d882710521c7c29b88248a73055c0a3815302aa1eec3ed87d90e321d2c3eb829d053e14de3228285085607dc121841b8d9e098e30685dc821717a426b831100e613c42d5861d09be0c641d0815102a613f408582a1053a0a7c20d82630fb203ec4134263833216ac0ab814702a6191c142842b0bbe1b0c36586cf1b061a841218537029e14e407d84ad09521c643e787d304c607c42a585c90f3514e629a815702a21c7c29781f1104a151c3f845378a6a055c0a8851501f61c7c29783ab104a151440e45158a6a055c0a987190a5e0eac3eb85450f9d106e26f83190bd20e840a88153068618443ed434381f61224414419982a2054c0aa875101f61d2a0a7c647050a10ac39885de821714d40ab8151028e054c0aa88090e52249c3dd8761124a191424482850856177c36586cd0d4214bc4918545122212b41d5865880e7137c18c85e90742055c0a8814702a613a419081550caa190c1a1858510121ca449387bb0ec212bc2448199083607cc0fb81f503e21dc449188390216250c52685150a2e15244928903122210ac01583af00b61a6c0a78657023201ca20dc1530f76137c18c85e90742249c24482c902a2202425782eb02aa1d840ab87290c86051c27483210836090c37486cf0c6a16ac29b8923149a13f429c89250a26240c1d78429064914e626f83190bd20e8449381550ec210ac30685e08a6f051c12186c102aa1d840ab872909ca0c741d8852f064a13f421585e51249106e0a88809095e0bac0aa876102ae1ca432184e5063a051c1408279050a09f441c88e3124a22fc1328923076214dc2f282930b56170c48b86351232106c37e453789fa146420089030d7e10a432c426589d20c8428a8a4c8333137c18c85e9074205440a98655068616143dd89270912202425782eb02aa1d840ab87290c86135c0a384e9064214d42b089230a720ec429b810b122206641ce83a300aa0354210842912320cd4481407780ee195c344419989be0c642f483a10686161427483210a6a1584491853702ae1ca40fb862502a220240a987bb124e0b2417581550ec2190c0a383110b0e16240f6817b033220e40c188e304f209846c18264833307dc01482810aaa06622c4c53509d20c842b089230dee02ec0f085550b12006c55987c3157d162657d87c31609161e26f83190bd20e841a18585122213a449384d70b0e0e940f0860d1576006c580413984f219f409c458786420c441c881ed0c1a05440aa8b35082e09d4074434382a2054c2f885ed068516160a881530bd60ad615a880e8b070234111457b8aea11a468483090c110ffe1ff873a8acb10b4020456383f2073a2accc4707c62fd21afc3b506bd155e0f081868847108c2bf85dc8a9b1e442784293852616642f34203840602022a1c1e9036d0ed619d83b51a790ece1b183b31a11150626084f089bb0cac4fb430783ca076401742e1812208941438226845b08bc10ac15f042206e414d81b480fb0ecc2ba807d0aea232411683d8832f074445140ad863a0544188815501c602b407241358482333a090c15102aa022c13a80e280cb055c0a880648177055c0a8839100c9027e04882e0804705440aa808f0e15007e0ab815102a6055400080230012007c38b87110e3a027c04d872d10b2065c088872f01fa29e204fc15702a2))))) (q (q (q (ReplayFast.packedGroup 6 0x11406dc13302620c2c3318d7d053d01161648489076207dc2158285064a133409788510c7e046402240b1819a01dc37b81550ec2054c3dd81570e520544404807309ca0c740a3831909be0754058828104f209f441c88e3117e099421189230caa0ec425780db0c42178c09b80510b56240c244842908d9036e0aa876102a61eec0a88809028e15f42cc8597122e0144243842508ed033603b86f702a220240398153063213a426f83210c9219144e9892300a2036c52640b180ee08e40ea80b102aa1d840a987bb02ae1ca40a8880900e6139418e81470632137c190830b1a5e361c3318d7d0332356c1a7890303a620e40148661122e033431085e700a213f4289819b124605641d8852700f221cc01881ce83a701dc11c81d5016201cc0e942398dee0544404815305d60b8c32a842311c507560a980770f760544404831909be0b0416488bf088a01420e9c1550ec2054c3dd81570e52054440484e5028e0c2c6978d7d1ab606644818137019a245c212809b01d906666be866308520bfa066c57d0b2a014424486188163055c39481f503ee20e4132892280ef01cc0ab8151028e054c0cc80b101f60af4379871f00ee130c26484c7084a1084214842b1042208c4098827019a034432a81d303aa090c0fa81f70fd20d5c41241d589ca0544140827d0fd21fdc2cc813683a7139418e81510dd21b6c31885ab0bc615f42ca82a281a3139426b831d062216fc2f2854d0bc503360a886f302a60b6416f87fb0846195203bc151016203ec0ab871f0de60af40cc8073063a051c0a98319019a1fa401481f50502075432a8077104a19241d881d305b21fec21188270a0208e40688079012e026432f87f71a3a0d3c2f0875d0afa056412b4239850207d4014815102a60c6419080310066046412e80f1039e19b40ac86830eb9074e14081f500520c2c0e98663047101de0ab81510e3e051c27483210ac21514130881d00d21fc41d586ab05b6272c03b41d583320a040ab815101f61c7c0fa8029057a051c27483210c860b7c0e9824306160464374866300f213141d88633104a14d42b040cd82a202c407d81570e3e1bcc0cc8073028e054c18c84df03aa03341808279050a09f43fd88270fee099441283b1084619541a385ab0b86208c25386310dce19641a184458b2e18821a3c15102a603ec37984230caa055c38f83b1057a139418e8147068e179447983431052181427e857d1676186436b86d90d421964316852e8847139426b831d062217042f2854d11e5033605880fb02a21bcc0398153019a0b6c16c82df0fe21fec32a818304c2209421188290886152c22284d7063a0c4427882770aee181a222c6370a4a34241ad8b148887135c18884428847060c18e831909be0c841d086210216108a221c61f0c3a15bc303426189d20c842a38560819b02c407d81d502ae054438f8073028e054c18c84e909be0c8406681f103ee1fc4412856106ae14d42a485471026207432a84bb075e12ac1d0863306861bf2066c0b101f607540ab81510e3e0af40cc807309ca051c1218d8706161b6c363866305fe204c06687f704c2209c09b857d0b2e0d0c151c6191051098605880fb02a203343fb819902ae1c7c0a381d5057a361c363830b0cc60bfc4098357104a098434882430db60c6426f82a30c42167c1f08820819b051c05880fb03aa0af46c386c70332026406680f087c3026c00e80f0854702c415e80fb00e605440a98343105218642c085270afa1fdc12e863b04160a8a1abc4e90642145c52642ff80560ebc16ec0f10473046403c41d582a21924323882504ca209a066c0b102a203ec0cc8157003a1c7a058c199063a055c0a8814702a60c6426f832102aa1e2438c82dd019a1f6c310857d0162165c2ca87a7018e1f4415d827d013a10944e681d30f2a09943eb81f71b0e1b1c34580f1047200ac0ac83e10f8d074e01481f505fe03c2058c4df0632054c06687db074218842b481510f120b74377819909d20c843ec81d5149a1f5c1ab80b105761e9c09cc59d09e502c60a981570e3207dc21582850c8e15f40a8878909ae051c188824304c21b3c05885e1086a13fc28085ab0f8e1e5430f84450272016402d879f06121f3a09cc53502a2054c3c486ef028e04e40e987af08861e7a222c15302a21e2427284e9095a12a43e78ca90fa5110e18e83210306108e36481a686af054c06687db09be0c64182c443074107ce2b4860883ab054c26f8319074218842b486ef0c12042e26b83110f861532066c15102a61e2416e81570e320664274860b057e042c3ec828508560334302830509fa07540f981f103ee1e643cf87d70a8e250a0eac60b0c0a10ac142864502a6055c38c81510f12135c0a383110486098436786a70d8202c42ef85ab0c3e14d428a8d010fae15142a387cf0f3e12b402d838500360752182c60b050a10ac06686050c8a054c0ab871909ae051c2748321062229343eb81f70762090c18586cf0cc635f418285df1a0216ac29a861e860b182c3028153064213a452687d709fe1f1c36d86cf02ae1c641d8842b050a19140a8878900e6051c2928357060a1864266857f0b0204c431f80a501d90c1621584e509ae13a426f83110c2a10d42d5861f06de0d341c78d08819b19140a981570e3205443c4807309ae051c27483210622) (q (ReplayFast.packedGroup 6 0x15f40a8815502a61d1427284df050a15fc07880a90f0900a62be805702a2054c37584e90642293406d878f09fa055c38981550e8a0c7418c805906ae1e343b982850b0200a40fa875d0ef203c40ac809704ad015e0a8815502a61d14214842b0efe01643c64051806a0544022810101fe054c37584e90642158452680db0f1e0afc322853502ae1c4c0aa874500e6051c26283ab075e1e0c3bf805b0a92016432a87770f1a0b7c0f88285122900d6022807302ae05440a38153063213a426f8321053a0144378877d0e36033402b8537050a00d426283b10756202c401856100b6152408185350caa1fbc15a82e903e20b2448a4035808a0a7402b853708560a14066815102a601443be848302ae1c6c039814709d20c8401a86550942196426686e710a219c402e85610a6a18cc18182ff019e1ffc01483570fcd0176022829d00ae14dc215814702a2054c028877d0906033401a86550942034a01ac0cd008a0a7402b8537085605440a980510efa120c0a38069099a21440ab871b01aa200c06f82610fde07c402e803500e9037e0a88051019a011414e80570a6e10ac0a9877d0906051c03480d3899a0a140ab80d30e3503560668045053a015c29b842b02a2054c028877d0906051c03484cd050a055c38d805b01a7106c00e80cf8ce2214416e4069808a015c29b815102a601443be8483053a1274224849f100e200c034854b036d026631b84e509ae0c6426f84190aea023c30380b107b101a6215815102a61df437884d70632137c188861f0c3a16ac2e2860709e618842ce857d0b361fcc21a880501320f9202dc4e9064215142b04057819a054402886f1008a054c02d806900ae1274250880701a21952066c15100a21bc40a9831909d2137c19086490c8619144058655101e2934085862080d3054402881530efa1bc4022829d00e6139418e8425084210a440288070ffe034432a8059083600d403485e50bce0a4c2e185950fe61fe415a82c3013209f417286ae80d3054437880d102ae1c6c18c84df0a321f9c01484bb140100d60a881570e36054c3be84e909be00c401a837510010166274832100b1016e0a881570e3613a419083b1075e202c3ff80598a26293202bc04502a2054c028877d0906055c38d829d028e13a419086590d2e133436c8d0310a219c402b880b149a099428987e70ffe07d414082fe80af01140a8815300a21df424181570e360a74039831909d2137c0fb80570afa188415a85250a4e200412e80590fe61cdc018837480b305440a9877d0592055c38d831d0632016401880d300f2025c014825702c21f9a02cc4e909be0dd202bc15102ae1c6c0a9877d0632137c02b880f0c4216542cb88050fe609f41f0405180b2137c18c830500d2055c0a9804501fa1c5402d87bd076207dc0a880590caa190c02884a3053a01cc0a382b50c0a120459885551652033429b828508560c9432c86170d9a1782066c15702a61c54500802b00521ecc28c879280d3055c0a9804501fa1c5402d87bd076207dc0a880590caa190c02884a3053a01cc272831d028e0c6426f85350c661b9437386a1080213f403b83a1056a120432c842b0a6e01a42f340778632137c25d40698afa1b846ad86e7028e054c24086190cb20b0c21287a30b321eda02dc15102a6016432a864300a2055c02280fd0e2a1bb4251829d00e613a41908561149a14d427e80db0c660ad430286e30dce1ba42408d1d00b614dc13282630f25016e0ab81530e2a051c142842b0bc2196430b83ab04861ed40f885490f390166028815702a6011407e87150dda128c03984e5063a05440a384e90642016c3de8561149a09842a280db0f3a1ed403480cd056a07c402c83ab1486191431b8791147e178c51d85370bb2176c082405b82a6011407e86ed02a2055402d80cf00ee14da067c15702a603f438a879d07621924251829d028e10ac06686931ae214aa02dc051008a03f426b831100b6187c30e85ab0ade033c29b80cd008a0a74215828502ae054c07e87150762192425181470632137c32c86cd0bba15f43108606819f054c07e86ed02a2055403bc42301a203a202dc15702a603f438a83b10c921bb4251829d028e14d42a587b500b6033403b853701a21ee421080d480ef10ac03b40cd82a61bb418c84df090211f43e087b70163163c310407782ae054c38a83b103ee1924272814709d2196434986bf0d4a10041c284fd09fe0cbc1a887b280a3055c0a9804501fa1c54376829d02a20c0c175812f05ce0b8c32a879d0f5a098421187bd0a6e0ec400e80ce808b05440a9807710120114491805105d60b9c32a8261111d01460a980770f76054440486f709d20c8402289230ac2293406d80510592122429a81550ec202c4492842b050a03340ab872900e6051c06f8655095e18cc37386e90cb2090c1d581f11222152444740df89d20c842b081570e520544404814704c21514447891103e212b41d5832481b70c6426f80de808b055403b8761016224942158285019a1bdc0a987bb02ae1ca40a88809028e0c6426f81f70762011402883a10c4215a407680db058204e445f40ed8dee05543b081570e520544404815305d604bc17382e30caa033c44788e3021600a4294883881b7036c1d881f7064a0c2c08d8d7d01d9036e0fb80da808b07dc21582850592) (ReplayFast.packedGroup 6 0x6d20a3c451028d00fe15f8083007e006c27c808b05b6006416f83e30466029460e82c117710b6e00c82da807f00fc171801b173d0afe00d82bf003230d41608bbc85cb078c0d98165030d0b8e160801917350b761f180a485b72ed41608bf88593022c5f842c388de342201fc08f007d0876117815c807f0b24160803f00361182106c6070b9e3272029c013171900fe16181c70366074427c84f7011a020c10e805317f631bc6388c6d1a5a00fc2814053843a0b0c0e380010116143404182db041a014c1b381b303a20a6c27c84f705ba330c00c801b05bf2f941608c5a85bb30146048c070aaa34b429683770422342421f8cd2843b0b0c0e381b30002098c10e81e90032006c5e542db80020db41b1849100a50b6614d843f067a1632161c2d900320cbc15182c105850b66046832f057e006415182c105b10afe11682be85b3006c62642c3803630d215fc0830586020c52c82bf0593006414f42c380362fe210ec21d03c6062c144818685830b4c15fc1e10646268a15ec2a119850aee1188214856b020c5a642a397b60a7e00a8b44853b09d40c4429985423312051c23301450a4e15981b4825309bc2e7404f8096013c24d8128850b070c0da42818966288a13ec1230189013626d8493009909e627682ab044e0bcc0db426580962114029426382a6055c025426189b60e9212ec2f30059095e21d8352848700545a3423989c20dbc026421d83a6078c082818b036e07de176802e82030e3420540ff85da07c207ec4ed03ed015e07e80570ef203fc3fb40578202015a07ec7a3117e03f43f9420d859e04a20e6c4db039a14820fbc405085a0f5a06cc0f301b206240c581fb035507d613483fd031107c6177818a83df133c26883f683d710141a5833a83ab0bec30e41d383c60eea0dfc1e301b506ee118819b82ba06344d0820e833309b42c141678696102419d414f8916124c1b141478c1a0a842f94139871e34f203ec469043a01f4684413789160102099c2b10da104c61fa84d907e504be1fc82590baa173a08dc1c90689042e23a802882130a8410841058386076c0d94103871e01ba078c57b036d03b60ef818681bf080c0df40db864e062a06ac1d7106d0166215805881a700242da40d1811e2b2a067c3df03d5033604681ba817b13dc18940b78ada07ba058c1e30aa502a617e8540814f0a6405b409d8876284a04cc497017901e60d98529044501de0c4818b033e0674275407585ae12541d0407389f209340b9406988f6133c23c405d84ea062a02dc56d0b4d016614285de80af03ec3d340518c0e18142b78308808b18942dd403583c6061a015c44d06b500a60a88153022629e4272831d02ae05440a381530632137c0aa8073008a00d408080ff0e8a1c4c014878b0c9207dc1d8802b00a214d402b865500ee0b7c1d086330f1e1b8437286dd09020afc6ad86a10d261864200842b0afa13f42f3878c80af014429a802b02a6011401a810102ae054407f871300521e2c1d886490dd6051c18c84df00ae016429786bf0cb2120423e878f01621e1202cc045006a040407f805700a200ac0a9815702a21c4c014878b076207dc32481550e8a01cc272831d028e0c6426f832109fa01642d5863707421e3c24082bf0a4e1a5c34c865904ba356c68e86190afa179c3c682850a02042418587730ef20b640b0863b0ef609bc0d3405989fa015c0a9815702a21c4c1d881f70c9205543a284e5063a17943c6828500b2054c0ab81510e26055400e874480b3054c0ab81510e2605543a2814709d2137c077866d0d8e195c34c807908fe00c41ba878080a300ac0a98045006a04040ab815101fe1c4c014878b076207dc32486eb02aa1d1403984e5063a0c6426f80510c421e3c24082bf00b2195430282df16621554594805b084210a421587870efe1e342f1850f0b7a13ca02dc15102aa054c3a284e5028e1a4c19286dd04f20a14318877b0f1a16ac479405989be0c64310844280af054c0a886eb02aa1d14210842b0f0e03443c640518056054c02280350202055c0a880ff0e2600a43c583b103ee192437581550e8a01cc0a3857d00a21e3c24082bf0c321b6432c8425084210ac3c287870f1a166406887790caa09f40b3405182a6011401a810102a203fc375831909be0e842b4813909be0c641d0802b02a6011401a810102a203fc014878b0976054c0a8877909be0c641d0856902ae1c4c1d886eb02aa1d1426b81470622187c2d584f30b1e164c3c280c70f1a11f404e814f0aaa2992015c045006a04040a9815101fe1bac0aa874509ae0c6426f8311093a12843c386550056187c30e85c90b8a1dec27986070c42166c2ce87850ef2031c110809d041a294a015c153008a00d407f810102a21bac18c84df00560afc15d878f0ef218842ce80a6805700d4022810101fe05440a984a10caa127c3c1854b0eee0b6c29a81550e8a1bac24e878701a21e3414281570e2600a43c583b103ee01cc0a38d0109fe1dfc19a809900722c240c5801b158500a6022803501fe04040a8815309d20c842b080290942127c32a85450f0500a60228035020203fc02b805102a2054c37584e90642158452680db0f1e0afc240864502ae1c4c0aa874500e6139418e81470cb2133436c86850ce218642be80290efe00ac02c878d0bc6280431b860480b3))) (q (ReplayFast.packedGroup 6 0x293a128c09b018e03a417f812104a10bfe04d80c701d2082c08580fb04a3006c55d40fb82a20554254827501c600fc68940e9818e026c19784e509ae05440aa841901d2096424f808315d6212c52c40c781360cbc063808b093e031c090809b097605440aa808b01ca0fe417f40c78416042c04d832f018e03ec24f41a7835a00a207dc4e909ca026c1978251069a082c08580c70afa0c740a8832102aa038c07282750b8603ec27784f9034e29341a0800702ae05540a9831909d2137c190801f0062003c1ba81cf012e00dc49c8763126e210c28086a281f7082c085846902a20554105810b018e038c13a80fa84a3082c08580c702a2055407182750416042c06384f50ad2247407dc15502a203941fc809b0992006c25683ca818f026c01f83f4813703ec1f88add0136105c272838506bd026e1f8808b018e03ec266809b04160c74085856909ca137c1f78aef154625bc11485a706f6179204dc20b063a0c4413b84e50632137c27c83ef15de29645518251079a097c04d44cd8416001452c84db09f20bac547449f89ca135c0a8815512c10fc624f815102aa038c07283f90d8a285401443cd94b208bc54742ff82a2054c42a40c7893e05440aa808301c6096417f815302aa22a406340fb841603ec04180c485ff0f740a88155049e039207dca5901f6022c24f820b05fe2c0405682d313f6004451d42ff811609560a88155079a039207dca79093e03ec1198aea81f7082c18c831d04aa137c27283f101f60f8c57540fb82a2054c3d280fb0fe9031627284df07da054c0aa80c5001a0bfa24fc15713e613340a882c7093d136e699810b89ae042a04dc15302aa22ec3ab809b0f4113364f98013155d13260a8815501c6039413a8417155e006c57b44c78002135c0a8815309be00a40878472895f05440aa84ae86830d0456e44c5803200544ec44c380362b2225dc01b155d12be13880e286832b941a089ea895b2aac557844f14e1126e066849a8957135c0a8815309be044408782b708e112a627284d702a205541948005065a038c07282750831129e0088a288947006456444a18022289224fc0111465126e008801713c512262b6890e890f067c0c4405b848213e402d42f5831207ec0c54207840e020212ec2f501cd07de04783d482570a1c0fb40c9850e0a4c12e8d068187030c06484970255121606e800683cf15b411241db83ce076a229c48508a6113c2288c8c88a7325c2298c82890b30cc614844d184d120e2b283a489030aac0ef81b688ff00040bc447d88fa01a215fc2bf021d11f623a848d06c111ee0e281b488f315cc11344778ae615dc1d341ff85e607fc017446d881203dc071446183f21182210c00b084100ee000803a88d30cac689430581160c12222c4f70889118608b82f903d90ef6091810e876f0edc2a741db83b600ba104c2090a4508ae01c822a840b07a41ca81b30aa20d8410283bc88970f044a1437989ee0de2224c32b0f211116001837888870cac0034435802a2d220d1c2690309033e16980ce81af0b4c0f080d70aae06cc15781a3040110a60418c12884b020c6074423800a344a210c17702f2067c0e5441b8116020c5f9440b8a76142a06fc3b901bd10161508ce288030df44bd43fd978e228c5e443fb8106294a1fbcbc900222d921fac0051a650eae1d58639005d0bfe27284df07da0bfa1f9ccfd08050f9e22687e512810f960088b6e82170c4426f83190572042a04ec083011602721f0c01116ed0f7e11b84ca87b312e430e43b1952e06ba1d7c3911a79065e1bb8196875b11441ab43ab838a20ea1d0c08316a50e1600287c2870700040d08189042e05da03ac5a700ea168a1bdc0050f210de648f81a102ee14440ba436d8466132a1b4c28f00590bc6178861e868712641ba409d813a01741a18a8b097e28621abc2a112690d465db8011169d0d3e1198c48868f064410e434580222dd21a1ca8b013a018402e433d811e0234495433389da105c2e7432785f6152c213432581062d4204ec275082e027454240dd873607a408680dd00d503ee07d8210813b062404e80e886471ce444a4313832a0872184c39907160102175c22f05d50c06237836285ff055418c8153063a094c06342e5872202ec0374047808e0992055c08d01550b8e046808317f502ae0478c6a807f02ac01f814d011a0a0c04782ff18d50a0e046808b184105360468c688157023c05582e28263023c621412f81063012055c0ab05fe0c24276814d05060f8c119850302620ffc1e3858b041e11340978c9c8507052c27c830a8297022c60c40ab861200fc05584f7188104c611983e309da140c16c8cc2815700fc18483c518820c0404184f9026232241f18283007e321419782e50582052c64380ab17ba15541c1897685d70bac107430985760c220a6c08b02990c2611683088617022c61743098606022c01f8301029a113c1ae835b07920de41bd83690d660fec1f386a90106296c52b8696860b023c61443038106023c6014301810630020a6c08317e1052e1d6855e8143052c0a680a080b301646bf80ee85ff113c1ae83330d650bae438821c85d3020c60a403f811e00fc171c01900360b8a173cc9309f2310a171cc5505bf0b045ef42db992613d4647403f811a00fc167c01900362f341608c4c824f049c16782bf85aa) (q (ReplayFast.packedGroup 6 0xd06152847a861313dc1c14065811e01920eec571061100de04780368067023401940f181aa03c20ccc1dd09da066219ac0db18a50cc60008c53188203a464241ed83fa01fc0f6405984be016205fc33118e602fc61e4327894a0c9a198c331045e08c46084331869e2fda193c41d06620ea4190c3f30d250bc625c82f0863b181c25a86028633064c5c4819116d10be6259845b070e0102138c2b114fa09c40da405d88b20fa41ea4021950a2a2c20b827500ba0a74075851905f217442a5802086230dac29842cb867e2252135c5550a5908fe2dc817883bb00340ee40d984da0bd406c802e8097048c02540219516105c01084270ba108860da860509321da210bccfd0ccd064e5ac8c45032630d2080c4170ae204040a441038dfe34b207fc2cb01fe0bd408140cb8246032a09cc3e307bd040e147802e80fb023c03e4101885a0d7c1da8d43011e04dc0688139075e040422a810283bb18e4041826d047e026a0e5c3970395066611f8198830b0ca46794129833e09ac0c240a983c60c6417d847704ce02a430e83d9074e134413781291336179c27c824108fe1222054c2b305f6099c05484770632077411e802f1362085c17a41dd844208940c1831081531c0417d826703ba00bc11e819905f615cc05484f10972142218cc2fb04ce07e401782d7035a00b423b822104de157430383a684cf099c2434311800226b2163c577058d0c260008307881a0bfe1ed82fd87ae34f41da84b3091610b4020410b8596042a177c1c109aa00ba170c4390bc503f627b80fd09e50b4e119896e858f0acc11282c7044d0b3625f84dc858f0a1c0db81b5097a00b2129c28704ee0c3412942bf89de06d40d98179087a07ec0bb40f58676039407a835283b7018c0ed806a855f06540ae4281836a06cc15682a70501029e20b827501ce029c2e7428988de115a140c1d7005d08ae0f1822b0469017e10f805f036909c6048822505c200b2099c5771a9603240994263851200ba12ec4b307450956217804084a30b3410dc2af005d07c62b583eb0c7903660c582f9051e038c075843301ee08fc06c417785960bbc017409b82f205dc10f81f101350076179801c840f0b0c455846f056e0142100c0d5005e07fe15680ac83b70ee4103414f8766103c0628391071a0f540a7810283ab04ec07141cb871201020a2c25d028906fe644844f185d06a609d810e834f12cc69e402781ca03ac21b8026834b04ec07241379a860344207806502ce12cc09b83b508b201020a9c275082e054a0bec4c105fa0f4c067861e82af0ac41134155854e0afa0a9cd3d0676062c0c4815306be146401083270ba1054e2688439004217442a581d482a305445be823716950546118822f16a904de1eb828107b504ae113822301fe0b2c017403789da03442078036803b00741b44121803a076a08cc01d03fd032600e80c8821700740954103803a120a07ec01d088903ee00e842081e300741d540e9803a0de206dc01d037d033600e817c818f0074184407d803a01f2062c01d020501de00e8076817700740e540ad803a13ea04fc01d060d026e00e820080df00740374071803a036a016c01d0059019600e807080bf007402f4041803a0102017c01d005d00de00e8d3d09660ed41eb80fd026d00ce1388478806304ec472802981ca009e14580f6804b113c666402382321ea2010c56f0b9d007e2bb82b3044d007600e80210036005c00f809f13c227644f780650722008c1bb89f112f627ca010c01d019a278c00fc01f003a03340ab8155004a009c010801500261c3c553815102aa007404680e300460ca4066809f09ae0c7426f8321034a06a427b8d0b08ea00a410d84f2803f27ac00e80cd013609440188329003e00740468033000d00c64f58037003a0334018401f93d600dc00e80cd003e00c60098aa6803f05540a8801d011a03940188329000e007c19a8065094e27aa04dc49b003900ce0a88155003a0234072802302ae13a426f806500c60cd400f80bb098e06b41b88032806f00641978037013600dc197801d019a055c0a883110036288455f806500c609541ca837703a22adc4518ac3056603c204dc01d011a127a01bc01d011a12ba00ec03713ce007400a8ac8803b00dc4f380c5006e026c01b801d1416135c0ab815109be0b1c0318255004602b4000808b04c611cc0d3401d806e2b3426b815702a6137c0aa80c70116023c1fd8a7515a211cc08c844f0e321d2c00e89e6818f00dc0ab8151018e289416380ad04a9031e01b80e914ea031c25540e981d2135c26f80f901f611ca074c037159a05440aa80e914ea03941fc810b00461acc568410b82a200dc0858a9f02ae0b1c090425589ae055c0a884e900ca018c0f4839c821700dc0bd810a84a3004c510412189462892085c0ad098503ee01b80c78046128a062c0bb0941026e512801113cd00de063809b004600dc062801113dd03160ab8151058e28b201bc09b011e082c18e81510622055406280e48067055c0a980370f8a1cac019887481d305440a98110818f026c047820b063a0544188815501ca038c208827705a61312062c0e3082209da04dc09b018a082c07484bb024203ec08540c581d2026c10580c5000a022c01f8d130215031612880e9018e026c105815102aa09540718275018a0c7418c83210622) (ReplayFast.packedGroup 6 0x6240ef82a500bd07f604681fc841308244de422b831a03fa104c2c105cd03061c080c081ff24d414d83b0807302342bb826d01fe1c0201ac22b006a08d40f1833b041200e42a742cb85960d9a064c5670445007e064801e80b310ac02c436986fa03021b3c33b07f2250217ec40f05fd032606480051a1503262bb82b301920892068c40f01a2023c17e4353806e33c21a7c3290f21039e071843101cd0d1e04e80068153062c2b980a9080d07f62b9826f03f90d0e0c3818903a2096445186f900890bfe2b5808f05fa19a204ac0950af2103c17f433584da1222199c4f901990c1e2b88306844713d434a40ff81fe088a019c2b300650c8e1b183b3068507de20781f684ab12c412a41d983b2314a18cc4b7008105160a280e48053103c0478028861b105c075430b8af2025417f4029805203aa0a4c14918fd07be1ed83d50ad607ba178c00b08850b46240802e849b0b4417888ea832b276c4584193876a093419d418f8632064c0c7819518ad082628b820885ef117c1a742e797720b660088b5685af07d401742c990fa2f2a0c7c18f032509361a58040839f0bcc176830f061a073c0d7419d833a067c01740fb833a067c27c80fb049a00ba15ec97d120a205215dc01316e1076662f844d18a905de0ec81e5005a05dc0da42a583ae0a9401741a78826069a01cc03905ee34f2127c26d0205084601184ed04f209c20fec1fd044505960e481b482570b5c2b141078bae16da081c2f5004613b4095828f044500fe119803e810f00445b34047852a141201fc20f04b2062c0c481d1031a0c8c6964023811e008c15d8017020e040c083803f18a2011c62c80c518a6207c043414d811630c2083c14d0422011c01182bb0116041c0b2824f04ff00445c5424f82f60e3c40f824e84d700445c2421980222e0a108c21102f6011c10c806f049e036c045881f1859093e0238335190d0866023803f01b631ea108c04702cb036c6484047808e023c043c023057600445c3404782ca011c0458211010e053401182bb06ee0e040378c26810f059404380478106011a043c39d02ca053404182c9103e08640438c40843305940a6821580de0ddc108cd2d03a201c2106c013171d05961cb839502ca085462d84f9045a30d20b2c84b09da09641f182330a060f1c21f83f9042216342c5829b0c1617bc2ea85b10419053601f814d18fa02341c88083059208cc10a8c51109608441168259053630fc0c48165036908560118017057505360468391007e13e416c8c3e812f113c1b940238582025c011808f18a9008e04b8103012e008c01f8127903e3142081c08b1839025e04b80ab072a040c1a3808f0206025c011803f000a000463b82e7188612146488353053614340da8ba903720c42081c09706d213dc09880970156025c081824f042a0c0a081c14d0431025e04b8103024e0e5c0a6c38306d1049e04b81910106023409341038046207c04b8103072a064410e8282824f0b2410e83868207025c0118103024e020c1648503145e34fc226818f029706e41b88b56824f0da427a830a8207207c0114097812e0a0c0a584f90206022c0418c2f059208cc169884b07c6162c61882590baa0cca081c03f074d025e011803f089e207c61f84f9010631f428182c88047008c0a6408789f2040c1f18c8880470e5404382e50116309c1358c8700aa025c116837b09f213dc6448369046615541608c531096084412f829b191614340db81b515162e9c093827f02da008a135c0dd010d053604382e50299021e01f84ed18ea0e7461f84f909ee31f463c808b184a0af41c88219010e0b24135820518f509ae2aa8503087e11441b18d0919020d9c1bb826b0c4614fa15ec03f057a00fc612839509f231f41f184f918fa08cc661829b014a14345d243a7811630921cec2d9072f02341c842d9810608b416442bd811e31da15dc08d072e2f741c8803f17b60aec5de84f917ca13b4047808b01062f7c5dc82c9057a08cc1f1850319860b645f44397807e2f6c047808b1772207c5ef42bb811a0e4415d808305d60b2215dc2e5179602341c882bb032208741cac08305910aee1b484f505762f921c8c38707132f340088b7082070f1c1fc833b1a7a0cfc1bb810311290e1e055803f18ce0b94634881f05050b6e5ac8011177908de2278502843300fc1c3410781b630b2023c36909ea13dc164810704b2011c623808d109630ea023c10706d213d41648047011a0bac6384047859208dc02341bd811a319a023c00100e20b040eb8d3f037206f40da8219174222f402342378592085611b8214849f00dc16d410789da00141b48189020e093c0c684f5059228bc046822d18e1093e1b484f509ee00fc61f813106761564127438798ce025463b42c986060e1c5fc803f17fe005c5da82e51802207c164438785822ed40088b4c870b005c5da438389ea00fc15d8c7c86f72ef41728c4086f300445f24371823e2e421b4c36917c200445c44369807e31e41728c8506d2022c6154369807e31e4047881f191d0d4e0558cc306050d3e22a8040855f08c415741fd81fe089a0fcc46d01d5013e0fc81fd009d0d362478620829f023c0a742ef838a0bba018c08b006104de047813681e30034078405d810a0172065c0850195008604e80208097002402541578122055a0d2c08b0349)))) (q (q (ReplayFast.packedGroup 6 0x37662b818f06262fe405c815b173d02e61948d62812f2da4032c2c1015e025c1aa881f0412004406d8be1105601940dc83f9023e25045f4409785822d1404b8b3f01b602e45c540978582036c04b80af06520bac40f820900221a3c5da4097815e0ca45a28b8b012e0374347820881bb0bac5a640af81ba004c05740dd804e315406e802705bd037600880ae81730dac0d840af804e2e1a04ac1db030d02260f0813b03b500ee1f1803a81030fe4063405d86d600aa020c09f036d00ee119885c806f00bc01ac1df0a3500a61c0892e804f02542078035075e00a401b8027184d00a62078035034a34f419d83b5073210ec02e8040804f020401b8029027e023c1838037010200a41a98027065202bc1d88089007502be01b8c52810300dc0408395011e0c1c01b802706a602bc6258ca305320372057ccc700260a845cb4081806e02040a08c4e8103009c01b83530282318c61b829918c100ee12f80b9198d00de04a8037057600dc0bd8101006a023c183840f065204ec05781a511ca0a2c13b830f05e60bb4035806300760e2c0404101811e00dc1a9830713660404009825f171d040610982a100af004c5c84037881e0c2c02b835506a600d40478307081e04340148c5f18b23174626802718b600dc312810704b2239460e82a10201009e1a9808f081e00d42b5866903e20f5c0d38a230276009a014c40f006a34f40a280e902ce247c00680610051031e0d288e50516073c13b4057806a103c1a9814118be31345b48057006f315c0b38d43018e0ddc02e803680af30d41578c5b0626015a02ec05d00610516047840f006a34f419d835f07321364216843b034a1ac20a0c2c1006904fe1ca8c4e822b002c67640b9854202e2044c08919e50406312831a81bb040465340b9994a212c60b406581ba34f201ac065018a00d405c8bdc81cb00445ae40b980ca031401a80b9002e00445b540b981b6019608a80650002103c19480b881a301c40cb806e80cb000420783b511e2350c1c680e508d6019417b40b981a20ed46a1813f074607dc25f80b903dd04fe1e88d3d076a097209bc22f021104be170851c822b023c6914103819a008c0034037925e082201ac103006a00dc6a180cd06ee1adc5cd4035812a0bf4080803502062f9c5de8bcd04be1c1c5f24103802e00d2032c43b0289015e0f88bf8806b0d4c08082c900ae0d546a1840f076a0d7c01a84d10745015e02b84f706aa0b240d081eb1336061c074800d03ba22f46a182fd0052178c18f85490a39015e0328056815309bc05440d9811a036204cc3b50131021e133808681eb0ca41a3404f862e013a053c021014d03960a78d42810b021413e40bf83be0a9205ac0850779000e00182be8137008c13c404382b2010a04cc08301e9021e081809a80b309ec02c4057812a02641aa840f011e034469e83b505fe15c41bb8087017e09741d1820903ee12fc0f78cf901ca03cc12980b504ee0bb402b8c4d125e30e41188c64810f02645e580950132021c2078d3d06ee026408a8209125e0f9208ac40f011e059c69e81cb05fe11640fb8497022a0a6c62d8cc51869026604c8209081e34f41bb812f125e2fa2097c40f1a7a0ddc4978011172102661aa832d0126001c06d840f1a7a0ed445e83a304ba0a0409f8111013207da089c15704e20bcc53e40dd876a0e8c268835e817f04dc2b8840f076a350c047825d074607dc09f81ef19f2039414580b504ee0bb40894067882e2a140d283b504ad00f6194848507361eac0f4855100ce06cc1e0803d0405010e00d804306a6270a021c9c50036050405f815d045a0dec021814102aa0574097819102be004c0c980dd0741064e0118005084a150c689829b198e10a20afc44f06ba0ddc1e583f906e20a2419b8207067e102c4ba412f845a04ba0aec04302820574009829316e105760468c6c82ab0504021838302aa05740c8821d00260c920aec2e9045e0a244b78ca082ab0e0c0a08013011a2dd20a0c01b028205540c8801302ba2e0c3fe815b167d05761168b4c82ab010c0098b8882830b1c15d410f80262d32021c10f0086004c11682b4821f043c19e8042821f010c1d4801b0506008c00281bd05c6342c1cb40bf81160822021c0bf0756010c08f81b900262e34118815e817f006c2b482231385010e00d837b0756010c08f88ab026625e43fe8563023e22ac15b815505aa018408a83391a7a117412a4043821e0eac08f88ab06f60adc0a08043026602fa0a0c5690446050205fc01b017e05720a0c01b07222ffa087c01b0756047c455837b056e04cc4bc80438652001c007804302820454087845d00c2064c19c8255869209520cac13b03290506233814102210eae00d89c300ca270c1d583290f220b1c0098b77173208c40ae43b180262e521d5c01b07520824009881f17050ea61c1839c874f006c4e1439d80262e121cbc3290f22113c2818c70872b004c5ba415d82ba083a1c8c22f043a05fc107415d82fe05721c7c00913110d3615b88ab08c2047a144c0230845081e0418c0a83630e041ac412b869a180a090c1210361012618082890092047a08bc08b08de0adc455811f022e04ac09e8206870f2efc0628bc48707006c4e1837d85ca0dea0f6c1ed03650dee00b887e86e3020c5ff42e7871a118c684429383222a5c14942358316) (q (ReplayFast.packedGroup 6 0x4041448cc50e0e0a6c12c81b7061a018454540a598a602e4015c9550055028e027807301460a240528c5717f20c4c5b440a582b2063c0ad87fd173d028e0278081015e05646298c57031e0b2c62f408180fa013a039c159008e31340408073006205640238c52813f08b45fc408180e60564023807d85ca0b22039c159008e013a02cc4510809013e49f8c50802f0e9c1be839d009e004c1d3801709f20ca46998027167e2e1c02e8b90809f0ccc00b4041856e23841a64033838a01ca00fc01f038a010200fc0e502f1005e081810f002e013c04f80cc802f005c1be804e802f007c027807d002e13dc00d8c7d006602046338233014a016406340818102319a019c3e306562e8c119811f1a26028a00bc0bb00fa264401982330036005c052c3e3014a309200bc04f00fa2644019801b002e0204063c2b7058611bc455832301ee0794028401780b208cc16e8017040a2eea02cc0590103020464040a385a62eb2050c29502e501f603e80ff130901f6476804f003601f400f8c670466320442584cb04be0f740a4405986020b0c23782b71156152c063404f80b2013c0664059873a014c050801b0226028c02c836b10960d6412f8377192a2a2c63b40a3803e0aea050c01b0226007c5d08ba900260f8c11985030e76212c2c5849d04be096c20f80a30806085c077405987c608cc281873b06d6212c2c58441088e0d6412f801302fe191c20f80a101460c8419380590ab6142a07fc0270177006c4c3409f80460bc2027c4ef00461c92019c993003f013c1598341003e13e412081e7016e341c00082f3013e098c09a401f809e15dc1a082b301fe02ec00f80330c3e0dfc18e40338066013a00fc57706820acc00f8023044a08ec0b68120803f15dc2798005003d02ee17d8d068137002c05d404f809e15b427c891d022627141ce804f048213e408a80131722017459f404f8206013c1c1811c80f304ac5a6404f8016071c1a080cd0046084404d81b300f2013c08d411d825e040c089811d08a60f244468013170a2cfc04c8b90823b0d0408182b1023a0dea097c113138904ae5c68b8307fe2e3a08fc58d0c1a2eba08dc23b005d044e00d8112822f2284452836081bf2d0c00a8bce80d7008c035409f838205d40fd81ae80f304540e384ed09ee01e40b84063813e00bc0a1806280d700342dc406380d6037c0314113804e270a05dc0bb02e9040e1d3832919b90106128804081ff04ac30440b5827a02d2072c177036503460138c8e8153099c05440a7811606a204ec00b0205021604e80a680630564018405f80120212007c159001d011e1608021801e017c007808d04da1c0c0c482f501ce011c01081aa818b134c1ba40c1817e087a010c26d117a08d2007c00f00420a7a032c0151681008600c800f80ca03fc06d80c1001e0f9c057400f8182019400780e5018a00441c3806f06ee01c40e883fd1a5a00845e140c596c201bc1bb807103a234b44518b5f00422d8a060c00f00ca0fda04cc36b0d1901960328bdb0432019604c8065001e03045ec8bd1004e0f9c5e940c197b203145ea80d102a62f5a04cc1170226026403280c08227044c04c8065002203145bd80d100422dfa089c113022f009c03283e08227019404c81130183030400880db16f503060608344822700440628b79042a2dea04cc00f00ca00445c04065801e044c08b806501322f7208bc0c517c62fa408b80d100422f9a08bc21517c1044e0898011022e2e12089c00f0226031413f411380222e440688153171d02660108030801f0e24088800f00460014699813f000a008c699801103762e32007c00f05b501265f68d2d17dd003e089811f013201c40eb81df00920b9c50c8443001e046c16b411f8226047c032834f022e06ec5f5406580ca2f7208fc1130132066c08f834f0022054208fc22f002201945a84113813208b41a84099823e044c09782e700e2012450c813b013204fe0dd8be4827706ec0088099171904be1358bdc8133112403881d703be01bc0fa8099005e1024154861b05f2014208fc113022f054c018411384322f6a048c12f0a3d00b62bb82b3011a06dc0da8225044e0794143802c80bf0ac4048826d0e0606240ef805e82230b6c16081108127009c049411196b2004c61a410d892211c2072c0e5178103fe5df801116b502560f080948127024c23584dd079e0ecc1d284cf059a12dc0888375024607ba07bc3631a120ecc27183a481bb15b408940d7917a00da063c1f30441025e26880f6811312cc13084748093012408b408187c60db2022c32b0d1d00c6040820d01020224009808104be010c0bd80af04160ca45c8844d06f600f45c5804506ae0fe4104816700621a3c06340898102097c057817b031e0dec01e801300862e445c5844d01fe07440c040818112082c5b48097015e035c62f80111796037440f82090102250206ec0af01ae317c5b48329103e0824008868f12820d9c5e583f9069600c206bc0af069e316c118881f041214cc08f408981b6025c06e80af0376035c40f82eb041200440448c07181a302c5da844d06860784115408986521a3c08380890aad041e5f4805d1735035e06b834f06f1037604b8b8f01ba036c5c540dd815e0ca40dd8b8d09ea34cc5c8844d068606341b980ff03c22d1204bc09700ca0372080c0111795) (ReplayFast.packedGroup 6 0x960358038804700e401a800d004607140124029849a00a440f82d8805300fc5d98bb100522e7201fcc290132325a011c039001a00d4011800901aa00da011c31501e6008a01ac00900720354122824b005e00d40044039808e002200fc4f700720a3422580bc803b007400f800880030004050403b8002039a015c00103f10096000823e8047000406140078002001a00fc01f004602c404080511239008e0118025058203aa012c04700aa024c02c402380460b045ef801918ed008e023802701b60b94037807100460ddc0e8805900f6012200fc01f008d00760048047003a007e011804c803b007c1e2804701c600ec0408025003a00aa01ec163038a03b40174025808e00ec040801f007e00f4071819f018e009201fc3c5008e00ec04080e3003e0f4c0118074807b007c02f4039833e00e201dc0bf008d009607b8be7087e337c5ed401f808e036c172806f00e20ddc0e8802501f2016403d801f17c10096023802305ca01645dc402381760072004c009009d00862768020801f02b4023400980fa0004629802718aa0cbc0048b69001e10fc22781d9183a0214020400f865e009c62a8b69002200f462c8bcb001e3074672804a80130004629802718aa0ca4197800716d2002c0888061189a004401e8c59001e002460e401f9a5a2f8a00ec201054e02b2002c161031200740c34001811e0014000801701560c141818131008608bc0848c96800300040478c55000b001400f8023004a0b940418017022208b41c24025811a0aea011c08f002e0444021808b08a60b141ce401f800200140458c1d003e01f4629401f865e049a002c001009e006c000808b011a001460f841b1846005c1168c1a800b0004041808d18ce2ffc628801700e604dc61f4001803e022c046808f000230846358c6716e2207c63482e500222f32000c01f008e0004074808b01b6001402c802300de0b94038837717c201b45f140238046038c04780470116016400080db01d2020c5ed802b07a6091c02240058116023c00f8083000a00946128bff18ee31d411b8c7c804b0004047804701d2036c00f8005004a0c0c0688c93007e3242012c00101ea011c0ac80e902f6020c0128c010662322c01d8c88804b020c04582c5103e06fc5f88c2b00760532002c08f008e018c0458005184a31dc63a802517490016011808f008e018c041808b000a34cc229806506b60b141b58ba880cb309c6008ba7080a323200fc015003d018e01a809a8057011c06a80af00ea07841dd8062803f023c0238001065e036c06a8083011602340118005170e2d5c5c58401170a01645a2806507a6007c1238078801330d40998c5f00122fe409c80dd18b50026004802a801f10046288329089e14d4043800f186a02744aa835a810f02341638c5f06d2049a030c20b065e0184042c011007901ee06a804d0342021405c811700f6266c07781b4810b03f40d080d5015e014414680b1022e147203dc1a10a3a139c14680ac80b30164013805e80b3013406680cf00e2077c07880bf00222e445b88b57170e2cfc02c8b4c80eb03dc044836108fa1234062406597222dc45ab8b8717160eb45c7867700c9017e00c8218809b013405f805f009a0b04276807517b6009c0104075809a017c06784f900222e0c5b8802700c9017e02f804d058200640754065970e2e345c8814716ad017e02682c109da0064010404d809a005c027404d802e01f2025c12d06720f0c0ca404598fa31e45ff8c77007631fa001c00302e900e6146851c8013002403280390096011c1b280f080730194022838f0246002402f80cb0072070c0e4802f050e0924072804d04720fb201cc05f008a034c01c849306dd012e0328123001203cc03a82a7005e070c082804b00f607b203ac0f300ca0594142802e80cb0ab405a403980960efc0694021804213e401c8085054500e601c8bdf0546008427c8be509ee008c5e68be717c200ec0c28bb480b7178c05e403983fa00e45ed80210332023419a8be5048610d41ff80648073093c01080390146099c02d8075047a03640d0899b0202247a03ac26d00ea00840c48163010d01d6010826702f205cc00080750182062a03ac0210342063401c805b041609645f280fb057a2f8202dc0a304ce15b412080b30152016c03a85a3085a125414b40a982d61a0419d40a384ce028c05440b384820684184891f016606b40f340a981fe02a2081c1cd0a420e8c268831906bd040608c8090810f023404340ff84de266a07dc02117ce02a45e640ef821605ca075c29f004e2f6a05bc19f016d00f6628803d1795038e06680468143038c07589a705220282072c08b03a90296458850710ad020605c80810149033e06a834104ce0b4205cc04703c60e7c0e980b1036e135417782670571026e00584f9048e03ec04d402d802e010c01682da8163011c1cf81e3036e139c1db80b0814b02941cf81e3036e139c05c84d505de04a427840c783c2068a05fc0af0177067c45a40af81aa02ba05cc3b70aa501462fd85f90bee0142057c0af015902de1478172815f0aa410d40a5819e0082051c26f016e02fc0c5409f802e0442040c39308ca3422039c017187e010c6404051836e342430284d500a1003e039808107a6003a040cc4d00c3316402780730102028c04f80af16d2029462f834f18b6))) (q (q (ReplayFast.packedGroup 4 0x84c1678c66803b005401580090072035401781df035e0bb403b40158056002401c80d500790046004803901aa099c1a0802f03be0aac0768163035d002e0058039001200ac057400b804a008c01c800b002a00440838bde802b008c00a800903c2009401c80d501b6007c2af800b003a0254052817d08a601a4019802918f632441f38c9a80672eac64c8099185500a62aa835d137214f445740258046002400e801105822f7200fc039003e0022011c00901b600e4005801d170a2cfc5c38b8b00462e2400fc1a1053a007a011c36b06220174429814a803f002406d80210072007c00480db007200240d0802101aa009404880230ac1007e00f80b6804b002401c80d5034200cc06b402389c20f0402d402180120b0401c84ef000e05a40c4802301b613dc00e8103076a038401080ed004a09640b781b50536002c27c800d0176084c1408345004e040c26981cd08e600a41da4023801200e4277800702d203b4012818904b205bc0da829b09f200341098c67002a008a015c009017600e2014c02709da00ac13a80288043009c00482c100410096004803901aa099c1a0802e80472d345b8884b1719003601c800d0012035401181c7058209940928025048a00da012c039038e00240b8807f0339008e004803900460094078863903fd) (ReplayFast.packedGroup 3 0x24005401586f60002008c0090002005c00d8013000e0014088801100622dc2008c39d000100260078009138a0002004c00900020df4000839d00120f9c000802d00ad003e0898000801b239447080a7082a0432005c2bb00010026001800793860002002c3830001000e00d8001800200e4004802101aa001c0018179038a002c03b40038002008401c8009000a000a005c26904e600ba000c021001200e4008800b002a00042ab81730452062412c8027041e319c00c80de80030024015800f0012007c0c181e10072007400a802b0042003415380010076025c50c401f801200540058027002206bc14d818b04b2)) (q (ReplayFast.packedGroup 1 0x4c00080530006001c00882e504120024000800b00863314383829b04b2003c006401380020e9c000801100262d5c1bd80c900cd002e04f80008013) (ReplayFast.packedGroup 0 0x8005073a000c0038009103e04bc0004009802a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24983 : (runProg 6 (evenMask 217) (s24983,get4 s24983 0) p24983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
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
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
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
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h34 h50 h51 h53 h54 h57 h68 h69 h75 h85 h98 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u153 := (R Z3559 u200 200)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s24983 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z5259,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1238 96),(R Z6026 u68 68),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2211 u11 11),(R (R Z7249 u34 34) u98 98),(R Z2211 u11 11),(R Z2211 u11 11)⟩,(R Z3152 u117 117)⟩,⟨⟨(R Z405 u68 68),Z5492,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u32 Z1430 32),Z6324,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2351 48),(R (R Z7740 u34 34) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3510⟩,⟨⟨Z634,Z5707,Z634,Z634⟩,⟨(R u32 Z1628 32),Z6590,(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2646,Z4648⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5827,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1993,(R Z6838 u68 68),Z1993,Z1993⟩,Z2959,Z5064⟩⟩,⟨⟨⟨(R u3 Z148 3),Z5293,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨(R Z1302 u81 81),Z6118,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2249 48),(R (R Z7434 u34 34) u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3210 u118 118)⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5560,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1485,Z6408,Z1485,Z1485⟩,⟨(R u48 Z2404 48),Z7806,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3656⟩,⟨⟨Z697,Z5742,Z697,Z697⟩,⟨(R u96 Z1655 96),Z6652,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R Z2678 u115 115),Z4789⟩,⟨⟨Z1019,Z5852,Z1019,Z1019⟩,⟨Z2026,(R (R Z6982 u34 34) u98 98),Z2026,Z2026⟩,Z2993,Z5115⟩⟩,⟨⟨⟨Z289,Z5372,Z289,Z289⟩,⟨Z1342,Z6164,Z1342,Z1342⟩,⟨Z2300,(R (R Z7523 u34 34) u98 98),Z2300,Z2300⟩,Z3264⟩,⟨⟨Z505,Z5618,Z505,Z505⟩,⟨(R u32 Z1531 32),Z6444,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2437 112),Z3832⟩,⟨⟨Z765,Z5765,Z765,Z765⟩,⟨Z1828,(R Z6731 u68 68),Z1828,Z1828⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z4901⟩,⟨⟨(R u85 Z1122 85),Z5869,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2073 112),Z7087,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3032,Z5146⟩⟩,⟨⟨⟨Z346,Z5409,Z346,Z346⟩,⟨(R Z1381 u11 11),Z6208,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨Z2333,Z7609,Z2333,Z2333⟩,Z3395⟩,⟨⟨(R u75 Z557 75),Z5652,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1577 32),(R (R Z6540 u34 34) u98 98),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2481 112),Z3882⟩,⟨⟨Z920,Z5801,Z920,Z920⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6802 u68 68),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R Z2890 u118 118),Z5007⟩,⟨⟨(R u85 Z1186 85),(R Z5970 u68 68),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2142,(R (R Z7131 u34 34) u98 98),Z2142,Z2142⟩,Z3078,Z5189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5263,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1245 96),Z6050,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u75 Z2224 75),(R (R Z7254 u34 34) u98 98),(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R Z3157 u117 117)⟩,⟨⟨(R u65 Z441 65),Z5505,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1444 96),Z6344,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2364 48),(R (R Z7745 u34 34) u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3536⟩,⟨⟨Z651,Z5720,Z651,Z651⟩,⟨(R u32 Z1636 32),Z6598,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z4712⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5831,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z2009,(R (R (R Z6842 u34 34) u68 68) u98 98),Z2009,Z2009⟩,(R (R (R Z2968 u50 50) u57 57) u186 186),Z5068⟩⟩,⟨⟨⟨Z158,Z5305,Z158,Z158⟩,⟨Z1307,(R (R Z6130 u34 34) u98 98),Z1307,Z1307⟩,⟨(R u48 Z2260 48),(R (R Z7446 u34 34) u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3225⟩,⟨⟨Z488,Z5565,Z488,Z488⟩,⟨(R u85 Z1501 85),Z6416,(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R u48 Z2408 48),Z3708⟩,⟨⟨Z720,Z5746,Z720,Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6670,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u54 Z2750 54),Z4854⟩,⟨⟨(R Z1040 u68 68),Z5857,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u48 Z2035 48),(R (R Z6994 u34 34) u98 98),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2998,Z5123⟩⟩,⟨⟨⟨Z293,Z5380,Z293,Z293⟩,⟨Z1349,Z6176,Z1349,Z1349⟩,⟨Z2308,Z7536,Z2308,Z2308⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z509,Z5630,Z509,Z509⟩,⟨(R u32 Z1535 32),Z6498,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2466 48),Z3861⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5784,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1850,(R Z6746 u68 68),Z1850,Z1850⟩,Z2823,Z4911⟩,⟨⟨(R u85 Z1129 85),(R Z5874 u68 68),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7094,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z3044,Z5160⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5414,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u75 Z1394 75),Z6224,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2338,(R (R Z7689 u34 34) u98 98),Z2338,Z2338⟩,Z3433⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5679,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1581 32),(R (R Z6556 u34 34) u98 98),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2485 112),Z3886⟩,⟨⟨Z925,Z5809,Z925,Z925⟩,⟨(R u54 Z1932 54),(R (R (R Z6808 u34 34) u68 68) u98 98),(R u54 Z1932 54),(R u54 Z1932 54)⟩,(R u113 Z2924 113),Z5028⟩,⟨⟨(R u85 Z1190 85),(R Z5988 u68 68),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2169,(R (R Z7136 u34 34) u98 98),Z2169,Z2169⟩,Z3105,Z5203⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5267,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z6074,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u75 Z2231 75),Z7262,(R u75 Z2231 75),(R u75 Z2231 75)⟩,(R u54 Z3166 54)⟩,⟨⟨(R u65 Z449 65),Z5540,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1451 96),(R (R Z6364 u34 34) u98 98),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2378 112),(R (R Z7750 u34 34) u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3589⟩,⟨⟨(R Z666 u69 69),Z5727,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1646 96),Z6620,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2670,Z4741⟩,⟨⟨Z993,Z5836,Z993,Z993⟩,⟨Z2016,(R (R (R Z6847 u34 34) u68 68) u98 98),Z2016,Z2016⟩,Z2979,Z5072⟩⟩,⟨⟨⟨Z247,Z5310,Z247,Z247⟩,⟨Z1316,Z6140,Z1316,Z1316⟩,⟨(R u112 Z2274 112),(R (R Z7451 u34 34) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3234⟩,⟨⟨Z496,Z5580,Z496,Z496⟩,⟨(R u85 Z1509 85),Z6424,(R u85 Z1509 85),(R u85 Z1509 85)⟩,(R u112 Z2428 112),Z3760⟩,⟨⟨Z739,Z5750,Z739,Z739⟩,⟨Z1770,Z6698,Z1770,Z1770⟩,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z4865⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5861,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u48 Z2050 48),Z7018,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3009,Z5137⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5389,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1354,Z6184,Z1354,Z1354⟩,⟨Z2314,(R (R Z7588 u34 34) u98 98),Z2314,Z2314⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u75 Z541 75),Z5643,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u96 Z1549 96),Z6506,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2473 112),Z3873⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5788,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1869 u68 68),(R Z6756 u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R (R Z2836 u115 115) u117 117),Z4932⟩,⟨⟨Z1148,Z5930,Z1148,Z1148⟩,⟨Z2121,Z7120,Z2121,Z2121⟩,(R Z3050 u115 115),Z5173⟩⟩,⟨⟨⟨Z359,Z5453,Z359,Z359⟩,⟨(R u75 Z1402 75),Z6298,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2342,(R (R Z7694 u34 34) u98 98),Z2342,Z2342⟩,Z3439⟩,⟨⟨Z591,Z5694,Z591,Z591⟩,⟨(R u96 Z1602 96),(R (R Z6564 u34 34) u98 98),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u113 Z2518 113),Z4212⟩,⟨⟨(R Z930 u81 81),Z5814,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1972 u98 98),(R (R (R Z6829 u34 34) u68 68) u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R u113 Z2933 113),Z5056⟩,⟨⟨(R u32 Z1209 32),(R Z5998 u68 68),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2185,(R (R Z7192 u34 34) u98 98),Z2185,Z2185⟩,Z3121,Z5230⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5281,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1292,Z6092,Z1292,Z1292⟩,⟨Z2236,(R (R Z7401 u34 34) u98 98),Z2236,Z2236⟩,Z3181⟩,⟨⟨Z471,Z5554,Z471,Z471⟩,⟨(R u96 Z1458 96),Z6388,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2388 112),(R (R Z7758 u34 34) u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3617⟩,⟨⟨Z676,Z5738,Z676,Z676⟩,⟨(R u96 Z1650 96),Z6632,(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2674,Z4763⟩,⟨⟨Z1014,Z5848,Z1014,Z1014⟩,⟨Z2021,(R Z6866 u68 68),Z2021,Z2021⟩,Z2988,Z5097⟩⟩,⟨⟨⟨Z267,Z5368,Z267,Z267⟩,⟨Z1333,Z6156,Z1333,Z1333⟩,⟨(R u112 Z2285 112),Z7500,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3259⟩,⟨⟨Z500,Z5586,Z500,Z500⟩,⟨Z1515,Z6436,Z1515,Z1515⟩,(R u112 Z2433 112),Z3764⟩,⟨⟨(R Z749 u11 11),Z5758,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6708,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z2796,Z4878⟩,⟨⟨Z1095,Z5865,Z1095,Z1095⟩,⟨(R u112 Z2065 112),(R (R Z7072 u34 34) u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5142⟩⟩,⟨⟨⟨Z308,Z5394,Z308,Z308⟩,⟨Z1360,(R (R Z6194 u34 34) u98 98),Z1360,Z1360⟩,⟨Z2328,(R (R Z7593 u34 34) u98 98),Z2328,Z2328⟩,Z3337⟩,⟨⟨(R u75 Z548 75),Z5648,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1573 32),Z6524,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2477 112),Z3878⟩,⟨⟨Z883,Z5794,Z883,Z883⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R Z6796 u34 34) u68 68) u98 98),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,(R u54 Z2844 54),Z4981⟩,⟨⟨(R u85 Z1177 85),(R Z5958 u68 68),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2134,Z7127,Z2134,Z2134⟩,Z3055,Z5184⟩⟩,⟨⟨⟨Z379,Z5476,Z379,Z379⟩,⟨(R u32 Z1419 32),(R (R Z6310 u34 34) u98 98),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2346,(R (R Z7735 u34 34) u98 98),Z2346,Z2346⟩,Z3462⟩,⟨⟨Z618,Z5702,Z618,Z618⟩,⟨(R u96 Z1606 96),Z6576,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u113 Z2557 113),Z4572⟩,⟨⟨(R Z934 u81 81),Z5823,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1978,(R Z6833 u68 68),Z1978,Z1978⟩,(R u113 Z2939 113),Z5060⟩,⟨⟨(R u96 Z1229 96),(R Z6016 u68 68),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2189,(R (R Z7217 u34 34) u98 98),Z2189,Z2189⟩,Z3143,Z5247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5260,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z1241 96),Z6030,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2214 u11 11),(R (R Z7250 u34 34) u98 98),(R Z2214 u11 11),(R Z2214 u11 11)⟩,(R Z3153 u117 117)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z5499,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨(R u32 Z1431 32),Z6328,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2352 48),(R (R Z7741 u34 34) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3512⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5712,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1629 32),Z6592,(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2647,Z4676⟩,⟨⟨Z967,Z5828,Z967,Z967⟩,⟨Z1996,(R (R (R Z6839 u34 34) u68 68) u98 98),Z1996,Z1996⟩,Z2962,Z5065⟩⟩,⟨⟨⟨(R u3 Z149 3),Z5298,(R u3 Z149 3),(R u3 Z149 3)⟩,⟨(R Z1304 u81 81),Z6120,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u48 Z2254 48),Z7435,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3211⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5562,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R Z1488 u21 21),(R (R Z6410 u34 34) u98 98),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2405 48),Z7815,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3660⟩,⟨⟨Z702,Z5743,Z702,Z702⟩,⟨(R u96 Z1656 96),Z6660,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R Z2679 u115 115),Z4803⟩,⟨⟨Z1024,Z5854,Z1024,Z1024⟩,⟨Z2027,Z6983,Z2027,Z2027⟩,Z2994,Z5116⟩⟩,⟨⟨⟨Z290,Z5373,Z290,Z290⟩,⟨Z1343,Z6166,Z1343,Z1343⟩,⟨Z2303,(R (R Z7524 u34 34) u98 98),Z2303,Z2303⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z506,Z5621,Z506,Z506⟩,⟨(R u32 Z1532 32),Z6446,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2457 48),Z3858⟩,⟨⟨(R u75 Z767 75),Z5767,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R Z1839 u34 34),(R Z6737 u68 68),(R Z1839 u34 34),(R Z1839 u34 34)⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z4903⟩,⟨⟨(R u85 Z1124 85),Z5870,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u112 Z2074 112),Z7089,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3035,Z5147⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5410,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R Z1383 u11 11),Z6212,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2335,Z7611,Z2335,Z2335⟩,Z3397⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z5658,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨(R u32 Z1578 32),(R (R Z6544 u34 34) u98 98),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2482 112),Z3883⟩,⟨⟨Z921,Z5803,Z921,Z921⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6804 u68 68),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z2891,Z5012⟩,⟨⟨(R u85 Z1187 85),(R Z5978 u68 68),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2146,(R (R Z7133 u34 34) u98 98),Z2146,Z2146⟩,Z3101,Z5190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5264,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1254,Z6058,Z1254,Z1254⟩,⟨Z2226,(R (R Z7255 u34 34) u98 98),Z2226,Z2226⟩,Z3158⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z5506,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u96 Z1445 96),Z6348,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2375 112),(R (R Z7746 u34 34) u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3566⟩,⟨⟨Z654,Z5723,Z654,Z654⟩,⟨(R u32 Z1642 32),Z6600,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z4720⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5832,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z2010,(R (R (R Z6844 u34 34) u68 68) u98 98),Z2010,Z2010⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z5069⟩⟩,⟨⟨⟨Z159,Z5306,Z159,Z159⟩,⟨Z1311,(R (R Z6132 u34 34) u98 98),Z1311,Z1311⟩,⟨(R u48 Z2261 48),(R (R Z7447 u34 34) u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3226⟩,⟨⟨Z489,Z5568,Z489,Z489⟩,⟨(R u85 Z1503 85),Z6418,(R u85 Z1503 85),(R u85 Z1503 85)⟩,(R u48 Z2409 48),Z3716⟩,⟨⟨Z721,Z5747,Z721,Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6672,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u54 Z2754 54),Z4859⟩,⟨⟨(R Z1041 u68 68),Z5858,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u48 Z2039 48),(R (R Z6995 u34 34) u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2999,Z5126⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5381,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1350,Z6178,Z1350,Z1350⟩,⟨Z2311,Z7544,Z2311,Z2311⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z510,Z5634,Z510,Z510⟩,⟨(R u96 Z1546 96),Z6500,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2467 48),Z3862⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5785,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1852,(R Z6753 u68 68),Z1852,Z1852⟩,Z2833,Z4916⟩,⟨⟨Z1133,Z5883,Z1133,Z1133⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z7097 u34 34) u98 98),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,(R Z3046 u115 115),Z5161⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5415,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1395,Z6228,Z1395,Z1395⟩,⟨Z2339,(R (R Z7690 u34 34) u98 98),Z2339,Z2339⟩,Z3434⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z5681,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u32 Z1582 32),(R (R Z6558 u34 34) u98 98),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2487 112),Z4124⟩,⟨⟨Z926,Z5811,Z926,Z926⟩,⟨(R u54 Z1934 54),(R Z6810 u68 68),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u113 Z2927 113),Z5040⟩,⟨⟨Z1193,(R (R (R Z5990 u34 34) u68 68) u98 98),Z1193,Z1193⟩,⟨Z2172,Z7149,Z2172,Z2172⟩,Z3108,Z5211⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5272,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z6076,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u75 Z2233 75),Z7263,(R u75 Z2233 75),(R u75 Z2233 75)⟩,(R u54 Z3167 54)⟩,⟨⟨(R u65 Z450 65),Z5541,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1452 96),Z6368,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2385 112),(R (R Z7751 u34 34) u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3614⟩,⟨⟨(R Z668 u69 69),Z5730,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1647 96),Z6624,(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2671,Z4751⟩,⟨⟨Z999,Z5837,Z999,Z999⟩,⟨Z2017,(R Z6853 u68 68),Z2017,Z2017⟩,Z2983,Z5077⟩⟩,⟨⟨⟨Z261,Z5312,Z261,Z261⟩,⟨Z1317,Z6142,Z1317,Z1317⟩,⟨(R u112 Z2275 112),(R (R Z7452 u34 34) u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3235⟩,⟨⟨Z497,Z5582,Z497,Z497⟩,⟨(R u85 Z1510 85),Z6426,(R u85 Z1510 85),(R u85 Z1510 85)⟩,(R u112 Z2429 112),Z3761⟩,⟨⟨Z740,Z5751,Z740,Z740⟩,⟨(R u3 Z1783 3),Z6700,(R u3 Z1783 3),(R u3 Z1783 3)⟩,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z4867⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5862,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2058 112),Z7021,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3018,Z5138⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5391,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1355,Z6190,Z1355,Z1355⟩,⟨Z2315,(R (R Z7589 u34 34) u98 98),Z2315,Z2315⟩,Z3331⟩,⟨⟨(R u75 Z542 75),Z5644,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u96 Z1556 96),Z6508,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2474 112),Z3874⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5789,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1870 u68 68) u98 98),(R Z6760 u68 68),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,(R (R Z2839 u115 115) u117 117),Z4942⟩,⟨⟨(R Z1172 u21 21),Z5951,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2122,Z7121,Z2122,Z2122⟩,(R Z3051 u115 115),Z5178⟩⟩,⟨⟨⟨Z375,Z5459,Z375,Z375⟩,⟨(R u75 Z1403 75),Z6300,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2343,Z7702,Z2343,Z2343⟩,Z3452⟩,⟨⟨(R u75 Z594 75),Z5696,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u96 Z1603 96),(R (R Z6568 u34 34) u98 98),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),Z4236⟩,⟨⟨(R Z931 u81 81),Z5815,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1974 u118 118),(R Z6830 u68 68),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u113 Z2934 113),Z5057⟩,⟨⟨(R u32 Z1215 32),(R Z6002 u68 68),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2186 u98 98),Z7193,(R Z2186 u98 98),(R Z2186 u98 98)⟩,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5236⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5283,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1293,Z6096,Z1293,Z1293⟩,⟨(R u48 Z2243 48),Z7402,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3191⟩,⟨⟨Z472,Z5557,Z472,Z472⟩,⟨Z1466,Z6392,Z1466,Z1466⟩,⟨(R u112 Z2389 112),(R (R Z7765 u34 34) u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3618⟩,⟨⟨Z678,Z5739,Z678,Z678⟩,⟨(R u96 Z1651 96),Z6640,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R Z2675 u115 115),Z4773⟩,⟨⟨Z1015,Z5849,Z1015,Z1015⟩,⟨Z2022,(R (R Z6891 u34 34) u98 98),Z2022,Z2022⟩,Z2989,Z5103⟩⟩,⟨⟨⟨Z284,Z5369,Z284,Z284⟩,⟨Z1335,Z6158,Z1335,Z1335⟩,⟨(R u112 Z2286 112),(R (R Z7512 u34 34) u98 98),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3260⟩,⟨⟨Z501,Z5591,Z501,Z501⟩,⟨(R u32 Z1520 32),Z6438,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2434 112),Z3829⟩,⟨⟨(R u75 Z761 75),Z5759,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6710,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z2797,Z4882⟩,⟨⟨(R u54 Z1113 54),Z5866,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u112 Z2067 112),Z7073,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5143⟩⟩,⟨⟨⟨Z309,Z5399,Z309,Z309⟩,⟨Z1362,(R (R Z6195 u34 34) u98 98),Z1362,Z1362⟩,⟨Z2329,(R (R Z7594 u34 34) u98 98),Z2329,Z2329⟩,Z3339⟩,⟨⟨(R u75 Z550 75),Z5649,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u32 Z1574 32),Z6528,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2478 112),Z3879⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5798,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6797 u68 68),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,(R u54 Z2852 54),Z4992⟩,⟨⟨(R u85 Z1178 85),(R Z5960 u68 68),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2135,(R (R Z7128 u34 34) u98 98),Z2135,Z2135⟩,Z3056,Z5185⟩⟩,⟨⟨⟨Z382,Z5478,Z382,Z382⟩,⟨(R u32 Z1420 32),(R (R Z6312 u34 34) u98 98),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2347,(R (R Z7737 u34 34) u98 98),Z2347,Z2347⟩,Z3463⟩,⟨⟨Z621,Z5704,Z621,Z621⟩,⟨(R u96 Z1607 96),Z6578,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R Z2574 u98 98) u118 118),Z4620⟩,⟨⟨Z936,Z5824,Z936,Z936⟩,⟨Z1988,(R Z6835 u68 68),Z1988,Z1988⟩,Z2942,Z5061⟩,⟨⟨(R u96 Z1232 96),(R Z6018 u68 68),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2191,(R (R Z7238 u34 34) u98 98),Z2191,Z2191⟩,Z3144,Z5253⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z5261,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1242 96),Z6036,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2217,(R (R Z7251 u34 34) u98 98),Z2217,Z2217⟩,(R Z3155 u117 117)⟩,⟨⟨(R u65 Z437 65),Z5501,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1432 32),Z6336,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2360 48),(R (R Z7742 u34 34) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3514⟩,⟨⟨Z647,Z5713,Z647,Z647⟩,⟨(R u32 Z1631 32),Z6594,(R u32 Z1631 32),(R u32 Z1631 32)⟩,Z2648,Z4696⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5829,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z2002,(R (R (R Z6840 u34 34) u68 68) u98 98),Z2002,Z2002⟩,Z2965,Z5066⟩⟩,⟨⟨⟨(R u3 Z150 3),Z5303,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨(R Z1305 u81 81),Z6126,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u48 Z2255 48),(R (R Z7444 u34 34) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3222⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5563,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u85 Z1497 85),(R (R Z6412 u34 34) u98 98),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2406 48),Z7816,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3680⟩,⟨⟨Z714,Z5744,Z714,Z714⟩,⟨(R u96 Z1657 96),Z6664,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u54 Z2748 54),Z4848⟩,⟨⟨(R Z1036 u68 68),Z5855,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z2028,(R (R Z6992 u34 34) u98 98),Z2028,Z2028⟩,Z2995,Z5120⟩⟩,⟨⟨⟨Z291,Z5374,Z291,Z291⟩,⟨Z1347,Z6168,Z1347,Z1347⟩,⟨Z2305,(R (R Z7525 u34 34) u98 98),Z2305,Z2305⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z507,Z5622,Z507,Z507⟩,⟨(R u32 Z1533 32),Z6448,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2458 48),Z3859⟩,⟨⟨Z774,Z5779,Z774,Z774⟩,⟨Z1843,(R (R (R Z6738 u34 34) u68 68) u98 98),Z1843,Z1843⟩,Z2821,Z4904⟩,⟨⟨(R u85 Z1126 85),Z5871,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2083,Z7091,Z2083,Z2083⟩,Z3037,Z5148⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5411,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R Z1385 u11 11),Z6218,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2336,Z7631,Z2336,Z2336⟩,Z3399⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z5661,(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨(R u32 Z1579 32),(R (R Z6546 u34 34) u98 98),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2483 112),Z3884⟩,⟨⟨Z922,Z5805,Z922,Z922⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6805 u68 68),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R Z2892 u118 118),Z5014⟩,⟨⟨(R u85 Z1188 85),(R Z5980 u68 68),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2159,(R (R Z7134 u34 34) u98 98),Z2159,Z2159⟩,Z3103,Z5192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5265,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1255,(R (R Z6062 u34 34) u98 98),Z1255,Z1255⟩,⟨Z2229,(R (R Z7256 u34 34) u98 98),Z2229,Z2229⟩,(R u54 Z3163 54)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z5508,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨(R u96 Z1446 96),Z6360,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2376 112),(R (R Z7747 u34 34) u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3572⟩,⟨⟨Z660,Z5724,Z660,Z660⟩,⟨(R u96 Z1643 96),Z6604,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z4732⟩,⟨⟨Z989,Z5833,Z989,Z989⟩,⟨Z2014,(R (R (R Z6845 u34 34) u68 68) u98 98),Z2014,Z2014⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z5070⟩⟩,⟨⟨⟨Z160,Z5308,Z160,Z160⟩,⟨Z1314,Z6134,Z1314,Z1314⟩,⟨(R u112 Z2269 112),(R (R Z7449 u34 34) u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3228⟩,⟨⟨Z492,Z5571,Z492,Z492⟩,⟨(R u85 Z1506 85),Z6420,(R u85 Z1506 85),(R u85 Z1506 85)⟩,(R u48 Z2410 48),Z3758⟩,⟨⟨Z723,Z5748,Z723,Z723⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6692,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z4861⟩,⟨⟨(R u85 Z1070 85),Z5859,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u48 Z2041 48),Z7007,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3005,Z5127⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5386,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1351,Z6180,Z1351,Z1351⟩,⟨Z2312,(R (R Z7578 u34 34) u98 98),Z2312,Z2312⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z511,Z5635,Z511,Z511⟩,⟨(R u96 Z1547 96),Z6502,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2471 48),Z3863⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5786,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1865 u98 98),(R (R (R Z6754 u34 34) u68 68) u98 98),(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R (R Z2834 u115 115) u117 117),Z4926⟩,⟨⟨Z1138,Z5887,Z1138,Z1138⟩,⟨Z2110,(R (R Z7118 u34 34) u98 98),Z2110,Z2110⟩,(R Z3047 u115 115),Z5164⟩⟩,⟨⟨⟨Z354,Z5416,Z354,Z354⟩,⟨(R u75 Z1400 75),Z6232,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2340,(R (R Z7691 u34 34) u98 98),Z2340,Z2340⟩,Z3436⟩,⟨⟨(R Z588 u11 11),Z5684,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1599 96),(R (R Z6560 u34 34) u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2508 113),Z4148⟩,⟨⟨Z927,Z5812,Z927,Z927⟩,⟨Z1959,(R Z6811 u68 68),Z1959,Z1959⟩,(R u113 Z2928 113),Z5047⟩,⟨⟨Z1199,(R (R (R Z5992 u34 34) u68 68) u98 98),Z1199,Z1199⟩,⟨(R Z2183 u98 98),Z7152,(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3109,Z5217⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5274,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1281,Z6080,Z1281,Z1281⟩,⟨(R u75 Z2234 75),Z7266,(R u75 Z2234 75),(R u75 Z2234 75)⟩,(R u54 Z3175 54)⟩,⟨⟨(R u65 Z452 65),Z5543,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1456 96),Z6376,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2386 112),(R (R Z7752 u34 34) u98 98),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3615⟩,⟨⟨(R Z669 u69 69),Z5731,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1648 96),Z6626,(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2672,Z4757⟩,⟨⟨Z1005,Z5844,Z1005,Z1005⟩,⟨Z2019,(R Z6861 u68 68),Z2019,Z2019⟩,Z2984,Z5083⟩⟩,⟨⟨⟨Z262,Z5362,Z262,Z262⟩,⟨Z1325,Z6144,Z1325,Z1325⟩,⟨(R u112 Z2279 112),(R (R Z7491 u34 34) u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3236⟩,⟨⟨Z498,Z5583,Z498,Z498⟩,⟨Z1511,Z6428,Z1511,Z1511⟩,(R u112 Z2430 112),Z3762⟩,⟨⟨(R Z747 u11 11),Z5752,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1796,Z6702,Z1796,Z1796⟩,Z2787,Z4874⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5863,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2061 112),(R (R Z7043 u34 34) u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5140⟩⟩,⟨⟨⟨Z300,Z5392,Z300,Z300⟩,⟨Z1356,Z6192,Z1356,Z1356⟩,⟨Z2326,(R (R Z7590 u34 34) u98 98),Z2326,Z2326⟩,Z3333⟩,⟨⟨(R u75 Z544 75),Z5645,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1559 96),Z6512,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2475 112),Z3875⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5792,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1871,(R Z6761 u68 68),Z1871,Z1871⟩,(R u54 Z2841 54),Z4969⟩,⟨⟨Z1173,(R Z5954 u68 68),Z1173,Z1173⟩,⟨Z2131,Z7124,Z2131,Z2131⟩,Z3052,Z5179⟩⟩,⟨⟨⟨Z377,Z5464,Z377,Z377⟩,⟨(R u75 Z1406 75),Z6306,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2344,(R (R Z7733 u34 34) u98 98),Z2344,Z2344⟩,Z3454⟩,⟨⟨(R u75 Z595 75),Z5698,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u96 Z1604 96),Z6572,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2550 113),Z4512⟩,⟨⟨(R Z932 u81 81),Z5816,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z6831 u68 68),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,(R u113 Z2936 113),Z5058⟩,⟨⟨(R u32 Z1218 32),(R Z6004 u68 68),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2187 u98 98),(R (R Z7205 u34 34) u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5240⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z5287,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1299,Z6104,Z1299,Z1299⟩,⟨(R u48 Z2247 48),(R (R Z7413 u34 34) u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R Z3206 u118 118)⟩,⟨⟨Z475,Z5558,Z475,Z475⟩,⟨Z1476,Z6396,Z1476,Z1476⟩,⟨(R u48 Z2402 48),(R (R Z7768 u34 34) u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3619⟩,⟨⟨Z692,Z5740,Z692,Z692⟩,⟨(R u96 Z1653 96),Z6644,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R Z2676 u115 115),Z4774⟩,⟨⟨Z1016,Z5850,Z1016,Z1016⟩,⟨Z2024,Z6939,Z2024,Z2024⟩,Z2990,Z5104⟩⟩,⟨⟨⟨Z285,Z5370,Z285,Z285⟩,⟨Z1338,Z6160,Z1338,Z1338⟩,⟨(R u112 Z2287 112),Z7513,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3261⟩,⟨⟨Z503,Z5597,Z503,Z503⟩,⟨(R u32 Z1522 32),Z6440,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2435 112),Z3830⟩,⟨⟨(R u75 Z762 75),Z5760,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6712,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z2807,Z4899⟩,⟨⟨(R u54 Z1114 54),Z5867,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u112 Z2070 112),(R (R Z7085 u34 34) u98 98),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3028,Z5144⟩⟩,⟨⟨⟨Z310,Z5407,Z310,Z310⟩,⟨Z1373,(R (R Z6196 u34 34) u98 98),Z1373,Z1373⟩,⟨Z2331,(R (R Z7595 u34 34) u98 98),Z2331,Z2331⟩,Z3341⟩,⟨⟨(R u75 Z551 75),Z5650,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u32 Z1575 32),(R (R Z6534 u34 34) u98 98),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2479 112),Z3880⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5799,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6798 u68 68),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,Z2865,Z5001⟩,⟨⟨Z1181,(R Z5962 u68 68),Z1181,Z1181⟩,⟨Z2136,(R (R Z7129 u34 34) u98 98),Z2136,Z2136⟩,Z3075,Z5186⟩⟩,⟨⟨⟨Z403,Z5480,Z403,Z403⟩,⟨(R u32 Z1425 32),Z6316,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2349 48),(R (R Z7738 u34 34) u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3465⟩,⟨⟨Z622,Z5705,Z622,Z622⟩,⟨(R u96 Z1608 96),Z6580,(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2628,Z4632⟩,⟨⟨Z941,Z5825,Z941,Z941⟩,⟨Z1989,(R Z6836 u68 68),Z1989,Z1989⟩,Z2946,Z5062⟩,⟨⟨(R u96 Z1235 96),(R Z6020 u68 68),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2201,Z7239,Z2201,Z2201⟩,Z3147,Z5257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z5262,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨(R u96 Z1244 96),Z6044,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2223,(R (R Z7253 u34 34) u98 98),Z2223,Z2223⟩,(R Z3156 u117 117)⟩,⟨⟨(R u65 Z440 65),Z5503,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1440 96),Z6340,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2361 48),(R (R Z7744 u34 34) u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3528⟩,⟨⟨Z650,Z5714,Z650,Z650⟩,⟨(R u32 Z1632 32),Z6596,(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z4708⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5830,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2004,(R (R (R Z6841 u34 34) u68 68) u98 98),Z2004,Z2004⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z5067⟩⟩,⟨⟨⟨(R u3 Z151 3),Z5304,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨(R Z1306 u81 81),Z6128,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u48 Z2259 48),(R (R Z7445 u34 34) u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3224⟩,⟨⟨Z486,Z5564,Z486,Z486⟩,⟨(R u85 Z1500 85),Z6414,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2407 48),Z7817,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3688⟩,⟨⟨Z718,Z5745,Z718,Z718⟩,⟨(R u96 Z1658 96),Z6668,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u54 Z2749 54),Z4849⟩,⟨⟨Z1037,Z5856,Z1037,Z1037⟩,⟨Z2029,(R (R Z6993 u34 34) u98 98),Z2029,Z2029⟩,Z2996,Z5122⟩⟩,⟨⟨⟨Z292,Z5377,Z292,Z292⟩,⟨Z1348,Z6174,Z1348,Z1348⟩,⟨Z2306,(R (R Z7528 u34 34) u98 98),Z2306,Z2306⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z508,Z5624,Z508,Z508⟩,⟨(R u32 Z1534 32),(R (R Z6496 u34 34) u98 98),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2461 48),Z3860⟩,⟨⟨Z777,Z5780,Z777,Z777⟩,⟨(R Z1844 u34 34),(R Z6741 u68 68),(R Z1844 u34 34),(R Z1844 u34 34)⟩,Z2822,Z4910⟩,⟨⟨(R u85 Z1127 85),Z5872,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z7093,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,Z3041,Z5152⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5413,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1388,Z6220,Z1388,Z1388⟩,⟨Z2337,(R (R Z7688 u34 34) u98 98),Z2337,Z2337⟩,Z3432⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z5671,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u32 Z1580 32),(R (R Z6548 u34 34) u98 98),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2484 112),Z3885⟩,⟨⟨Z924,Z5807,Z924,Z924⟩,⟨Z1924,(R Z6807 u68 68),Z1924,Z1924⟩,(R u113 Z2921 113),Z5016⟩,⟨⟨(R u85 Z1189 85),(R Z5986 u68 68),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2162 u34 34),(R (R Z7135 u34 34) u98 98),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3104,Z5197⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u98 98),Z5266,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R Z6064 u34 34) u98 98),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u75 Z2230 75),Z7261,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3165⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z5537,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u96 Z1450 96),(R (R Z6362 u34 34) u98 98),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2377 112),(R (R Z7748 u34 34) u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3579⟩,⟨⟨(R Z665 u69 69),Z5726,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1645 96),Z6616,(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2668,Z4735⟩,⟨⟨Z992,Z5835,Z992,Z992⟩,⟨Z2015,(R (R (R Z6846 u34 34) u68 68) u98 98),Z2015,Z2015⟩,Z2978,Z5071⟩⟩,⟨⟨⟨Z161,Z5309,Z161,Z161⟩,⟨Z1315,Z6136,Z1315,Z1315⟩,⟨(R u112 Z2273 112),(R (R Z7450 u34 34) u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3233⟩,⟨⟨Z495,Z5577,Z495,Z495⟩,⟨(R u85 Z1507 85),Z6422,(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u48 Z2411 48),Z3759⟩,⟨⟨Z738,Z5749,Z738,Z738⟩,⟨Z1765,Z6696,Z1765,Z1765⟩,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z4863⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5860,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u48 Z2048 48),Z7008,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3006,Z5133⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5388,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1353,Z6182,Z1353,Z1353⟩,⟨Z2313,Z7580,Z2313,Z2313⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u75 Z539 75),Z5636,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u96 Z1548 96),Z6504,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2472 112),Z3864⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5787,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z6755 u68 68),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,(R (R Z2835 u115 115) u117 117),Z4927⟩,⟨⟨(R Z1147 u118 118),(R (R Z5914 u34 34) u98 98),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2115,Z7119,Z2115,Z2115⟩,(R Z3049 u115 115),Z5167⟩⟩,⟨⟨⟨Z356,Z5417,Z356,Z356⟩,⟨Z1401,Z6296,Z1401,Z1401⟩,⟨Z2341,(R (R Z7693 u34 34) u98 98),Z2341,Z2341⟩,Z3437⟩,⟨⟨(R Z590 u11 11),Z5692,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1600 96),(R (R Z6562 u34 34) u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2509 113),Z4172⟩,⟨⟨Z928,Z5813,Z928,Z928⟩,⟨(R (R Z1971 u98 98) u118 118),(R Z6817 u68 68),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,(R u113 Z2930 113),Z5053⟩,⟨⟨(R u32 Z1203 32),(R Z5994 u68 68),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2184 u98 98),Z7154,(R Z2184 u98 98),(R Z2184 u98 98)⟩,Z3115,Z5224⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5280,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1283,Z6088,Z1283,Z1283⟩,⟨(R u75 Z2235 75),Z7271,(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R u54 Z3176 54)⟩,⟨⟨Z459,Z5551,Z459,Z459⟩,⟨(R u96 Z1457 96),Z6380,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2387 112),(R (R Z7753 u34 34) u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3616⟩,⟨⟨(R Z670 u69 69),Z5733,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1649 96),Z6628,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2673,Z4758⟩,⟨⟨Z1008,Z5845,Z1008,Z1008⟩,⟨Z2020,(R Z6862 u68 68),Z2020,Z2020⟩,Z2985,Z5092⟩⟩,⟨⟨⟨Z263,Z5363,Z263,Z263⟩,⟨Z1327,Z6148,Z1327,Z1327⟩,⟨(R u112 Z2281 112),Z7493,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3248⟩,⟨⟨Z499,Z5584,Z499,Z499⟩,⟨(R u85 Z1512 85),Z6434,(R u85 Z1512 85),(R u85 Z1512 85)⟩,(R u112 Z2432 112),Z3763⟩,⟨⟨Z748,Z5757,Z748,Z748⟩,⟨(R Z1812 u115 115),Z6704,(R Z1812 u115 115),(R Z1812 u115 115)⟩,Z2795,Z4875⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5864,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2064 112),Z7044,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z5141⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5393,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1359,(R (R Z6193 u34 34) u98 98),Z1359,Z1359⟩,⟨Z2327,(R (R Z7591 u34 34) u98 98),Z2327,Z2327⟩,Z3335⟩,⟨⟨(R u75 Z545 75),Z5646,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1560 96),Z6520,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2476 112),Z3877⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5793,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z6783 u34 34) u68 68) u98 98),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,(R u54 Z2843 54),Z4979⟩,⟨⟨(R u85 Z1175 85),(R Z5956 u68 68),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2133,Z7126,Z2133,Z2133⟩,Z3054,Z5183⟩⟩,⟨⟨⟨Z378,Z5473,Z378,Z378⟩,⟨Z1408,Z6308,Z1408,Z1408⟩,⟨Z2345,(R (R Z7734 u34 34) u98 98),Z2345,Z2345⟩,Z3460⟩,⟨⟨(R Z617 u68 68),Z5700,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u96 Z1605 96),Z6574,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u113 Z2552 113),Z4536⟩,⟨⟨(R Z933 u81 81),Z5819,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1977,(R Z6832 u68 68),Z1977,Z1977⟩,(R u113 Z2937 113),Z5059⟩,⟨⟨(R u32 Z1221 32),(R Z6008 u68 68),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2188 u98 98),Z7206,(R Z2188 u98 98),(R Z2188 u98 98)⟩,Z3132,Z5242⟩⟩⟩,⟨⟨⟨⟨(R u3 Z147 3),Z5291,(R u3 Z147 3),(R u3 Z147 3)⟩,⟨(R Z1301 u81 81),Z6110,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u48 Z2248 48),Z7414,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3208 u118 118)⟩,⟨⟨Z478,Z5559,Z478,Z478⟩,⟨Z1482,Z6406,Z1482,Z1482⟩,⟨(R u48 Z2403 48),Z7779,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3620⟩,⟨⟨Z695,Z5741,Z695,Z695⟩,⟨(R u96 Z1654 96),Z6648,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R Z2677 u115 115),Z4779⟩,⟨⟨Z1017,Z5851,Z1017,Z1017⟩,⟨Z2025,(R (R Z6961 u34 34) u98 98),Z2025,Z2025⟩,Z2991,Z5110⟩⟩,⟨⟨⟨Z286,Z5371,Z286,Z286⟩,⟨Z1341,Z6162,Z1341,Z1341⟩,⟨Z2295,(R (R Z7522 u34 34) u98 98),Z2295,Z2295⟩,Z3262⟩,⟨⟨Z504,Z5603,Z504,Z504⟩,⟨(R u32 Z1523 32),Z6442,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2436 112),Z3831⟩,⟨⟨(R u75 Z763 75),Z5764,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1818,(R (R (R Z6721 u34 34) u68 68) u98 98),Z1818,Z1818⟩,(R (R (R Z2808 u51 51) u53 53) u183 183),Z4900⟩,⟨⟨(R Z1116 u21 21),Z5868,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u112 Z2071 112),Z7086,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3031,Z5145⟩⟩,⟨⟨⟨Z336,Z5408,Z336,Z336⟩,⟨Z1375,Z6200,Z1375,Z1375⟩,⟨Z2332,(R (R Z7596 u34 34) u98 98),Z2332,Z2332⟩,Z3394⟩,⟨⟨(R u75 Z554 75),Z5651,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u32 Z1576 32),(R (R Z6536 u34 34) u98 98),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2480 112),Z3881⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5800,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1899,(R Z6800 u68 68),Z1899,Z1899⟩,(R Z2888 u118 118),Z5002⟩,⟨⟨(R u85 Z1185 85),(R Z5964 u68 68),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2139,(R (R Z7130 u34 34) u98 98),Z2139,Z2139⟩,Z3077,Z5188⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5482,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1426 32),Z6320,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2350 48),(R (R Z7739 u34 34) u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3467⟩,⟨⟨Z628,Z5706,Z628,Z628⟩,⟨(R u32 Z1627 32),Z6588,(R u32 Z1627 32),(R u32 Z1627 32)⟩,Z2645,Z4644⟩,⟨⟨(R u3 Z944 3),Z5826,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1990,(R Z6837 u68 68),Z1990,Z1990⟩,Z2958,Z5063⟩,⟨⟨(R u96 Z1236 96),(R Z6024 u68 68),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2203,(R (R Z7248 u34 34) u98 98),Z2203,Z2203⟩,Z3150,Z5258⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24983 ok24983)
