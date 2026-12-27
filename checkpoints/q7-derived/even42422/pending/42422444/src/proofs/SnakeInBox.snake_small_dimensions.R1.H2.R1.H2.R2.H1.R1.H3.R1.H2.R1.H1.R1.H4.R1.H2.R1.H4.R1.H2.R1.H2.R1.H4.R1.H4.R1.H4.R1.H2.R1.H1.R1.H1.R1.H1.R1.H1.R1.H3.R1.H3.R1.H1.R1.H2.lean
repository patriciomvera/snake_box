import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s28804 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3162467) (lf 548875) (lf 548875)) (node (lf 103915460010125) (lf 9371783744745506291740) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920488879339945998) (lf 1157509776025010188) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974385) (lf 7453367388276404027404) (lf 1974385) (lf 1974385))) (node (node (lf 11745239183) (lf 1143993478645571600) (lf 11745239183) (lf 11745239183)) (node (lf 30239992635415) (lf 7896026211044618059816) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248672278) (lf 1157515274522755098) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139105067032763) (lf 14093533204) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 50029859659787) (lf 918836583665786938) (lf 50029859659787) (lf 50029859659787)) (node (lf 8389107771) (lf 9298077843139431333934) (lf 8389107771) (lf 8389107771)) (node (lf 6241755165) (lf 1157560356110778418) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 8781532975879558823974) (lf 3326217) (lf 3326217))) (node (node (lf 160532187676709) (lf 7896026197850478526480) (lf 160532187676709) (lf 160532187676709)) (node (lf 1459208065542299714) (lf 9150548940839411433544) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 15369543845) (lf 7231763262812585050120) (lf 15369543845) (lf 15369543845)) (lf 3162419))) (node (node (node (lf 1188989886728962057) (lf 3285391) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 131404458745999) (lf 8043555122140730982430) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583965261) (lf 141296773791758) (lf 7583965261) (lf 7583965261)) (node (lf 138555109966036) (lf 82472901722126) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 82209907429036952849072140) (lf 900805692213452828) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9076653869361651925158) (lf 9150512894450206359592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385289) (lf 1157555956453589018) (lf 5973385289) (lf 5973385289)) (node (lf 1153060609606779068) (lf 8781532967083465801750) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 33537051025429) (lf 1135019264605519939) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564735) (lf 9371864822732938641460) (lf 1564735) (lf 1564735)) (node (lf 6376087583) (lf 13556596769) (lf 6376087583) (lf 6376087583)) (node (lf 3277077) (lf 130853829984306) (lf 3277077) (lf 3277077))) (node (node (lf 100617059377319) (lf 7895918115857467949080) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101532535098593320968) (lf 9372062994310682837068) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 132506789388457) (lf 7453286321284087955464) (lf 132506789388457) (lf 132506789388457)) (lf 3547567))) (node (node (node (lf 221195) (lf 3473785) (lf 221195) (lf 221195)) (node (lf 7583703057) (lf 8855274911780210950174) (lf 7583703057) (lf 7583703057)) (node (lf 1522263958689046594) (lf 141296774512654) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 136905775308983) (lf 7453367389375915655182) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1237015) (lf 963857187447791646) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 8043618180232095678508) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 1157555957124677668) (lf 1794139) (lf 1794139)) (node (lf 9445881521099197104318) (lf 9224443976037650251798) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 17044242358287) (lf 1144046255204073539) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325175) (lf 9150548930943806783542) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 16778535034) (lf 17114587295) (lf 17114587295)) (node (lf 3440925) (lf 135253487173706) (lf 3440925) (lf 3440925))) (node (node (lf 101716168335525) (lf 6420178592157042720796) (lf 101716168335525) (lf 101716168335525)) (node (lf 129206509478091) (lf 9372063014101892137072) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727060930637) (lf 5534662810227242549260) (lf 68727060930637) (lf 68727060930637)) (lf 3457357))) (node (node (node (lf 94568470151309) (lf 3408255) (lf 94568470151309) (lf 94568470151309)) (node (lf 102816619602099) (lf 9150566932148176764958) (lf 102816619602099) (lf 102816619602099)) (node (lf 119311307530437) (lf 137449758998548) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130745) (lf 8781596013080202592270) (lf 16712130745) (lf 16712130745))) (node (node (lf 84628054252200188107210772) (lf 1080958476085649452) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 67623924949019) (lf 7600878309163263246382) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003676356811) (lf 1157552658723962918) (lf 138003676356811) (lf 138003676356811)) (node (lf 3252619) (lf 91270471270436) (lf 3252619) (lf 3252619))) (node (node (lf 8191210140627843104918) (lf 7379409277394614468624) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548473) (lf 8043735281518988918842) (lf 1548473) (lf 1548473)) (node (lf 1777873) (lf 1157555961688080488) (lf 1777873) (lf 1777873)) (node (lf 3326247) (lf 1071967769371443274) (lf 3326247) (lf 3326247))) (node (node (lf 3959808045) (lf 8043564128240474112028) (lf 3959808045) (lf 3959808045)) (node (lf 114912724082885) (lf 10805641224) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203907735787) (lf 8781325796003048243212) (lf 140203907735787) (lf 140203907735787)) (lf 3539285)))) (node (node (node (node (lf 1368201) (lf 3309923) (lf 1368201) (lf 1368201)) (node (lf 103365905588364) (lf 8043708243428550230044) (lf 103365905588364) (lf 103365905588364)) (node (lf 122609439694991) (lf 1157516373094875148) (lf 122609439694991) (lf 122609439694991)) (node (lf 111225898279994892218925104) (lf 9396125708) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 11745353871) (lf 783709902542848024) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730989123407855638) (lf 7379535391378320605224) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976631447) (lf 1157522971104264218) (lf 122609976631447) (lf 122609976631447)) (node (lf 1144052860663447770) (lf 16778215444) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 10404369013426501148682) (lf 1080966172667043898) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8389107757) (lf 9298086850338686091310) (lf 8389107757) (lf 8389107757)) (node (lf 16980353243) (lf 13154656324) (lf 16980353243) (lf 16980353243)) (node (lf 3326221) (lf 11140956198) (lf 3326221) (lf 3326221))) (node (node (lf 125906229502117) (lf 9150485859658302554128) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 9298239987019668127816) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577847527) (lf 9126969352) (lf 16577847527) (lf 16577847527)) (lf 3309875))) (node (node (node (lf 13490266249) (lf 3441009) (lf 13490266249) (lf 13490266249)) (node (lf 1071961176731410574) (lf 7379481342685233922078) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965201) (lf 738678859104550926) (lf 7583965201) (lf 7583965201)) (node (lf 138553767657652) (lf 84671925010446) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 6493974569610265067656) (lf 963856087936163868) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 9076653868811560468630) (lf 9372026945722454507560) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973286937) (lf 747687708901818404) (lf 5973286937) (lf 5973286937)) (node (lf 69827243663455) (lf 127553416003606) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 51129237020685) (lf 1080977167783411779) (lf 51129237020685) (lf 51129237020685)) (node (lf 8523341883) (lf 8043618185729653817398) (lf 8523341883) (lf 8523341883)) (node (lf 8523604047) (lf 14093533217) (lf 8523604047) (lf 8523604047)) (node (lf 3211543) (lf 8560235103986494619698) (lf 3211543) (lf 3211543))) (node (node (lf 15503532199) (lf 9371720692151699734552) (lf 15503532199) (lf 15503532199)) (node (lf 128106595131529) (lf 9150666037728258162766) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789159081) (lf 9224254817156718952456) (lf 132506789159081) (lf 132506789159081)) (lf 3293509))) (node (node (node (lf 15944059559947) (lf 3219847) (lf 15944059559947) (lf 15944059559947)) (node (lf 16174686383) (lf 7600959365160463040542) (lf 16174686383) (lf 16174686383)) (node (lf 119861130461395) (lf 1157562552718147598) (lf 119861130461395) (lf 119861130461395)) (node (lf 135805189939383) (lf 9076680867865308987406) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 47832447049751) (lf 783718698635870248) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622825) (lf 9371864818334892130348) (lf 16711622825) (lf 16711622825)) (node (lf 67626341195803) (lf 801732003941990438) (lf 67626341195803) (lf 67626341195803)) (node (lf 1056893) (lf 7231925402294775332890) (lf 1056893) (lf 1056893))) (node (node (lf 52228882915343) (lf 6420151563962208682000) (lf 52228882915343) (lf 52228882915343)) (node (lf 9371806279240076607646) (lf 9372026953419035902006) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 761945) (lf 1157552661139882058) (lf 761945) (lf 761945)) (node (lf 3490079) (lf 130855977467986) (lf 3490079) (lf 3490079))) (node (node (lf 128104447402121) (lf 8043492070646436053020) (lf 128104447402121) (lf 128104447402121)) (node (lf 119860593524939) (lf 10805583892) (lf 119860593524939) (lf 119860593524939)) (node (lf 1639378441600868428) (lf 7231763265011608305676) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3457359))) (node (node (node (lf 918828892453732493) (lf 702640711203520528) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1482805) (lf 9372026940224896368670) (lf 1482805) (lf 1482805)) (node (lf 14295916741) (lf 1157522970835828758) (lf 14295916741) (lf 14295916741)) (node (lf 9445854497302006923448) (lf 9076842997451894620174) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 972865490711134344) (lf 819750794189783086) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 138001528610971) (lf 7527109347266800336942) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003407855771) (lf 1157555957258895398) (lf 138003407855771) (lf 138003407855771)) (node (lf 3318163) (lf 107763145932836) (lf 3318163) (lf 3318163))) (node (node (lf 270367) (lf 6346436645261274316816) (lf 270367) (lf 270367)) (node (lf 1515697) (lf 9150566947541339553850) (lf 1515697) (lf 1515697)) (node (lf 1712289) (lf 141303216980076) (lf 1712289) (lf 1712289)) (lf 3162411)) (node (node (lf 163831125229612) (lf 7896026204447548293148) (lf 163831125229612) (lf 163831125229612)) (node (lf 121509793849485) (lf 945844441561317384) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203907735727) (lf 6125057699778824273932) (lf 140203907735727) (lf 140203907735727)) (lf 3490135)))) (node (node (node (node (lf 91269532598408) (lf 3342697) (lf 91269532598408) (lf 91269532598408)) (node (lf 3288719399) (lf 9298140883638609985564) (lf 3288719399) (lf 3288719399)) (node (lf 8781650092566125297806) (lf 945844441829752844) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153054011328954544) (lf 945832894810177548) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 927837191354318991) (lf 1143997876692082712) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 100617327796375) (lf 9371783751342576058408) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 909815645750247450) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144052309766652090) (lf 9224110709665224228886) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 120409073901723) (lf 927851479636181059) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107357) (lf 8855419035764380090414) (lf 12685107357) (lf 12685107357)) (node (lf 14832803997) (lf 945863684692525124) (lf 14832803997) (lf 14832803997)) (node (lf 3293455) (lf 107764085456946) (lf 3293455) (lf 3293455))) (node (node (lf 125356406538405) (lf 7896134284241535614992) (lf 125356406538405) (lf 125356406538405)) (node (lf 125358017413317) (lf 9372081006510169096264) (lf 125358017413317) (lf 125358017413317)) (node (lf 1908841) (lf 8781325793804024987656) (lf 1908841) (lf 1908841)) (lf 3359031))) (node (node (node (lf 900812294652559497) (lf 3539313) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3288719405) (lf 6863008537417445982238) (lf 3288719405) (lf 3288719405)) (node (lf 14027448465) (lf 10805690382) (lf 14027448465) (lf 14027448465)) (node (lf 69827109511223) (lf 738668411462385678) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7674638256168252833928) (lf 1134992876326379548) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639541) (lf 7600842279266732589100) (lf 8120639541) (lf 8120639541)) (node (lf 16711885015) (lf 11006910500) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711704186097745982) (lf 137449020801046) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 85837127663781805736230924) (lf 1080980466318344259) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341871) (lf 9150485880549023481910) (lf 8523341871) (lf 8523341871)) (node (lf 14967070927) (lf 15570575464) (lf 14967070927) (lf 14967070927)) (node (lf 3424537) (lf 13154222148) (lf 3424537) (lf 3424537))) (node (node (lf 31338833174565) (lf 8043618169236979400728) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044953874296242312) (lf 9372081009808703979598) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8855486620552901755048) (lf 9127690248) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457353))) (node (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879653521) (lf 8043699237328807100446) (lf 11879653521) (lf 11879653521)) (node (lf 14631485651) (lf 91270269943828) (lf 14631485651) (lf 14631485651)) (node (lf 1117028512710705334) (lf 127552879132686) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1252047979033116695) (lf 1144006672785104936) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094124059) (lf 8855419034664868462636) (lf 4094124059) (lf 4094124059)) (node (lf 67626072629275) (lf 11141390374) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105597) (lf 111061009776666) (lf 2105597) (lf 2105597))) (node (node (lf 86441664369572614550798350) (lf 6420169578360718196752) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 499761) (lf 8855337977568157040698) (lf 499761) (lf 499761)) (node (lf 1827033) (lf 1157560357721391178) (lf 1827033) (lf 1827033)) (node (lf 3227941) (lf 137454523727976) (lf 3227941) (lf 3227941))) (node (node (lf 128105521160357) (lf 8043537106642709839900) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679437) (lf 1157502079175065608) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 8781289767206029213708) (lf 1957999) (lf 1957999)) (lf 3195219))) (node (node (node (lf 43432789811215) (lf 900799095143686160) (lf 43432789811215) (lf 43432789811215)) (node (lf 101716973740197) (lf 7379481348182792060968) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 1157552657650221078) (lf 1761367) (lf 1761367)) (node (lf 68727731871803) (lf 10066509844) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1269787) (lf 927837185984978990) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 9150422825756193669166) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 1157562554328760358) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3449251) (lf 11006738468) (lf 3449251) (lf 3449251))) (node (node (lf 1319071) (lf 6862963493724590800912) (lf 1319071) (lf 1319071)) (node (lf 2105521) (lf 9298239979323086733370) (lf 2105521) (lf 2105521)) (node (lf 1925349) (lf 1157560360137310318) (lf 1925349) (lf 1925349)) (lf 3309867)) (node (node (lf 1417261) (lf 7527109337371195686940) (lf 1417261) (lf 1417261)) (node (lf 990906280989769868) (lf 1071945231127920648) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203773452463) (lf 6567788564747913576460) (lf 140203773452463) (lf 140203773452463)) (lf 3318163)))) (node (node (node (node (lf 40134926016521) (lf 3342701) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026049777679) (lf 9150341752166807830558) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465225) (lf 1071945231396356108) (lf 5436465225) (lf 5436465225)) (node (lf 16711852213) (lf 909805195020632078) (lf 16711852213) (lf 16711852213))) (node (node (lf 44531361882121) (lf 783712101566103580) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802505322663) (lf 9298059825442386935848) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 1044923634571608090) (lf 1777753) (lf 1777753)) (node (lf 14020102025499227553852) (lf 801723204292198422) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 119859250954395) (lf 1135017065582231619) (lf 119859250954395) (lf 119859250954395)) (node (lf 16980091061) (lf 9372026949020989390894) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 1071964474259128388) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 111062620389426) (lf 3457297) (lf 3457297))) (node (node (lf 1324087980348211239) (lf 6862891440528599253016) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57729259970569) (lf 8855419052257054507084) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 90169080578056) (lf 66527500509225) (lf 66527500509225)) (lf 3440961))) (node (node (node (lf 5033271307) (lf 3375481) (lf 5033271307) (lf 5033271307)) (node (lf 3288702993) (lf 7379535385880762466334) (lf 3288702993) (lf 3288702993)) (node (lf 16174948553) (lf 945844441963970574) (lf 16174948553) (lf 16174948553)) (node (lf 1684415537855774774) (lf 7453286324582622838798) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1243022086335823893) (lf 783713201077731358) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12416639157) (lf 9371729710346070769708) (lf 12416639157) (lf 12416639157)) (node (lf 14564368537) (lf 1157540563961659428) (lf 14564368537) (lf 14564368537)) (node (lf 140204310388927) (lf 9224416954439885979670) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 990895282853224602) (lf 1135026961187029059) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819325087) (lf 8855364996966898057270) (lf 12819325087) (lf 12819325087)) (node (lf 17114587351) (lf 15973228654) (lf 17114587351) (lf 17114587351)) (node (lf 3195163) (lf 115462277578826) (lf 3195163) (lf 3195163))) (node (node (lf 57727112224777) (lf 9371909843336049639448) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175202411205714526218) (lf 9372081014206750490710) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16846282987) (lf 7748542312855034740744) (lf 16846282987) (lf 16846282987)) (lf 3244363))) (node (node (node (lf 95118293082253) (lf 3506557) (lf 95118293082253) (lf 95118293082253)) (node (lf 32439284441139) (lf 8043744273325080887326) (lf 32439284441139) (lf 32439284441139)) (node (lf 46734814781461) (lf 2105364) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445145505848) (lf 137448483930126) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 118209782210711) (lf 918828887084392492) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228341787) (lf 9372026947921477763116) (lf 4228341787) (lf 4228341787)) (node (lf 121510733439131) (lf 1157536166049300518) (lf 121510733439131) (lf 121510733439131)) (node (lf 3187075) (lf 130852219371546) (lf 3187075) (lf 3187075))) (node (node (lf 105014032031887) (lf 8043483056850111528976) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564857) (lf 9371864826031473524794) (lf 1564857) (lf 1564857)) (node (lf 1810649) (lf 1157555960211685458) (lf 1810649) (lf 1810649)) (node (lf 3211559) (lf 135255903092846) (lf 3211559) (lf 3211559))) (node (node (lf 8560081976655523119240) (lf 6862972507520915324956) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535388872717) (lf 1157509775756574728) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438094895) (lf 6051207673089068548108) (lf 69826438094895) (lf 69826438094895)) (lf 3342675))) (node (node (node (lf 9961593097067841052682) (lf 981863889644314640) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12416622757) (lf 9150368779262130241576) (lf 12416622757) (lf 12416622757)) (node (lf 65426781003799) (lf 1157555956185153558) (lf 65426781003799) (lf 65426781003799)) (node (lf 1702429936633724986) (lf 11945787412) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 32437539397643) (lf 1116988373153112110) (lf 32437539397643) (lf 32437539397643)) (node (lf 1548349) (lf 8855337970971087274030) (lf 1548349) (lf 1548349)) (node (lf 8389369947) (lf 1044932980890206258) (lf 8389369947) (lf 8389369947)) (node (lf 3383707) (lf 945846088949710884) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 7379481334988652527632) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 8855365006862502707272) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 1157562559697469558) (lf 15638241477) (lf 15638241477)) (lf 3457325)) (node (node (lf 7315234829) (lf 8043618171436002656284) (lf 7315234829) (lf 7315234829)) (node (lf 12322920488879407095882) (lf 1157503178955145228) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 8855513644349823500462) (lf 7231925394598193938444) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473761))))) (node (node (node (node (node (lf 17314627594) (lf 3195235) (lf 17314627594) (lf 17314627594)) (node (lf 846773498580074636) (lf 8043681221830785957916) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405666967755) (lf 738678858970333196) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856946281) (lf 111060070252556) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892722831) (lf 702645109250031640) (lf 13892722831) (lf 13892722831)) (node (lf 65424633258023) (lf 8855256902879259574312) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415315) (lf 747686059164614682) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204578791643) (lf 15570108436) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 50031738740763) (lf 927843783054745658) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074909) (lf 9371864819434403758126) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 1125997774183022642) (lf 8389369885) (lf 8389369885)) (node (lf 3178765) (lf 111061815083046) (lf 3178765) (lf 3178765))) (node (node (lf 99517413531813) (lf 9371765723749927010320) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459212463588810818) (lf 9150566955237920948296) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 16040927463) (lf 78074452492296) (lf 16040927463) (lf 16040927463)) (lf 3195187))) (node (node (node (lf 11342585993) (lf 3342703) (lf 11342585993) (lf 11342585993)) (node (lf 855780697969049742) (lf 9371720695450234617886) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436448785) (lf 1157507577135939598) (lf 5436448785) (lf 5436448785)) (node (lf 138555109966004) (lf 9224047654872394416142) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 82209907429036952849072136) (lf 918820090991370268) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9076653869361651925142) (lf 8855401018067335692328) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901717) (lf 1157560354500165658) (lf 8120901717) (lf 8120901717)) (node (lf 2089087) (lf 9224254824853300346902) (lf 2089087) (lf 2089087))) (node (node (lf 51129237069845) (lf 1144026463994478659) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341815) (lf 9372026952319524274228) (lf 4228341815) (lf 4228341815)) (node (lf 6376054863) (lf 13557309514) (lf 6376054863) (lf 6376054863)) (node (lf 3293461) (lf 135251876560946) (lf 3293461) (lf 3293461))) (node (node (lf 11745435815) (lf 8043492068447412797464) (lf 11745435815) (lf 11745435815)) (node (lf 128107132035269) (lf 9372081008709192351820) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474212521) (lf 107761266884616) (lf 128108474212521) (lf 128108474212521)) (lf 3178821))) (node (node (node (lf 5033385995) (lf 3506553) (lf 5033385995) (lf 5033385995)) (node (lf 11879702701) (lf 9150422816960100646942) (lf 11879702701) (lf 11879702701)) (node (lf 1522266157712302146) (lf 1157555955648282638) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 140204310323415) (lf 8560172033800502018062) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 30238650343447) (lf 981871586225709086) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622745) (lf 8855274919476792344620) (lf 12416622745) (lf 12416622745)) (node (lf 51133398278171) (lf 1157560355171254308) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445881518900173848766) (lf 9224480004834669281302) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 34636696870935) (lf 1144052852273938499) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819226783) (lf 9298122883533751631926) (lf 12819226783) (lf 12819226783)) (node (lf 778333) (lf 17249026170) (lf 778333) (lf 778333)) (node (lf 3473693) (lf 137452510462026) (lf 3473693) (lf 3473693))) (node (node (lf 92919941079177) (lf 6862900449926877265948) (lf 92919941079177) (lf 92919941079177)) (node (lf 129207314784459) (lf 9372081028500401651824) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930605) (lf 5682236762817187397644) (lf 68727060930605) (lf 68727060930605)) (lf 3490125))) (node (node (node (lf 112160656195725) (lf 3441023) (lf 112160656195725) (lf 112160656195725)) (node (lf 12215287987) (lf 9298140884738121613342) (lf 12215287987) (lf 12215287987)) (node (lf 14564368595) (lf 1157509776696098838) (lf 14564368595) (lf 14564368595)) (node (lf 16712016089) (lf 9076743918260092289038) (lf 16712016089) (lf 16712016089))) (node (node (lf 84628054252200188107210760) (lf 1116987273641484332) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8254873627) (lf 7896026214343152943150) (lf 8254873627) (lf 8254873627)) (node (lf 122610245001371) (lf 91270270517286) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260675) (lf 747687705345048612) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627843104910) (lf 7526983229984559317008) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548465) (lf 8043744288718243676218) (lf 1548465) (lf 1548465)) (node (lf 2105561) (lf 1157560359734657128) (lf 2105561) (lf 2105561)) (node (lf 3408169) (lf 1044950569519480914) (lf 3408169) (lf 3408169))) (node (node (lf 3154485259) (lf 6862999529118679597084) (lf 3154485259) (lf 3154485259)) (node (lf 114912724082829) (lf 17248092168) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192090799) (lf 9076473701182937939980) (lf 132507192090799) (lf 132507192090799)) (lf 3359063)))) (node (node (node (node (lf 1237135) (lf 3342691) (lf 1237135) (lf 1237135)) (node (lf 103365704188044) (lf 8043735265026314502172) (lf 103365704188044) (lf 103365704188044)) (node (lf 131405532717199) (lf 882794047046451212) (lf 131405532717199) (lf 131405532717199)) (node (lf 1153054011731804368) (lf 130851279847436) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13892837519) (lf 819738699561877528) (lf 13892837519) (lf 13892837519)) (node (lf 135802102669491) (lf 8043618178033072422952) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164759) (lf 882794047985975322) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144052860663447738) (lf 1044946171204288532) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 102815008792731) (lf 1116994970222878778) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389107741) (lf 9371873826633658515502) (lf 8389107741) (lf 8389107741)) (node (lf 14832853149) (lf 13154394180) (lf 14832853149) (lf 14832853149)) (node (lf 3162383) (lf 130853024677926) (lf 3162383) (lf 3162383))) (node (node (lf 98967590600869) (lf 7600977371862391160848) (lf 98967590600869) (lf 98967590600869)) (node (lf 125908377247941) (lf 9372026963314640552008) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 7231799291609604079624) (lf 16040911015) (lf 16040911015)) (lf 3326259))) (node (node (node (lf 110511187435657) (lf 3457393) (lf 110511187435657) (lf 110511187435657)) (node (lf 8781505959783715618958) (lf 8043564129339985739806) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448525) (lf 747686058359308302) (lf 14027448525) (lf 14027448525)) (node (lf 1135043460841767092) (lf 9076491716680959082510) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 7674566190327676371080) (lf 981870486714081308) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825655833) (lf 9372062974519473537064) (lf 3825655833) (lf 3825655833)) (node (lf 8120901657) (lf 1157516374705487908) (lf 8120901657) (lf 8120901657)) (node (lf 69826975227999) (lf 10067214358) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 85835946946058649289785356) (lf 1117005965339246659) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4228309023) (lf 8855274924974350483510) (lf 4228309023) (lf 4228309023)) (node (lf 6375989279) (lf 14094180434) (lf 6375989279) (lf 6375989279)) (node (lf 3277079) (lf 111063828348996) (lf 3277079) (lf 3277079))) (node (node (lf 12282355879) (lf 7379517368183718068248) (lf 12282355879) (lf 12282355879)) (node (lf 1044953874766045380) (lf 9298239990318203011150) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 136904835670185) (lf 111059801817096) (lf 136904835670185) (lf 136904835670185)) (lf 3342661))) (node (node (node (lf 24740957921293) (lf 3244411) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686313) (lf 8043681222930297585694) (lf 11879686313) (lf 11879686313)) (node (lf 119861130461395) (lf 141297310679060) (lf 119861130461395) (lf 119861130461395)) (node (lf 1144050661371723990) (lf 9224254820455253835790) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1252030385236410391) (lf 900812289283219496) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16711622809) (lf 8855364991469339918380) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694859) (lf 1157522971909570598) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056889) (lf 97866870046746) (lf 1056889) (lf 1056889))) (node (node (lf 52231030431771) (lf 7526956208386795044880) (lf 52231030431771) (lf 52231030431771)) (node (lf 516157) (lf 9372062982216054931510) (lf 516157) (lf 516157)) (node (lf 1056857) (lf 111061479817290) (lf 1056857) (lf 1056857)) (node (lf 3522847) (lf 135254024044626) (lf 3522847) (lf 3522847))) (node (node (lf 97318121808009) (lf 9297870667660967264284) (lf 97318121808009) (lf 97318121808009)) (node (lf 128656686547147) (lf 1319041) (lf 128656686547147) (lf 128656686547147)) (node (lf 1639378441600868396) (lf 78074720927756) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3490127))) (node (node (node (lf 1171471) (lf 711647910458277904) (lf 1171471) (lf 1171471)) (node (lf 29140480991253) (lf 9372080983420424912926) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564368581) (lf 10805755926) (lf 14564368581) (lf 14564368581)) (node (lf 2056315) (lf 9224416950041839468558) (lf 2056315) (lf 2056315))) (node (node (lf 972878685320454294) (lf 837765192699297838) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 138001260109979) (lf 7600896323561772761134) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003407790235) (lf 1107976778603741222) (lf 138003407790235) (lf 138003407790235)) (node (lf 3326211) (lf 111061680865316) (lf 3326211) (lf 3326211))) (node (node (lf 270365) (lf 6420223621556246741008) (lf 270365) (lf 270365)) (node (lf 1515681) (lf 9298140900131284402234) (lf 1515681) (lf 1515681)) (node (lf 9445732885817342951584) (lf 141303753916524) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3195179)) (node (node (lf 163830319906826) (lf 8043600157037493141532) (lf 163830319906826) (lf 163830319906826)) (node (lf 114912724033677) (lf 1157540562082611208) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507191861423) (lf 90169349013516) (lf 132507191861423) (lf 132507191861423)) (lf 3539287)))) (node (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (node (lf 3154436111) (lf 9371927859933582409756) (lf 3154436111) (lf 3154436111)) (node (lf 1071978771065200782) (lf 1157540562351046668) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 16980582613) (lf 8781695091172493295628) (lf 16980582613) (lf 16980582613))) (node (node (lf 1187857) (lf 711654507528044572) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 7600959370658021179432) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108004270019068054) (lf 1157536165243994138) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2072701) (lf 91269531746326) (lf 2072701) (lf 2072701))) (node (node (lf 102265185861787) (lf 963880277192015939) (lf 102265185861787) (lf 102265185861787)) (node (lf 16980091067) (lf 9371927869829187059758) (lf 16980091067) (lf 16980091067)) (node (lf 16980353229) (lf 1157540566109143108) (lf 16980353229) (lf 16980353229)) (node (lf 3375377) (lf 7453367409167124955186) (lf 3375377) (lf 3375377))) (node (node (lf 125356406571173) (lf 9372026932528314974224) (lf 125356406571173) (lf 125356406571173)) (node (lf 125358554284229) (lf 8855365009061525962828) (lf 125358554284229) (lf 125358554284229)) (node (lf 66528037642313) (lf 9076473698983914684424) (lf 66528037642313) (lf 66528037642313)) (lf 3350935))) (node (node (node (lf 1006739467) (lf 3211639) (lf 1006739467) (lf 1006739467)) (node (lf 3288719401) (lf 7379517371482252951582) (lf 3288719401) (lf 3288719401)) (node (lf 14027432137) (lf 17248141326) (lf 14027432137) (lf 14027432137)) (node (lf 66528440148023) (lf 7231871352502177021966) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 29139004497941) (lf 1144000075715338268) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825541145) (lf 7895990184446622285868) (lf 3825541145) (lf 3825541145)) (node (lf 14564384921) (lf 17248321572) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711701987074490430) (lf 8560199059796312801302) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 103914386186381) (lf 1144030862041055299) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523341855) (lf 9371846809433940754486) (lf 8523341855) (lf 8523341855)) (node (lf 17114587355) (lf 17248878696) (lf 17114587355) (lf 17114587355)) (node (lf 3473689) (lf 130855037943876) (lf 3473689) (lf 3473689))) (node (node (lf 22542605918217) (lf 9371864807339775852568) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874766045320) (lf 9372026969911710318676) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 9150634525732254580904) (lf 130851011411976) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490121))) (node (node (node (lf 9887652997286160605194) (lf 3416479) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 16174686377) (lf 9371864810638310735902) (lf 16174686377) (lf 16174686377)) (node (lf 1744981) (lf 141298384551956) (lf 1744981) (lf 1744981)) (node (lf 1144050110474928310) (lf 9530343438) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10671562903) (lf 783720897659125804) (lf 10671562903) (lf 10671562903)) (node (lf 67624059232283) (lf 9298140892434703007788) (lf 67624059232283) (lf 67624059232283)) (node (lf 104576584825608357357961290) (lf 11141128230) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105593) (lf 115459056353306) (lf 2105593) (lf 2105593))) (node (node (lf 86441664369572614550765582) (lf 6862891436130552741904) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 466993) (lf 9150485882748046737466) (lf 466993) (lf 466993)) (node (lf 1827025) (lf 1157562556744679498) (lf 1827025) (lf 1827025)) (node (lf 3309861) (lf 15972810860) (lf 3309861) (lf 3309861))) (node (node (lf 128104447385737) (lf 6420241642551826022428) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551710789) (lf 1157503178686709768) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826572574799) (lf 9076437672385918910476) (lf 69826572574799) (lf 69826572574799)) (lf 3227987))) (node (node (node (lf 43433863553039) (lf 918813493921603600) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416622771) (lf 7600842277067709333544) (lf 12416622771) (lf 12416622771)) (node (lf 48934106587159) (lf 88520753250326) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827243499579) (lf 909809593067159572) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 17044376608779) (lf 963865983540813870) (lf 17044376608779) (lf 17044376608779)) (node (lf 1126004373065261210) (lf 9297996778346138517550) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224371956933029609626) (lf 1157532868319674418) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3482023) (lf 130852890460196) (lf 3482023) (lf 3482023))) (node (node (lf 1319069) (lf 7600833256674315042832) (lf 1319069) (lf 1319069)) (node (lf 2105505) (lf 9372026955618059157562) (lf 2105505) (lf 2105505)) (node (lf 1925351) (lf 1126030759531855982) (lf 1925351) (lf 1925351)) (lf 3326251)) (node (node (lf 4094009381) (lf 7600896313666168111132) (lf 4094009381) (lf 4094009381)) (node (lf 990906280989720716) (lf 1157555955245629448) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 140203773255855) (lf 7231871351402665394188) (lf 140203773255855) (lf 140203773255855)) (lf 3375457)))) (node (node (node (node (lf 40134926082057) (lf 3211631) (lf 40134926082057) (lf 40134926082057)) (node (lf 61027123585039) (lf 6420241643651337650206) (lf 61027123585039) (lf 61027123585039)) (node (lf 7583965263) (lf 1157555955514064908) (lf 7583965263) (lf 7583965263)) (node (lf 16980418773) (lf 1107963581577723918) (lf 16980418773) (lf 16980418773))) (node (node (lf 44533509398537) (lf 810733699330375708) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802505322647) (lf 9371846801737359360040) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401685) (lf 1157552657918656538) (lf 5973401685) (lf 5973401685)) (node (lf 14020102025499227422780) (lf 8781451902290172985366) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 119859250970779) (lf 1144024264971190339) (lf 119859250970779) (lf 119859250970779)) (node (lf 12684992669) (lf 9372062977818008420398) (lf 12684992669) (lf 12684992669)) (node (lf 6376087639) (lf 1157560357318737988) (lf 6376087639) (lf 6376087639)) (node (lf 3490065) (lf 115460666966066) (lf 3490065) (lf 3490065))) (node (node (lf 161631296618535) (lf 7526974227183351070744) (lf 161631296618535) (lf 161631296618535)) (node (lf 12101532535098593321028) (lf 9298140910026889052236) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1621361844068098088) (lf 91268592222216) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3473729))) (node (node (node (lf 1812062219) (lf 3408249) (lf 1812062219) (lf 1812062219)) (node (lf 7583703085) (lf 7600896314765679738910) (lf 7583703085) (lf 7583703085)) (node (lf 14027399313) (lf 1157540562485264398) (lf 14027399313) (lf 14027399313)) (node (lf 140204444672215) (lf 8560090969007209201678) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1243039678521868309) (lf 837756396606275614) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12416639145) (lf 7896026213243641315372) (lf 12416639145) (lf 12416639145)) (node (lf 16711885001) (lf 1044925284308811812) (lf 16711885001) (lf 16711885001)) (node (lf 140203773386943) (lf 1107967979624955926) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8117414157133615939724) (lf 1144034160575987779) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325179) (lf 9150512902146787754038) (lf 17114325179) (lf 17114325179)) (node (lf 14967038111) (lf 17248927854) (lf 14967038111) (lf 14967038111)) (node (lf 3277083) (lf 127556905664586) (lf 3277083) (lf 3277083))) (node (node (lf 89464347826477860678582280) (lf 9372026936926361485336) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12175256454401242972170) (lf 9298239996915272777818) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 16040943819) (lf 8560199052099731406856) (lf 16040943819) (lf 16040943819)) (lf 3293515))) (node (node (node (lf 112710479126669) (lf 3539325) (lf 112710479126669) (lf 112710479126669)) (node (lf 168228903354419) (lf 8855401012569777553438) (lf 168228903354419) (lf 168228903354419)) (node (lf 12544200349672429731908) (lf 111061479538708) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 13872528070709319761976) (lf 909805197302775822) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 14429905047) (lf 927836086473351212) (lf 14429905047) (lf 14429905047)) (node (lf 67624193450011) (lf 9372080991117006307372) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003542139083) (lf 945847192018108454) (lf 138003542139083) (lf 138003542139083)) (node (lf 3195139) (lf 135250265948186) (lf 3195139) (lf 3195139))) (node (node (lf 122608365592719) (lf 6346391609265000529936) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564849) (lf 8043708259921224646714) (lf 1564849) (lf 1564849)) (node (lf 1810641) (lf 1157560358258262098) (lf 1810641) (lf 1810641)) (node (lf 3227943) (lf 137454926381166) (lf 3227943) (lf 3227943))) (node (node (lf 8560118005452542083208) (lf 7527055294175667142684) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928551661581) (lf 747686057956655112) (lf 59928551661581) (lf 59928551661581)) (node (lf 1648386740367253550) (lf 7231799293808627335180) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3391829))) (node (node (node (lf 9961593105863934074890) (lf 1080943082922860560) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12685058213) (lf 9297942731852075089960) (lf 12685058213) (lf 12685058213)) (node (lf 12618104422856315822162) (lf 1157560354231730198) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140204713140459) (lf 13153894420) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 50029725442059) (lf 1135002771931029550) (lf 50029725442059) (lf 50029725442059)) (node (lf 4094124085) (lf 9150485876150976970798) (lf 4094124085) (lf 4094124085)) (node (lf 8389369941) (lf 1157552659529269298) (lf 8389369941) (lf 8389369941)) (node (lf 3178761) (lf 97867675353126) (lf 3178761) (lf 3178761))) (node (node (lf 29140078370853) (lf 7527055287578597376016) (lf 29140078370853) (lf 29140078370853)) (node (lf 680003) (lf 9150512912042392404040) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 5239505895649074839560) (lf 15638241445) (lf 15638241445)) (lf 3506477)) (node (node (lf 59926403915789) (lf 8855274910680699322396) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322920481182758551566) (lf 141296639574028) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 9372026984762365821102) (lf 97865930522636) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3490145))))) (node (node (node (node (node (lf 1171593) (lf 3228003) (lf 1171593) (lf 1171593)) (node (lf 103365905588388) (lf 8043699236229295472668) (lf 103365905588388) (lf 103365905588388)) (node (lf 114912858300559) (lf 1157515273583230988) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225898279995991998988336) (lf 115458116829196) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 96217938927759) (lf 711652308504789016) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424633258007) (lf 9150404808059149271080) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748119) (lf 1157516374034399258) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204578660539) (lf 884756) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 50031738707979) (lf 963872580610580538) (lf 50031738707979) (lf 50031738707979)) (node (lf 8389107765) (lf 8855364992568851546158) (lf 8389107765) (lf 8389107765)) (node (lf 14832853205) (lf 1157562555134066738) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 115459861659686) (lf 3244301) (lf 3244301))) (node (node (lf 125905692598437) (lf 8043618164838932889616) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459212463857246274) (lf 9298140907827865796680) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 16577798375) (lf 7748272096877392019464) (lf 16577798375) (lf 16577798375)) (lf 3227955))) (node (node (node (lf 13490069641) (lf 3375473) (lf 13490069641) (lf 13490069641)) (node (lf 1071961176731410598) (lf 6715398556030482104350) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7583965257) (lf 725164211931660302) (lf 7583965257) (lf 7583965257)) (node (lf 138555109834932) (lf 6051225688587089690638) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 82209907429036952849055752) (lf 927827290380328988) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9076626847213796245654) (lf 9150548923247225389096) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385241) (lf 1125988427864424474) (lf 5973385241) (lf 5973385241)) (node (lf 69827243729007) (lf 111060741341206) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 33537051025421) (lf 963883575726948419) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341807) (lf 7600896327959819272246) (lf 4228341807) (lf 4228341807)) (node (lf 8523604055) (lf 13557047370) (lf 8523604055) (lf 8523604055)) (node (lf 3326229) (lf 137450899849266) (lf 3326229) (lf 3326229))) (node (node (lf 127005338443943) (lf 7379454317788934766616) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107668906181) (lf 9150548944137946316878) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803273) (lf 7453367386077380771848) (lf 136905372803273) (lf 136905372803273)) (lf 3195205))) (node (node (node (lf 614411) (lf 3539321) (lf 614411) (lf 614411)) (node (lf 11879702697) (lf 9297996769550045495326) (lf 11879702697) (lf 11879702697)) (node (lf 1522266157846519874) (lf 1157560353694859278) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 140204310323383) (lf 882783599538503694) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 47830836387863) (lf 1080950779504255006) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622837) (lf 7600977387255553949740) (lf 16711622837) (lf 16711622837)) (node (lf 51133398212635) (lf 1125990077601628196) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105473) (lf 90170288537626) (lf 2105473) (lf 2105473))) (node (node (lf 52228882915351) (lf 5756068777307456864272) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325167) (lf 9371909859828724056118) (lf 17114325167) (lf 17114325167)) (node (lf 778329) (lf 945866983227408458) (lf 778329) (lf 778329)) (node (lf 3490077) (lf 127557442535506) (lf 3490077) (lf 3490077))) (node (node (lf 128104447402149) (lf 7526983236581629083676) (lf 128104447402149) (lf 128104447402149)) (node (lf 129207314800843) (lf 9372081032898448162936) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722466349) (lf 6051171644292049518604) (lf 62129722466349) (lf 62129722466349)) (lf 3359055))) (node (node (node (lf 112161729937549) (lf 3506559) (lf 112161729937549) (lf 112161729937549)) (node (lf 12483723443) (lf 9371927861033094037534) (lf 12483723443) (lf 12483723443)) (node (lf 121510330785989) (lf 747686058896179222) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712016057) (lf 1044913186124136462) (lf 16712016057) (lf 16712016057))) (node (node (lf 84628054252200188107194376) (lf 1135001672419401772) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 103916399648923) (lf 9150404811357684154414) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407855819) (lf 141298385125414) (lf 138003407855819) (lf 138003407855819)) (node (lf 3285391) (lf 7231925407792333471780) (lf 3285391) (lf 3285391))) (node (node (lf 8191210140627843072142) (lf 7895918111459421437968) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548449) (lf 8855401027962940342330) (lf 1548449) (lf 1548449)) (node (lf 1777825) (lf 1126027460996972648) (lf 1777825) (lf 1777825)) (node (lf 3424553) (lf 1071972167417954386) (lf 3424553) (lf 3424553))) (node (node (lf 3959791627) (lf 8043591149838238384156) (lf 3959791627) (lf 3959791627)) (node (lf 121509793849541) (lf 909815644542287880) (lf 121509793849541) (lf 121509793849541)) (node (lf 140203907735783) (lf 6125012663782550487052) (lf 140203907735783) (lf 140203907735783)) (lf 3424599)))) (node (node (node (node (lf 1368207) (lf 3178857) (lf 1368207) (lf 1368207)) (node (lf 846773498580074636) (lf 8855419025868775440412) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1071978771065200842) (lf 10805673996) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1153054011731804336) (lf 135249326424076) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 13892968591) (lf 927825091357073432) (lf 13892968591) (lf 13892968591)) (node (lf 101717107859607) (lf 8855274917277769089064) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568621101266) (lf 10805788698) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1144052860663316666) (lf 90170020102166) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 120407194837147) (lf 1135009369000796218) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107381) (lf 9150548926545760272430) (lf 12685107381) (lf 12685107381)) (node (lf 14832804045) (lf 17248583748) (lf 14832804045) (lf 14832804045)) (node (lf 3211535) (lf 135251071254566) (lf 3211535) (lf 3211535))) (node (node (lf 1026919682631073957) (lf 7896125277042280857616) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1026937276964864197) (lf 9298276015816687157320) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16577781927) (lf 82472499068936) (lf 16577781927) (lf 16577781927)) (lf 3391797))) (node (node (node (lf 110512261177481) (lf 3482023) (lf 110512261177481) (lf 110512261177481)) (node (lf 1071961176664227982) (lf 9297942726354516951070) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027448521) (lf 1157516373229092878) (lf 14027448521) (lf 14027448521)) (node (lf 2023543) (lf 6567779558648170446862) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252850316) (lf 1080949679992627228) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825639465) (lf 9372080988917983051816) (lf 3825639465) (lf 3825639465)) (node (lf 14564384981) (lf 11006148641) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711704186634747966) (lf 130851950936086) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 85837127663781805736280084) (lf 1135020364117164099) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341879) (lf 9150422830154240180278) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 14093918290) (lf 8523603999) (lf 8523603999)) (node (lf 3293463) (lf 115461874925636) (lf 3293463) (lf 3293463))) (node (node (lf 1035927981531660455) (lf 9371765728147973521432) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 972891882211803272) (lf 9372026966613175435342) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 9150666052579048063176) (lf 115457848393736) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3375433))) (node (node (node (lf 42333143965709) (lf 3277179) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879686289) (lf 9150485867354883948574) (lf 11879686289) (lf 11879686289)) (node (lf 14363033811) (lf 88521021014036) (lf 14363033811) (lf 14363033811)) (node (lf 1144050661371723958) (lf 111060204470286) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1252047977422454807) (lf 1080956277062393896) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1531963) (lf 9298086849239174463532) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 882796797234806822) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056881) (lf 107762474844186) (lf 1056881) (lf 1056881))) (node (node (lf 34636696838159) (lf 7895891089861657165840) (lf 34636696838159) (lf 34636696838159)) (node (lf 516153) (lf 9372080996614564446262) (lf 516153) (lf 516153)) (node (lf 106390194915959185433296928) (lf 141300801044554) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3178789) (lf 137453047332946) (lf 3178789) (lf 3178789))) (node (node (lf 128104984289445) (lf 9371657643955939688476) (lf 128104984289445) (lf 128104984289445)) (node (lf 128657491853515) (lf 17247862817) (lf 128657491853515) (lf 128657491853515)) (node (lf 1639371844329504812) (lf 8559928838321111941132) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3539279))) (node (node (node (lf 25839664226315) (lf 774698305241579536) (lf 25839664226315) (lf 25839664226315)) (node (lf 11363464596172608782372) (lf 8855211866882985787432) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14832804037) (lf 17248206870) (lf 14832804037) (lf 14832804037)) (node (lf 69827377979483) (lf 9224443971639603740686) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7969822190145161576584) (lf 900815587818102830) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 855787295844221082) (lf 8043618181331607306286) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9224371956933029675210) (lf 1157560355305472038) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3350935) (lf 115459727441956) (lf 3350935) (lf 3350935))) (node (node (lf 270361) (lf 9150341744470226436112) (lf 270361) (lf 270361)) (node (lf 2105529) (lf 9371927876426256826426) (lf 2105529) (lf 2105529)) (node (lf 2900034) (lf 137449758998636) (lf 2900034) (lf 2900034)) (lf 3244331)) (node (node (lf 163831125213194) (lf 9371765730346996776988) (lf 163831125213194) (lf 163831125213194)) (node (lf 121509793800333) (lf 1157552656710696968) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773485231) (lf 7453223273088327909388) (lf 140203773485231) (lf 140203773485231)) (lf 3391835)))) (node (node (node (node (lf 22541666230281) (lf 3244397) (lf 22541666230281) (lf 22541666230281)) (node (lf 7449468967) (lf 9372026939125384740892) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 1044923633632083980) (lf 1712209) (lf 1712209)) (node (lf 16980582581) (lf 882783596853755918) (lf 16980582581) (lf 16980582581))) (node (node (lf 9346855575561) (lf 756690503801831452) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968418967) (lf 7896107275837910876200) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568621101206) (lf 945844442769276954) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 68727732019293) (lf 7453232285785140805654) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 119857371906203) (lf 1080973869248479299) (lf 119857371906203) (lf 119857371906203)) (node (lf 12685058221) (lf 9150666020136072118318) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 1157552660737228868) (lf 14832738461) (lf 14832738461)) (node (lf 3408145) (lf 882803390747803698) (lf 3408145) (lf 3408145))) (node (node (lf 1368103) (lf 9372080975723843518480) (lf 1368103) (lf 1368103)) (node (lf 125358554316997) (lf 9298086866831360507980) (lf 125358554316997) (lf 125358554316997)) (node (lf 66528037642281) (lf 9224047651573859532808) (lf 66528037642281) (lf 66528037642281)) (lf 3375425))) (node (node (node (lf 1812045835) (lf 3252619) (lf 1812045835) (lf 1812045835)) (node (lf 3288719377) (lf 8043600158137004769310) (lf 3288719377) (lf 3288719377)) (node (lf 16174948557) (lf 909815644944941070) (lf 16174948557) (lf 16174948557)) (node (lf 69826975031351) (lf 91268994875406) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 46731190542357) (lf 756691603313459230) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639529) (lf 8855220876281263800364) (lf 8120639529) (lf 8120639529)) (node (lf 14564368585) (lf 909817295487451172) (lf 14564368585) (lf 14564368585)) (node (lf 140204578889967) (lf 9224281846451064619030) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 121506572230797) (lf 1080981565829988419) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325111) (lf 9371864823832450269238) (lf 12819325111) (lf 12819325111)) (node (lf 14967070879) (lf 1319020) (lf 14967070879) (lf 14967070879)) (node (lf 3490073) (lf 135253084520516) (lf 3490073) (lf 3490073))) (node (node (lf 57727112241189) (lf 7896134288639582126104) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443753096) (lf 9150666042126304673878) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579047833768) (lf 135249057988616) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3539273))) (node (node (node (lf 9887797121270329483274) (lf 3441021) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16174686353) (lf 8043708244528061857822) (lf 16174686353) (lf 16174686353)) (node (lf 48933972369429) (lf 141299189956628) (lf 48933972369429) (lf 48933972369429)) (node (lf 2039929) (lf 130851414065166) (lf 2039929) (lf 2039929))) (node (node (lf 12282224791) (lf 837764093187670060) (lf 12282224791) (lf 12282224791)) (node (lf 4228341811) (lf 9371927868729675431980) (lf 4228341811) (lf 4228341811)) (node (lf 104576584825608357357895706) (lf 17248337958) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105585) (lf 127553684439066) (lf 2105585) (lf 2105585))) (node (node (lf 87421577519247) (lf 7600761199080276983824) (lf 87421577519247) (lf 87421577519247)) (node (lf 96718788214909369626001440) (lf 8043699252721969889338) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105567) (lf 1157552661676752978) (lf 2105567) (lf 2105567)) (node (lf 3326245) (lf 16509747308) (lf 3326245) (lf 3326245))) (node (node (lf 6789194545579406164104) (lf 6862963500321660567580) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 42336231399437) (lf 141296371138568) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574767) (lf 9224011624975863758860) (lf 69826572574767) (lf 69826572574767)) (lf 3277139))) (node (node (node (lf 43432789794827) (lf 927820693310562320) (lf 43432789794827) (lf 43432789794827)) (node (lf 103915996995749) (lf 8043564134837543878696) (lf 103915996995749) (lf 103915996995749)) (node (lf 65427317907539) (lf 141297311383574) (lf 65427317907539) (lf 65427317907539)) (node (lf 1702429936701104186) (lf 11006148628) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 32437673631771) (lf 981880382318731310) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126003273486450842) (lf 9371783754641110941742) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6241869909) (lf 11946696754) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 135250937036836) (lf 3514795) (lf 3514795))) (node (node (lf 1319065) (lf 7895981161854204739600) (lf 1319065) (lf 1319065)) (node (lf 9445588753034933305504) (lf 9372062984415078187066) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 15705358564) (lf 1157562559160598638) (lf 15705358564) (lf 15705358564)) (lf 3375405)) (node (node (lf 3020201997) (lf 7822257242551085383708) (lf 3020201997) (lf 3020201997)) (node (lf 1695823) (lf 1125988426656464904) (lf 1695823) (lf 1695823)) (node (lf 9372026984762366017742) (lf 91268860657676) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3408225)))) (node (node (node (node (lf 1188972293469110281) (lf 3244399) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 91277957943850287122137102) (lf 6862963501421172195358) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465169) (lf 1157562552583929868) (lf 5436465169) (lf 5436465169)) (node (lf 16980287669) (lf 5682272792713718054926) (lf 16980287669) (lf 16980287669))) (node (node (lf 82208726765350394861289480) (lf 819740898585133084) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 135801968320663) (lf 9371864816135868874792) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401673) (lf 141297579819034) (lf 5973401673) (lf 5973401673)) (node (lf 14020102025498287898684) (lf 107762206408726) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1286173) (lf 981896874993221699) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 9372080992216517935150) (lf 16980091053) (lf 16980091053)) (node (lf 6376087631) (lf 1126007669787672644) (lf 6376087631) (lf 6376087631)) (node (lf 3522833) (lf 127555295051826) (lf 3522833) (lf 3522833))) (node (node (lf 161631833489447) (lf 8043483061248158040088) (lf 161631833489447) (lf 161631833489447)) (node (lf 12101460473106039078920) (lf 9371927886321861476428) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1621357445551554600) (lf 7231925392399170682888) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3506497))) (node (node (node (lf 122891) (lf 3424633) (lf 122891) (lf 122891)) (node (lf 3288670225) (lf 7896044219945569435678) (lf 3288670225) (lf 3288670225)) (node (lf 16174948497) (lf 1044923633766301710) (lf 16174948497) (lf 16174948497)) (node (lf 140204444672183) (lf 9224173755661961019406) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1243039680132481045) (lf 900806791725080606) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12416639129) (lf 9371765739143089799212) (lf 12416639129) (lf 12416639129)) (node (lf 14564270233) (lf 1157552658589745188) (lf 14564270233) (lf 14564270233)) (node (lf 9445881521099734106334) (lf 1125982378402873366) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 990895282853224588) (lf 1117024657037197379) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819292335) (lf 9371900852629469298742) (lf 12819292335) (lf 12819292335)) (node (lf 17114587343) (lf 16510099574) (lf 17114587343) (lf 17114587343)) (node (lf 3293467) (lf 13556875338) (lf 3293467) (lf 3293467))) (node (node (lf 89464347826477860678565896) (lf 9372080980121890029592) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12175256455500754599946) (lf 9372026973210245202010) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250187) (lf 909801898767892488) (lf 16846250187) (lf 16846250187)) (lf 3342667))) (node (node (node (lf 112711552868493) (lf 3359103) (lf 112711552868493) (lf 112711552868493)) (node (lf 168229171789875) (lf 9371909846634584522782) (lf 168229171789875) (lf 168229171789875)) (node (lf 12544200349672429731860) (lf 141302814277652) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16712130793) (lf 8560235084195285319694) (lf 16712130793) (lf 16712130793))) (node (node (lf 963870386419859607) (lf 963864884029186092) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 3959840795) (lf 6863008546213539004462) (lf 3959840795) (lf 3959840795)) (node (lf 121510733373595) (lf 1157540564095877158) (lf 121510733373595) (lf 121510733373595)) (node (lf 3219847) (lf 137449289236506) (lf 3219847) (lf 3219847))) (node (node (lf 7010483411371519295630) (lf 6420178585559972954128) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564833) (lf 8855364999165921312826) (lf 1564833) (lf 1564833)) (node (lf 2105565) (lf 1157562557281550418) (lf 2105565) (lf 2105565)) (node (lf 3260711) (lf 137455463252086) (lf 3260711) (lf 3260711))) (node (node (lf 8560118009301034123400) (lf 7600842270470639566876) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100344237589254090412032012) (lf 1157516372826439688) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1648379043718479918) (lf 82472767504396) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3424597))) (node (node (node (lf 9961593105864873598986) (lf 1116971880478695440) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 846777897163571364) (lf 9371729708147047514152) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12617996333166656897046) (lf 1125988427595989014) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 140204713140443) (lf 909834881834975252) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 50031738724379) (lf 1144009971319988270) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124077) (lf 9371846805035894243374) (lf 4094124077) (lf 4094124077)) (node (lf 6241820701) (lf 141299190431794) (lf 6241820701) (lf 6241820701)) (node (lf 3211529) (lf 801732000385220646) (lf 3211529) (lf 3211529))) (node (node (lf 160531650773029) (lf 7895990169053459496976) (lf 160531650773029) (lf 160531650773029)) (node (lf 1613893) (lf 9371873840927309676616) (lf 1613893) (lf 1613893)) (node (lf 1876165) (lf 76974940848136) (lf 1876165) (lf 1876165)) (lf 3359023)) (node (node (lf 90673421238059478307602444) (lf 9150422815860589019164) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364644900102929465358) (lf 1157507577001721868) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9372026984762097385646) (lf 801717706734059532) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3514795))))) (node (node (node (node (node (lf 1237129) (lf 3260771) (lf 1237129) (lf 1237129)) (node (lf 96768634421388) (lf 9371864809538799108124) (lf 96768634421388) (lf 96768634421388)) (node (lf 131406606491851) (lf 747686058225090572) (lf 131406606491851) (lf 131406606491851)) (node (lf 111225898279995991730552880) (lf 127552744914956) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 113811198713999) (lf 774702703288090648) (lf 113811198713999) (lf 113811198713999)) (node (lf 65424633159703) (lf 9371765736944066543656) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068499) (lf 801729254693158938) (lf 135804653068499) (lf 135804653068499)) (node (lf 138004481663163) (lf 15972810772) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 10404369013426366930954) (lf 981886979388497978) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4094009373) (lf 9150512897748741242926) (lf 4094009373) (lf 4094009373)) (node (lf 14832853197) (lf 13153894433) (lf 14832853197) (lf 14832853197)) (node (lf 3293453) (lf 127554489745446) (lf 3293453) (lf 3293453))) (node (node (lf 125906229469349) (lf 7600959357463881646096) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111747322053) (lf 9371927884122838220872) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257831) (lf 9076437670186895654920) (lf 15638257831) (lf 15638257831)) (lf 3277107))) (node (node (node (lf 13490135177) (lf 3408241) (lf 13490135177) (lf 13490135177)) (node (lf 1071953480082833550) (lf 6862972508620426952734) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436416017) (lf 1157509776159227918) (lf 5436416017) (lf 5436416017)) (node (lf 136354744402100) (lf 6567734522651896659982) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 114908697059469) (lf 954848888547205148) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653869361651826838) (lf 9298239969427482083368) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901705) (lf 1157562553523453978) (lf 8120901705) (lf 8120901705)) (node (lf 69827243728991) (lf 115458787917846) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 51129237069837) (lf 981897974504865859) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341791) (lf 7896044233139708969014) (lf 4228341791) (lf 4228341791)) (node (lf 6376054815) (lf 17248632906) (lf 6376054815) (lf 6376054815)) (node (lf 3162391) (lf 909824988512075826) (lf 3162391) (lf 3162391))) (node (node (lf 12282306727) (lf 7527046284777389129752) (lf 12282306727) (lf 12282306727)) (node (lf 119310502109321) (lf 9371909873022863589454) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803241) (lf 8781532959386884407304) (lf 136905372803241) (lf 136905372803241)) (lf 3227973))) (node (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 9371783745845017919518) (lf 11879702673) (lf 11879702673)) (node (lf 120410953392339) (lf 1125988427059118094) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204310192311) (lf 8781532962685419290638) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47832447000599) (lf 774711499381112872) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416524441) (lf 8043699245025388494892) (lf 12416524441) (lf 12416524441)) (node (lf 67626206978075) (lf 1157562554194542628) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056895) (lf 91269800181786) (lf 1056895) (lf 1056895))) (node (node (lf 34636696870927) (lf 6346364587667236257808) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325151) (lf 9150666024534118629430) (lf 17114325151) (lf 17114325151)) (node (lf 778321) (lf 1044946175029739594) (lf 778321) (lf 778321)) (node (lf 3359007) (lf 14093746258) (lf 3359007) (lf 3359007))) (node (node (lf 128104984289447) (lf 7600770212876601507868) (lf 128104984289447) (lf 128104984289447)) (node (lf 1053962173398221003) (lf 88520216551438) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 68726792233005) (lf 6567680478356856487948) (lf 68726792233005) (lf 68726792233005)) (lf 3440975))) (node (node (node (lf 112161730035853) (lf 3539327) (lf 112161730035853) (lf 112161730035853)) (node (lf 12483739827) (lf 9298239963929923944478) (lf 12483739827) (lf 12483739827)) (node (lf 14832804051) (lf 1157516373765963798) (lf 14832804051) (lf 14832804051)) (node (lf 16711884985) (lf 8781695092272004923406) (lf 16711884985) (lf 16711884985))) (node (node (lf 828750302635278472) (lf 1144008871808360492) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015911276699) (lf 7379535394676855488558) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410684874907) (lf 1071947981584711718) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293443) (lf 97867541135396) (lf 3293443) (lf 3293443))) (node (node (lf 1318945) (lf 8043492064049366286352) (lf 1318945) (lf 1318945)) (node (lf 2105533) (lf 8855419042361449857082) (lf 2105533) (lf 2105533)) (node (lf 2105553) (lf 1157562558757945448) (lf 2105553) (lf 2105553)) (lf 3457321)) (node (node (lf 3959808011) (lf 6863008536317934354460) (lf 3959808011) (lf 3959808011)) (node (lf 112713566560397) (lf 1157536164036034568) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735759) (lf 84671790792716) (lf 140203907735759) (lf 140203907735759)) (lf 3473751)))) (node (node (node (node (lf 1368215) (lf 3211625) (lf 1368215) (lf 1368215)) (node (lf 1433647) (lf 9150566931048665137180) (lf 1433647) (lf 1433647)) (node (lf 999913480378728590) (lf 909815644810723340) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1153054011731607728) (lf 137448349712396) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 113811198828687) (lf 1080947480969371672) (lf 113811198828687) (lf 113811198828687)) (node (lf 135802102669479) (lf 9150422822457658785832) (lf 135802102669479) (lf 135802102669479)) (node (lf 999917878962176150) (lf 17248239642) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1135045110511911098) (lf 7453223278585886048278) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 120409073885339) (lf 1144016568389754938) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107373) (lf 9371909855430677545006) (lf 12685107373) (lf 12685107373)) (node (lf 16980353237) (lf 909834887673495620) (lf 16980353237) (lf 16980353237)) (node (lf 3244303) (lf 137450094542886) (lf 3244303) (lf 3244303))) (node (node (lf 125355869667493) (lf 9371864802941729341456) (lf 125355869667493) (lf 125355869667493)) (node (lf 116561924391109) (lf 9372062992111659581512) (lf 116561924391109) (lf 116561924391109)) (node (lf 1108016365787996326) (lf 7748308125674411048968) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3424565))) (node (node (node (lf 110512261243017) (lf 3506545) (lf 110512261243017) (lf 110512261243017)) (node (lf 1450033) (lf 8043591150937750011934) (lf 1450033) (lf 1450033)) (node (lf 16174948559) (lf 882794047180668942) (lf 16174948559) (lf 16174948559)) (node (lf 69827109511255) (lf 90169483231246) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7674638256168252850312) (lf 1116978477548462108) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825639449) (lf 7527055302971760164908) (lf 3825639449) (lf 3825639449)) (node (lf 14564384969) (lf 11007172644) (lf 14564384969) (lf 14564384969)) (node (lf 115457138711704186634616894) (lf 135249997512726) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 85837127663781805736280076) (lf 1144027563506122819) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228243487) (lf 8855337975369133785142) (lf 4228243487) (lf 4228243487)) (node (lf 14967070935) (lf 17248698450) (lf 14967070935) (lf 14967070935)) (node (lf 3408153) (lf 127556503011396) (lf 3408153) (lf 3408153))) (node (node (lf 1384489) (lf 7379535382582227583000) (lf 1384489) (lf 1384489)) (node (lf 1044949476249731208) (lf 9372062995410194464846) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9150666052579048063144) (lf 127552476479496) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424585))) (node (node (node (lf 42334217707533) (lf 3342715) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686381) (lf 7600977379558972555294) (lf 16174686381) (lf 16174686381)) (node (lf 14631469267) (lf 141297579147284) (lf 14631469267) (lf 14631469267)) (node (lf 1144050661371592886) (lf 115458251046926) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1252047979033067543) (lf 1116985074618228776) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 33539064487963) (lf 9371873825534146887724) (lf 33539064487963) (lf 33539064487963)) (node (lf 67626072694811) (lf 11140382753) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105599) (lf 9224254827052323602458) (lf 2105599) (lf 2105599))) (node (node (lf 86441664234464075638292494) (lf 5829873768000938803216) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 516145) (lf 8043681238323460374586) (lf 516145) (lf 516145)) (node (lf 1827037) (lf 1157555959674814538) (lf 1827037) (lf 1827037)) (node (lf 3195173) (lf 15570141288) (lf 3195173) (lf 3195173))) (node (node (lf 101716168319113) (lf 6862945485923151052828) (lf 101716168319113) (lf 101716168319113)) (node (lf 128657491869899) (lf 137449759055994) (lf 128657491869899) (lf 128657491869899)) (node (lf 1639378441399271468) (lf 639588120148426764) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3162451))) (node (node (node (lf 25840603766799) (lf 783705504496336912) (lf 25840603766799) (lf 25840603766799)) (node (lf 11363464596172608667668) (lf 6862972514117985091624) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 990910679573217476) (lf 1044923634303172630) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69827377979451) (lf 9224480000436622770190) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 972878685320454280) (lf 918829986596020270) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1126004373065261234) (lf 8855274920576303972398) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8191345281055680184474) (lf 1125991177113255974) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3416479) (lf 127554355527716) (lf 3416479) (lf 3416479))) (node (node (lf 270353) (lf 6420241635954756255760) (lf 270353) (lf 270353)) (node (lf 1450145) (lf 9150666026733141884986) (lf 1450145) (lf 1450145)) (node (lf 1892581) (lf 141304022384748) (lf 1892581) (lf 1892581)) (lf 3260715)) (node (node (lf 163831125229578) (lf 7379535384781250838556) (lf 163831125229578) (lf 163831125229578)) (node (lf 990906280989769924) (lf 141296371859464) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203773452495) (lf 7748371178268217606156) (lf 140203773452495) (lf 140203773452495)) (lf 3490139)))) (node (node (node (node (lf 40133852274697) (lf 3309933) (lf 40133852274697) (lf 40133852274697)) (node (lf 7449468943) (lf 8043537107742221467678) (lf 7449468943) (lf 7449468943)) (node (lf 5436465229) (lf 141296640294924) (lf 5436465229) (lf 5436465229)) (node (lf 16711983285) (lf 9529622542) (lf 16711983285) (lf 16711983285))) (node (node (lf 44531361898505) (lf 774704902311346204) (lf 44531361898505) (lf 44531361898505)) (node (lf 105015642742935) (lf 8855337967672552390696) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553951382) (lf 1157540563290570778) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727732019261) (lf 97866601611286) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 981886983952629915) (lf 1117002666804314179) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685058205) (lf 9298239972726016966702) (lf 12685058205) (lf 12685058205)) (node (lf 16980353181) (lf 107762944933956) (lf 16980353181) (lf 16980353181)) (node (lf 3440913) (lf 9224254840246463135794) (lf 3440913) (lf 3440913))) (node (node (lf 30239724216359) (lf 6346382606463792283672) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 9371909871923351961676) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 84671522357256) (lf 62129453998121) (lf 62129453998121)) (lf 3408193))) (node (node (node (lf 106507) (lf 3277175) (lf 106507) (lf 106507)) (node (lf 7583703087) (lf 9371765731446508404766) (lf 7583703087) (lf 7583703087)) (node (lf 14027432081) (lf 1157536164438687758) (lf 14027432081) (lf 14027432081)) (node (lf 1684415537923154006) (lf 97866064740366) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 46732801155093) (lf 774706001822973982) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639513) (lf 9297942734051098345516) (lf 8120639513) (lf 8120639513)) (node (lf 16711885013) (lf 1157536165915082788) (lf 16711885013) (lf 16711885013)) (node (lf 140204310388959) (lf 9076843001849941131286) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 990879889489084556) (lf 1080983764853276739) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819325103) (lf 7896134305132256542774) (lf 12819325103) (lf 12819325103)) (node (lf 14967038159) (lf 2105452) (lf 14967038159) (lf 14967038159)) (node (lf 3522841) (lf 137452107808836) (lf 3522841) (lf 3522841))) (node (node (lf 57727112241161) (lf 8855401009271242670104) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 9372026971011221946454) (lf 1663051) (lf 1663051)) (node (lf 9150666052578913616040) (lf 137448081276936) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3195211))) (node (node (node (lf 9887797121271134789642) (lf 3473789) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1466419) (lf 8043735266125826129950) (lf 1466419) (lf 1466419)) (node (lf 51132995624981) (lf 1318932) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710259286072) (lf 135249460641806) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14429708439) (lf 900814488306475052) (lf 14429708439) (lf 14429708439)) (node (lf 67624193450035) (lf 9298239971626505338924) (lf 67624193450035) (lf 67624193450035)) (node (lf 121510733439179) (lf 909818394999078950) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162371) (lf 10335649818) (lf 3162371) (lf 3162371))) (node (node (lf 122606218076311) (lf 7895909104260166680592) (lf 122606218076311) (lf 122606218076311)) (node (lf 1564861) (lf 8855355991966666555450) (lf 1564861) (lf 1564861)) (node (lf 1826977) (lf 141301337915474) (lf 1826977) (lf 1826977)) (node (lf 3162407) (lf 16778215532) (lf 3162407) (lf 3162407))) (node (node (lf 8560118009301034123428) (lf 8043555121041219354652) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59928551710733) (lf 725164211529007112) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129856700463) (lf 9395404812) (lf 62129856700463) (lf 62129856700463)) (lf 3293523))) (node (node (node (lf 43433863667727) (lf 963849490866397200) (lf 43433863667727) (lf 43433863667727)) (node (lf 12148170917) (lf 8855220874082240544808) (lf 12148170917) (lf 12148170917)) (node (lf 52232641470487) (lf 1071945232067444758) (lf 52232641470487) (lf 52232641470487)) (node (lf 1702428837122097210) (lf 11140382740) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 50029859676187) (lf 1080959575597277230) (lf 50029859676187) (lf 50029859676187)) (node (lf 1126004372998078618) (lf 7600959373956556062766) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241869901) (lf 1157536166854606898) (lf 6241869901) (lf 6241869901)) (node (lf 3547567) (lf 137449960325156) (lf 3547567) (lf 3547567))) (node (node (lf 1319057) (lf 6715398548333900709904) (lf 1319057) (lf 1319057)) (node (lf 565315) (lf 9371864833728054919240) (lf 565315) (lf 565315)) (node (lf 1908965) (lf 1126035157578367094) (lf 1908965) (lf 1908965)) (lf 3391789)) (node (node (lf 7315234853) (lf 7896044218846057807900) (lf 7315234853) (lf 7315234853)) (node (lf 61028197556239) (lf 725157614727577612) (lf 61028197556239) (lf 61028197556239)) (node (lf 9372026984762366017710) (lf 747674511205515276) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3440993)))) (node (node (node (node (lf 1188989886728896521) (lf 3260783) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 131403519221903) (lf 7527046288075924013086) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436448841) (lf 88520215658510) (lf 5436448841) (lf 5436448841)) (node (lf 15369674933) (lf 7231799294908138962958) (lf 15369674933) (lf 15369674933))) (node (node (lf 82209907356971112272592904) (lf 837755297094647836) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 7010591510958326464662) (lf 8855364989270316662824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401625) (lf 1071945232335880218) (lf 5973401625) (lf 5973401625)) (node (lf 16980599005) (lf 7453367393773962166294) (lf 16980599005) (lf 16980599005))) (node (node (lf 15944730714125) (lf 1080976068271767619) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091037) (lf 8043618184630142189620) (lf 16980091037) (lf 16980091037)) (node (lf 8523604059) (lf 1157562556342026308) (lf 8523604059) (lf 8523604059)) (node (lf 3178773) (lf 11946262578) (lf 3178773) (lf 3178773))) (node (node (lf 161631833538599) (lf 6862900447727854010392) (lf 161631833538599) (lf 161631833538599)) (node (lf 12101532535098123517960) (lf 9372026965513663807564) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 128108608430249) (lf 97865662087176) (lf 128108608430249) (lf 128108608430249)) (lf 3522881))) (node (node (node (lf 5033287691) (lf 3449251) (lf 5033287691) (lf 5033287691)) (node (lf 7583703081) (lf 8043618172535514284062) (lf 7583703081) (lf 7583703081)) (node (lf 1728595) (lf 1157552657113350158) (lf 1728595) (lf 1728595)) (node (lf 136905775440087) (lf 107761669537806) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1243039680132513813) (lf 927828389891956766) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16711622839) (lf 7527109346167288709164) (lf 16711622839) (lf 16711622839)) (node (lf 16711884953) (lf 141298250907684) (lf 16711884953) (lf 16711884953)) (node (lf 9445881521099733975230) (lf 9076870023447705403414) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1302559) (lf 1135039055815114819) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 8855401025763917086774) (lf 12819292319) (lf 12819292319)) (node (lf 14966972575) (lf 17248993398) (lf 14966972575) (lf 14966972575)) (node (lf 3391773) (lf 130855440597066) (lf 3391773) (lf 3391773))) (node (node (lf 97318121824421) (lf 6346391615862070296604) (lf 97318121824421) (lf 97318121824421)) (node (lf 120410416455883) (lf 9298276037806919712880) (lf 120410416455883) (lf 120410416455883)) (node (lf 137454927306954) (lf 8781559980984648679432) (lf 137454927306954) (lf 137454927306954)) (lf 3391821))) (node (node (node (lf 112711552966797) (lf 3383707) (lf 112711552966797) (lf 112711552966797)) (node (lf 168229171806259) (lf 8855419026968287068190) (lf 168229171806259) (lf 168229171806259)) (node (lf 12544200349672429617172) (lf 17247862804) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16712130777) (lf 945833994321805326) (lf 16712130777) (lf 16712130777))) (node (node (lf 13745439023113) (lf 981879282807103532) (lf 13745439023113) (lf 13745439023113)) (node (lf 8254873651) (lf 7379517380278345973806) (lf 8254873651) (lf 8254873651)) (node (lf 122610245066955) (lf 1044926383820439590) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227907) (lf 945840591391571994) (lf 3227907) (lf 3227907))) (node (node (lf 8191075032088930599054) (lf 6862900443329807499280) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2105535) (lf 9371873833230728282170) (lf 2105535) (lf 2105535)) (node (lf 1810593) (lf 141302814310504) (lf 1810593) (lf 1810593)) (node (lf 3309863) (lf 8560235117180634153034) (lf 3309863) (lf 3309863))) (node (node (lf 8560118009301034107016) (lf 7895990175650529263644) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100344827939109294114897932) (lf 882794046778015752) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1648386740299874350) (lf 8559964867118130970636) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3473749))) (node (node (node (lf 10671497359) (lf 1134986279256612880) (lf 10671497359) (lf 10671497359)) (node (lf 1499191) (lf 7379517376979811090472) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 1157562553255018518) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067163867) (lf 13556596756) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 32437673615371) (lf 837769590745808950) (lf 32437673615371) (lf 32437673615371)) (node (lf 4094124061) (lf 8855355985369596788782) (lf 4094124061) (lf 4094124061)) (node (lf 8389369933) (lf 1157555958064201778) (lf 8389369933) (lf 8389369933)) (node (lf 3293449) (lf 107763280150566) (lf 3293449) (lf 3293449))) (node (node (lf 160532187643941) (lf 7379517363785671557136) (lf 160532187643941) (lf 160532187643941)) (node (lf 11953868503918762827842) (lf 8855401035659521736776) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1876133) (lf 5682236760618164142088) (lf 1876133) (lf 1876133)) (lf 3506479)) (node (node (lf 97318390243469) (lf 9297996768450533867548) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920488879407095822) (lf 725164211797442572) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 9372022478413690945710) (lf 107761535320076) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p28804 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x217c42e472990921ca2602c5790725300e6028c0306e933166628cc706e940b60ba90210ac60dd2815c13104de1d043c7c83f0f1d40a62c38574a04f16041f740e782ea039a0aec17102b9314e6288c5306e9409639d902390421dba810c17501d9407e19b82f2a03b05c419c815ca037163400848e991d21d6280cc5890ae91c3e41a870e8d671b1c29286b2a02f1ad42c48652a02b16e42ba50138d8e1aca808c6cd0c0e403e1aa882b105a1e6a2e5c6c90d9a172a806c853104d402e41a884aa01315fc2ba47e390be1f8a412c8250f8b217c3e250078ed2204e4238812a00b3f9c0cd4bab900615b2580c75d0e5720843954ab78daa1b443678bb10baa2eaa547c6d1156e2c02546c6d50da21b3c58e8b190b822c0a544c6d50da62a3c54485931519400e0208ff91f313ee61de8fb903dd1bb63b084450dda1f62800c03d1fff084c0f74ffd9f9e1d5a7fdc00503b92bfe36a86d315fd3fd637687728dd31ba42dc86d10d9e1a246478ff506f63dac2728d2e9feb16e436886cf0d160104166868909823fd47c84ff99f461dc27fac6d50d9e083c10985fb18660fd42058f751a4d3fce1de8fb91f313f6e37687608e730504084807d0e721c36424870c9f371b740cf4f9585063f6c7e94d578f0e1b945dac6e300052d1e36a86d30b2e16645a34aff8b2e16645da48e990921f423dcc8350f711ba636886cf11d21ba43444a6d870a1b663d186d90daf1b5c00146e991d21b4436786e915fe355c34582cd14da32840208d690aee15fc6b08cc11f3606d40fb8f678eda05f437087508eab1bb43aa4a6d832a0b345368c971a2601041bb8f671f213e367bf81e894db0dec16685770afe3e041b38371040a0db40ca81d70daa32746408a6d1935355e7ca88e90ae92bfe7ca88e90aea23a43748f951aae1b44367868b059a15e41bd8aff1ac23e0464d4aff859a3e34166858106ce0dc4102819506be08941bd8aff194201047bf8f9a95ff15e41b68371032a16040eb86d50da6180c10a8b1514ee2adc2cc8aff07122be26abc1950daa0dc41b683671ab215d42c085791972075c1028d551aae29b60da81f70c0629b27cac6e91f2a34ba7f0c3e707293e5647486d10d9e1a2c7f082cd0ade15742aa86e909de1304369856306e60d9c31086231f76114c134813908de3fcc7fc8ff518023e5464e8c8103f23fc40f44ff986e20d9c1f3820500cd3fde1bd84429feb0dec1668f6d0eda1b843e984429fe732846608d6900823e6c0fb8ff183023f3c3b447cf9f5a1f3a7c6c37b193a3dfc7c6471f908e1c7a7f7c035023e041a59cc5d90baa2ce27f6c00703b91f5e3f887d69fd720843ea4fe986f615b27f3c56d0eb221244014fe588863f8e3ea86e51fa13f8647486d10d9e0d9c1af82ed0d153f7e10c819e8dd323a436886cf09ca1ba43454fdd85063f262b68fc904bd1b763ac86dd0f06097a7edc19f1ee21e0a7ecc25b0f063f5e36e875903393f561408c7a9fa70a0c12f4fd1900e15b23c0c7811f9f211c3a64703908e1c0a7e6c3791f093dee7bd87b89f9715b412e8fc9900e3f1641087869f17009405746e9859a13047c58ca11a9e01041bc8fc51ad21ba40f88fc79efe07b2374cca1008215741b983671f9207b43b886e90f763efc1eb8fc69f9315741b9836703f23f1e60d813900cd3f166a7837907a22fcc7df4fc38b0a35c27e0c63516353efe1bc804507753ef63198bae9f6b180c7da4fbb8da61b4413b86229eeb2fcc1de4ab78daa1b447ba8ab69f731dc47dbc7f10f753ed636a88f70ad93ece3b586dd0eb2066a7c2c3bb0f721b8436fc6df00052fce7c487b891d31b4436785bd11d21a345f98d3699ef099c13f819e97e733dc1bc84c1032a0d7c1b882250ae615c47c28803100a1b7437087590eda1ee402283bb1f6a08547d98bf29f6b3dd40f54fad908e1e8a7c2cfab19ed2fce0ca835f06e2089436a86d31f0a084c621819d035e16bc6b081b7000a2fca7c2cf851f593ece36986cf04fe19346b8828304ce33fa7d8c38707dd3ebe0028be29f5b01141bc876b0f6e07ac1dd8f758daa1b442e285c7162d33de2b88c931a9e353410a8cf71ee93e5e0cf8f799f2e1d627bacf6b0ad933de0208803100a1b7437087590eda3e640f582dd03e207dc67b8cb704ce063c13f81af03312ade55b85c1156923a60ca835f06e208942de85730da61b3c1668f750c9a3de47d68d4f1aa208547b6876d0dc220142b686d30d9e23a447e863111f13eb61668fa91ef13eae1bc856c9f53010c7d3c3791f4b15b44048fa38dd21b9c0014fa182fe3e7e001874d108e1b5a7cec11f00ad3e6e7b681ed1f2707dc6604f8d9eda35a27bccc931f2a0de47c94f7586ce0d7c17682cd0ae209fc1308f7519263e540228f8c9eeb09fc7bc8f751f3301040f74f7584fe3dd27bcc041042a353c6b483791ef21ba43af8771033a07b40d781f103ee06346604f978dba1b6e36d80029f2b08546504f93808a3e462b68f7d03dd3e3e41a876c9f1b3dd40f74f8b9ed60b347c08c8e9f131b847c3c8050ad93e1636e8759033d3e0e10a8d3a977717142e38bba9f033db47bfc56d1efb1db47bdc83510093de664786e70082000a7bbc2151eda3dd60cf8f738ed63dc642487589edf085463c4f6d808208540f74f6b86f2349a7b4c58d0c993d9e6ac821519b9) (ReplayFast.packedGroup 6 0x1b445d186c5151a294c085810d16b22e7416b84f90d352a36367836d06be0cbc1958b0306a2068c7d5829e900f1b4c3678ba105621b1441d88018cb6164411f47978da61b3c5d084ab05621b445d183050daa2e7c214824102de086c02381790d8a15541b9835f04de1e3437787150e5e1e5c05080e106aa01ac060814d02ca294a10dc37106ce082410d423f8ace158c01483b284371b3c3698ba10daa2e7c10d859316ee165454e8763131e1b445d1855d06e60d9c56485c3182e012c11f47638ace0dcc1b8802d016108fe09e8a068437200459a86cf0af605e43698ba10daa15741b98367027a281c4038a9d0b6e16bc2c182b50d9e1b445d183670aba0dcc09e8a070616140c0b5856306da2d244c7821b00262af210dc6d50d9e2e7c214823f0da22e8c362837106be06f43b187650dde1bc442887170f3220a434e80a306aa181c035821b04562a325a4c6d50d9e2e7c11f86d317421b142b3837306e202c4009802b037a26cc3b384ab0de6210432d48078d9e201c59088010da22e8c36a8b9f0ace0dcc1b8818303a62b2405889ad131d2cd62bd86d50da6161c0e285ae900f20042bd86d30da209a4311480186ce0dc436786d5173e1b445d18d5f0b86082456447d58f460e12372c8010ad9110e36886cf0ada201c37287870faa097422182cd0ce21a2c6b34b338ada3dec1dc4abd802a28da543c6f3105528de07789b293db0dc41b38204935b04740f885c3009601a460b45b78b6e15bc2da47b1905a1ec24c1c37106da3fea315c6d50da606240c185b689ff074c0c743518d9e1b545a486d316960d445998593094e10943688b4d0d8a158c1b9836d09fe2af411d85c30c1220a4378883d0c56196a27fc4ff0aee1b4c36886d506a2188c2db882786e20d9c3e0c183040913fe36786d516921b445a686d316960d4459985931abe170459a85c3157a129c2b1837306da13fc023805d00be260c4f68a370c570adc83389ac89ff1b3c36a8b490da62d2c1a88b330b261b445a68d5f0b862af41b88367041110862be839287bf15f41ca43518ace18ac009856307661644839837d0d9e1b545a48a87166a10843688b4d0b8213fc3629075008e0f7c3df87c10dde1bcc41388570c120d4434e50758d9e2a1c59a862b0026159c1b98371016241fc4c150738c56004c59ec5630ace0eb2543cd370c56004c36786d516921b445a685670ac615742e19087157a41cc4c18a8707e60ed4023805f0b2227b451b862b00261b3c3698b4b0ac60dcc1b684ab20e928de36886cf169a0c2c28186d5169210a4120816f0da62d2c36283730cb620ec41e86ef0de21cfc38b87f7025e02842a680f1029201ac8288a36950f1b3c36a8b490da22d342e18abd210e18ac00986d316961b142b1855d06e60db41b3837d070e2cf425184fb150e164432d883b0dde1f6c22f80ef135a02d483e4a878c56004c2b38563076518ae36786d316961b545a486d1169a159c2b1837106da41ec2c88595150e42045f783b503be170c2e08581157a2cd40c183870c5541fe36786d516921b445a685c1182e013483f50818d9e1b545a486d3169641ec2ca8029150d41fe83289eca0f71b3c3698b4b0daa2d243688b4d0ace158c2ae837306da34dc2e185c1157a2cd4843908521020fcc023805d00be260c4f6816f0482140c185907f0e2a1bbc39f812f026241ec25589ad2106001c07550878d9e1b4c5a5856306e60db415b908720e9421636986d1210a2fb42bb8620a10b1b3c3698b4b167a128c3688b4d0d8a196c42086f30ece20f437887170daa2d2469b85c1166a170c55e85670aba0dc41b3908520fe0fcc106838902f206f43158183150d41fe023805d130605bc83f5087856a0adc543802f1359421611f8241150e00b44c150838ac60dcc1b680eea1031b3c36a8b490da22d341c38b350b822fbc1d48d5ea0f703c436786d316961b545a486d1169a1b142b3855d06e60d9c09c89ed0cb641ec08f883d0b8617043788abd166a1c5c1f9805d1306090483fc429014941f64f6805f027941ee18585030cb61a7483cc83b20ef214c428507581de26b2839c56706e60dc402e80b0a0e31eac3aa8180a0df1d4c3d4c7f10f511cde37b8736a0db0e043d1c56d0f4641ae42388008bfb305c0fa8cbe8bf717f42b985faa0d3158c1b9836d20cf03ac00380eea0cb15741b983670279418e1758266a0c30de401f83b8a0bf15fc7dd46e3888a000c3ea88210dc541762c485f4a0b70bac08947d39f1e1f4a3abc01f0df71d5c42386faa0b33f9c0cf50578da21b3c34484e90dd13eae1b8835f001e002c11146e18eda1b844028faaa0ab07c47be50538496060c0ea50498866412281dc5550d9e40ea828c35f0aaa058a827c173027140be2a6902f08bd413622684eea097090c1045049870e0eb2524c42d0a624104524856b077e12d41ca46118daa10e4308504783460752822c5550aae0dd2821c6d50c2141062828507072940fe3cb83549efb15b47be81eaa07b180c2ee4a49885a103a514ca4900e601c45144a49949201bc57b4cc7998e0d5280dd01b0c9940ee20784130b7617da81cc6f70ffd40de378883ca06b153439f88530fe940ce0d18222a06305cc28a805f027540be3fa87fb90a61f6a3e1c6f50ff615323bdc4ff0b8e07f41ef877b0ffa1f0a663c79510bb)) (q (ReplayFast.packedGroup 6 0x29a458c832f046a0c24050809d0a8e037c0a987470df220e432d43098d9e1b4c36a8bc1056e12ac36287170de220f432d42d58daa05342b3823f0b3e0dc41af82d5206640ea16ac14d0d9e1b544c98bad04fa2c640398c3284fb0dc41af9032829b1b3c36a899320d226ec0b680471552005411e814d0e2a09f43788717014a02740358ac884fb08f400a86cf0da61b545e082b7095605b436285670ac61cc43b2883d01c603041d98591037619640ca862d15b5053636786d513262aa411e9069137600543698bc1056e12ac0b680470d8a001400380090062053405287170de21cc441e80e315b618b432b414d8d9e1b5436985670ac61554211841d00b22eb4207841307ce0eac2c185770b5d042e36786d513261b4c5e0906913760adc255816d0d8a159c2b1855504fa042c211841d084e01645d68b8b05aa2aa400a80e517aa1cd4002800700121bd42078c4b10860f9c56d814d07550b5636886d30ac600a411f90490b46188213ec6cf0daa41a44dd837106be08d411e823916322aa456c81a304fa2f540028222829b18b42c8865882171b3c36a89930da62f0483489bb056e12ac023837106da2c840098017002a2e2c554823f0b222d2c0ea827d15b201841b3855d06e604e436886cf0daa2f0c18486d3178241a44dd82b7095605b402386c50cb6417c41e814d18aa1bc4534879902160d5416a8b7284fb004c1b683710d9e1b5400a8aa9169607540bc8017171608fc2c886d317820adc25586c51692414c591827d04dd2d2e36a86cf0aaa0dcc1af800d001e068c6108165163201bc5344b498da21b3c36a8bc30aba0dcc1b6836706160c141808a1516462dcc09c9053021600340d18a69184201bc58c4b2182da03940528b1b8e6220fc38b414d82da20f442186f10dea1c5c3cc873501420d540a680e09607159c2b1837106da07741d9871495b71b5436785630aaa0db41af8495054e2edc063835089a313445de4ac98d9e1b542b3837106e602bc4c985630aaa10742138423175a2e2c02c840f07ce0eb255ec21719d11e4642f8790953b0dcc1b6856301d52a3681a812e94a71ff439a4a379f063352503c6d50da61b3c5e08baf1636175c69d4801861604c23bbc7771a191e5e36a86cf0f2e164c40047978daa1b3c3cb8b8a9367248c3f949ad8e6220fc3fb46f38de61c62069c5630aaa0dcc1b6835f01a640840028164931f1d1c0a8492390be1d1a419c6390f0620a642488328eef2f8c1cc8d328a871b5436886cf0a861ddc5e148078162264a400c59915511e5e2ca8a9a8ef31b4c36886cf178a18cc5dc47778b8a2b6a2a1c6d50d9e150a3bac37106da0d9c1af8009001e40b238ac6d50da616dc3678bc113762aa45c5859900362fb22fecd011faa33b22a1c5c10b8e2b620c2c6d50da6159c2b1837106da07541d685870b59016602c86cf0daa2e7c3688ba3030a170c4f68ac884fb196c3c68853107506160c28cfd00b232fc367827d164209ac62f427d86da0d9c13e444387520e420e4c6d50da6161c0e485ae830b150c221800f001a0612221cbef00b232fc367837106da110a0c2c1850b221b543678b9f0ace0dc41b980af131e090436284290c1220a4378883d0da62e841b6836706be40b44d984ab056e196a2a1c1850d9e1b4c36885630aaa0dcc1af8007000a31d4620816514a615dc0a086230c42327483489b3018603141a88b9704c2123c223811a8887075467281b315390b5e37b871c83fb0dc402c86cf0da22e8c36a8b9f06ce083456485c30bf9061602c89ed00b21b3c3698ba10da22e8c36a8b9f06e20db456485c31abe164c2ca8b77153a077c016898f135a281c032906480b31b3c3698ba10da22e8c36a8b9f00b22a742ca81851592063c2e1857b1abd06160c286cf00b22a7436986d506e20db41af818920be07f459a85af0b06161411282a116060d440cb8cd483fb061482f818904d21b4c3678ba10daa2e7c02c8a9d0b2a248c3688ba306ce0d7c67d862108a60b5c0fe85730d161a2422182ed09d235520fec6d30d9e2e8436a8b9f00b22a742ca905f03fa0b5e67d86cf06ce0d7c6b382ef05be2d620fec6d30d9e2e8436a8b9f00b22a742ca8185031215d42dc8d6103fa1b3c0c2818916064054136c37106be08ee112821b801a08a20fec217042a30fc0068ce0830b01640a7c57f0321016610d804702f21b3c3698ba10da22e8c36a8b9f0d8a01645bb84250b26053c5648183030a1b4c3688622829f08ec2e1830903fa1824806877680b3086c02381790d9e1b445d186d5173e0164009802d131e05bc1208429014a1c543778777029e2c840c18ac90b860c240fe414f8d9e016401789b3005a09b44c740598436011c0bc86d30d9e2e843688ba30ac60dcc1b682d7131e016450380670a060c2c0c18b210562053c0598a36829f05ac81540598ace0dc41b980af00d6086c02381790d9e1b445d186d5173e1b142b1855d06da0d9c02c8ac90476170c1848bcd17de07f43ba87790df21bcc3a3885701de317c09c869d1366037c078854318ea053c0aa8a5285af086c04982d70306019216bc6cf0ac60dcc1b68b21146e09b636986cf17420ac43688ba3060a1b545cf824102de05e4362855d06e60d9c25587970166281c09c88070dde1e34428826d05ae0d543cc86f1107a200216bc2570d9e) (ReplayFast.packedGroup 6 0x7f204cc6cf0daa0dc41af836706da030481689bb0ace0dcc03f80b10216264a044c02f01821b3c36a855506e60d7c044851d0a422eb4534808b02c90226260802b023a0464260802b01e200bc06086d50d9e158c1b9836d0132108c0758089137602cc591826106a2031c5db84a30da61b3c2b185550ae6193424a40d38aaa03041af837302ca1b5436986cf0ac6034c00689bb091e192c56d44a38aaa00bc060835f06e600ac08e811502ca022c1e7442386ce0d7c1774089805e030403f86d50d9e158c1b9836d01d62fec04489ba87b30db41af829f0b1a0a8a04cc4c10da21b3c1ec402b805e030403f86d50da21b3c2aa837306be0584534802b177a03dc2908c01084626ec0618351011202cc5918099194e0f662de868881331b4436786d517860d9c1af866b0ce22dcc13082f081131b3c36986d517820adc25586d117860c2c281816b00fe1b142b3837306e204b439f86ef0e5e1fd4072854d00260264403402b805e030436786d50ac60dcc1b6812f0d9e1b540158089176602d4627402b8d9e1b541af8555005e03041b9816114d20d9c0a280f516e60f645d98423137602d4015866b05e5108e01780c115390f6636786d5005e03041b9856306da0224097c0eb1375022636786d506be155401780c106e6058453486d117861b4c5e086c50ac6157425582b7018a2edc223849109e218b4335830b0a061a6c83c865680571b4436786d517860c2c281816b00fe1b4c5e086c50ace0dcc1b884a30d36214442a88590dde1bc437a872f0fea1f743a2854d08be20041ec81fd077e2eb420e841913262e2c05887630056004c55489bb056a0392017c02f00fe1b54367837106da0d9c1af820d15b2022409781f7180504be04486cf0daa01fc1b38371005e083421140898d9e1b5439a86ef10a21b445e1830b0a061b1434e402f811204bc39a86ef0fb61b4436786d51786140c03f86d31782159c2ae837106ce13441f9837d070e16045d984a308be02d44dd802f0412063a268c059056301fc1b8836709a20ac460b44d180fe1b54367837106ce014426842b18412150a0e1c5810725022636786d50562070c0448b2301661d9a268c20915b1070e09786d50d9e1b4c5e087970b6e001c6384089825e1b3c36a81830386074c56c89830d9e1b5403f856706e60dc40568993009630240448bf885631b3c36a86d117861cd437786d317820c2c3c6817905622c8c268862b03061e5c62e44d18da21b3c36a8bc306161cd437788510a061b1434e816b0e7e2004211c1f915b10ac6158826e825f1b5436787350dde0f745d9856706e20dcc03f80b11326214439f86d117860c2c28186c50ac60db434e84d101de26ec0598b23084604bc1da838700b201342a18bd10306005455444238d9e1b541b9836d0ac603bc4dd80b31646159c1b8807f0162264c5c587150846060c0258ad889a31b3c36a856706e20dcc03f80b113261b445e1850302d61574400804d03fa0fcc1c38b8b0d9e1b542b3837106e601fc05889930ac60db40778bd5002e26ea1eec6cf0daa159c1b8837300fe02c44c987db0e7e1b445e1850302d61b4c5e0855d09460f74400845f009a0df43bd43dd8daa1b3c2b1837306da02d41ee44238d9e1b542b3837106e601fc05889930ac60db45e8801707bb03bc4dd412f966a1b3c36a856706e20dcc03f80b113261cd437787bf0e7e1b445e1830b0a0605ac2ae8555167a0df41c38059009a108c0978c0907ba03c437483b7183a13cc268477b87e607f239ac6d10d9e1b545e1830b02d601fc3698bc10d8a159c2b1837306e21cbc41d8735164641a44dd84ab056e038c0708013016a02c45d98993002a005c5548b8b131e05e40c18ad900961dec41e83b48ef708e41be838700b2108c3bd498f8d8a0dc41b681df107b164432d47358d9e1b4c36a8bc10e5e1cd43b3d06913751cd6158816b095602cc07047318da61b3c2c682930c991be641687668b471b4c36884690c410c2641f873085ab11bc31241398f320d52044c6d50d9e0dc41af806b05a901fe36786d501120c24005800d0102020c58c85fb00fe3dbc633407f8d9e1b54044906913760c2403f8a6901062eb4295808116320cbc002800d16061644005806b0da62f0415b84ab02da011c3688bc30d8a15741b9836d06ce0d7c56d80c30c5a0d4432c829f107220ec37c86ef0e8e1cfc0a880f10272285428180f510022dcc059826116450c2636786d30daa2f042b3837306e20d7c0578009004a008c3cb85b7187e338416ac22304262c62044c6cf0daa264c0448555000a0d7c1b9800702ca29a4004906913760dc41118b1900de0b546168c23042a2b6c2c48c4285ab1b54367808900120dc41af800504462c6451b814d8daa1b3c2b3903b0bf5022636786d5132641a44dd808902172e2c00b8be2813b1b5436986cf06e20db42c185ad0ae215ec82385f68113053408586cf0daa264c3698bc120d226ec15b84ab02da1b142ae837306da0d9c11f859105aa01ac006809d175a10742d18b19011229a42958309069e08e456c9053164602cc32d8a15107204e437c80f1131d0c2636786d520d226ec0b680470611168e36786d520d226ec0b68047046a0c2618480a0813b0b54035814d047e164436786d520d226ec4c9810b0da62f0415b84ab02da011c362808b011a))) (q (q (ReplayFast.packedGroup 6 0x1b4c36787971555264e6ba821519e11bd6619800d0de9263e35285de8c671b4c367863293171b543698b07160a164c57b48558f2e281a37ac74518661b4c36785630aaa0dc41b6835f044a002c24a82a7146e34fc319c6f50c6618c43178ae28c671b3c36986f506a218cc587481b9092206a401cd71042a33b23b6c6031add1d162c1858b0e6a3dac3a2820f0eda200c66c48058b262a92401c97120091db63a2820f1ed61cd42c4858b0b0601144c5876d1f211eee6ad84a31a351db63d9883d1306011416682df1002332c67d856d1006202440288490fe220d43ac87bb0eda067c7df81eb10aa20aa4c5c58b19e216246bc80451ed6262c6828801059a3e42400c36d06be20024c5c28320b1261e405856c8e8b1d1469349719a9206dc0028be69003099c3bcc00b054d1d1636a86cf0bf60fd47b587350b16160c02287451002260c3bc856d101220143f888350f761db41dc81ed107a34dc42ac6d50da61b442e385c510a32efc5538599171120f62b3856304f91de63bc8fc6905733946b5828319f920060228f750f6719cc33880228ef307c42b78d5f03ee063c65e47458ade159c2b18bf307720f446b783d31a3e09f41c841a58aba1554279836706be0bcc3688801107a354c64982e3105635240d287790f6506966a7837106be08940d2858d0e8a0262415cd4f06e20d7c2c38585044a20ac6a8483d9a8601141bc8f9110770b8c647482b8d4a1eca400cf6b1002354c649880785c6400a400cf6b1a8601142c4858b0b063e441718c9b190a328c2b6880310921d640cd819f036e0a1c5ec800718c51f762b783908fb7011459947bf80823f1a3d9c6cf00462c4c3388af48f1b2ad42e98ab08ef72afc4ea804d12e110462b385550e6a10423bccaed0cda2bca3bacc1b03f235a23b3cac10cde2b4a3b1c5d90bae00aa3a5cca105c635d23a3c97b131601dc4b147458d4a35423a1c07100e628aa3a0cb9b1732170c563473f80b21b543688b930ba62b142e18b948e6b15cc2b38555081e1c62397caf716fa17545bc471d9452261a38dc3791fe51c6636a86cf06e20d7c2fd85f50b16088a38ac16b016a0acc072461b8c3615d2389c24d01591bde29986c28deb2b947e08b0c8de30a0c16f819f0ddf3dcc0f443b1887a095405743af875e15841d8469d863e1a82315c4330a0e15aa2d1c6cd0c0d167e0b9813c888715e422142b5895e14dc216856a856315344d98152826305bc0268501026103b615b84ab0a9a26b407040238d9e1b441b9836d0046002c2b1800501da26f462c8c6d01be2f8a13ec005076506f615a81bc813b0f9c03140278e3a1e843da402589ce1232011c6d10d9e1b4c5e2802b004a2e442c98d330da21b3c2aa835f004e0024009802b0da62f140128b910b261094362856706e2008c4ca824104fa181c2e884130456027213ec6d10d9e1b4c5e284a70056164c212882f0ffa1ecc1d0402780561b4436786d3178a00945c885931a661b3c368856706e20dcc0578995004a1b54369855506be16dc0138413013a068c115409d8da21b3c5d8802b163a175c31540278daa1b4c04e85b6804b1b542b3856304fa009401383b30b060ac481d402784fa00942e8802b0d9e1b442d18995085209040b786d3178a1b141b985630aaa0d7c00980070052009c0b28aad137a29ac2ca82b50956181c415882d10821ccc32c80e30c5a167a158c6d50da6159c2b1837106be0ecc1d68579206616ba13ec6cf0da2168c4ca8bb1056209f47d5862b8da21b3c5d886d5163a17ec0398c4284fb1b443678bb10c560ac42d189950daa0dcc2b1855506da0d7c0768165137a29ac0388bd3188600542fd827d155918ae158802b08361b3c36885a3132a09040b786d3178a1b141b9855506be004c003802902ca2ab4535859500e2181c051882f0c131ff438d45a386e6159c1b88f8a85631b44367802b0da6158c2aa837106be17442eb8b1d04561dd40d5800f001226f45a6901b056100962b385550825008e36a86d306e6159c1b880af004a008c2db40a1848210a4050459f818a12545dc42b1892a0ac22a1c5951a6514762bb834b8b0a15d2095c16f00e214ac05087130e32217c41687470e8605441a5812a89a307dc65e44a38afa168a158c6d10d9e1de41588bb8884721641eec7fd0e890ed61bb906c8563031c63d423f8afa15d2044c0891426280408189cc8113022452380f716d907f665086031935042e08582e305ba3412097c6f70e95042e65382df1911034e8078608813300ac36986cf16ea1654548408981fa03d4532407f85c607b2017c19719c100ae36a86cf0aba0dcc1b3807f005604f450a402b805601fc2b3855d05620fc40fe402b813200ac36a86cf01122ef4273802f01821b5436785630aaa0dcc1b6835f000a05942478a69176e031409740998daa1b3c01580f101a602645d940d38d9e1b4c36a8bc106e20d7c1b3836d005e030481689bb056e12ac2b3837300fe02c44c986d117860c2c281816b0d8a158c05a83dd025a1bbc3a0872f10761bc4072865b0fba005c2c8845f17160df41da40998d9e1b541b8835f06ce0db401780c1205a26ec2b3837300fe02c44c9802b01122ef427385630aaa02640858015155208fc2cf848f01a62edc0628a6882171b3c36a856706e20dcc03f80b11326158c5e8804d2092) (ReplayFast.packedGroup 6 0x1bd23b6c02f0aaa158c2c6848d0352159c2c38d330ac61db44c1c0090765215642a8ba692cb01cc03b8964900717546b8402f804a200c2c4879700d60d7c1b8822b005e260c2c289cd1366281e69987618da61d824d6c6d50da626b2401c02f004a01ac2b1855506e20db41af848d0542281c11587971005281e017835f06da0a842b18555091a009403585730da21b3c1b882230e6a1c644c9868b1a863354109863307fa0b7c68047458daa1b4c3a249938ae61b44367836706be0bbc176882589d61a222a1c6d313262a22017c0250ac6155401785890b0a1e5c4128471091e26cc2a18cd50ae615542b3802500d6104c41583cf098234cc697837b0dda066c0db800717c5150e012879700d60d7c1b8822b0aaa159c20986d50da62c14583854314e52096012802f0b121e5c36986cf0c9e09fc41249ed8da21b3c5858b0915d627563378d42937b0b34800485186ce0d7c37482f29057293469d402f805e34fa405cf7f20011d864158a0714f2164c538402f8ac61554246802500d60dc41af8223005e1e5c319827f1a7633547ef87610f26202c7f48d2e900b1b543688b050b862c223cbc213157900be01285630aaa12342b785830f2e00bc13f89b319aa084c0cf875910921dac402818f004a084c01e81f103d52016012803d1a6e07ac3f7c1f719651db6369876d0fdd00be4ea858306e20d7c012806b044618cc4de8805140221440174805842633823cbc5630aaa12341b6835f054e1e5c2b78fbb06e2160c36a86d30da20db40eb89ed100a2aec59f8b4316822a042e185951abd29361fb8d26900b33541438c6c8edb1b4c3b68aff100926265268afb00de2622428c6d3042218c431a8850805f1b4c3678a65042200bc54d4a658c6218d45c047ef8eda2e042ca8a948e9b06042b6906b0e99134e26986af0fde1ff44324a378daa1b3c397481d906a2072509c8470e9a05f24cacf710f49212e33c8f891095260e36986cf0ac615544c1482b8daa1b4c41549938b2a2d4a41ecd05050231fa37ac7971a7d009601286f51326163436785730da220f4345499386be1bd436785730da2009434586890da6158c2aa836705da13a4619800b13070f64247864e90ab2cdc3188ba490a32bfc55247979a5e11e4636476d8daa1db237ac6f5004a30cc2b986cf0da21a2c34487971a7620f41b8835f044a1b542b3855506da0d9c15082ed09d6103400585fd06a22ce442a8d3e8f2f1b3c2b986d10d161e5c41ec2eb0dd233523cbc58306da0d7c150883d130634cc500800b0bfb284c63385fd050a332a3bcc2110daa1b4c3bc866f15122dbc2cc8b508ef31b5436986d110a11db65518aff16fd009601286f5801a30ca108c6d30d9e00ac3cb89950b2e2e3a012c77904221bd40128c330eda09fc3248801146e209666a8d2f06f641623b6c585107a260c1b8835f044a1b5436986cf0ac61554327800b091e139c3b68a37132634cc50388251629281e2ca859715f5264e36886cf14fa29ec3368a748edb1b543698d751326359c3b6882b962a29dc412c59915f100961af836d004a0a9c0058c32804b0dc41af8779044a084437a85630aaa00940058495146e200e3198d3e9003139c22840258ae6159c2b18555188630b46228413042a18cc01283ce8d8b002c24742118d8a16346a18211100234fc352802b0c0634da400c7790d8a003462142918daa1b4c2b1855516de18c43178b2b16ca0a4424a46c5842216441b3835f05e61de436a86d306e20db411286c5107620045788aef0b2a164c5378ae7005300a40ee48018ef228da3b9c7630daa1b3c5ae85d516bd1b161b8835f044a0d9c1798ca71aea33c44c986c50216099c13f819f0ec21e4c4058fb51add1b1636a86d315e22bbc7b685951f65084610885871a651a9e3b986790f26213a108c2110b0a34ca108c35f14ca0d9c17988010421181e424875919ed08461b8835f0ef208941b382f30dea0edc0858a07042228dc1fec35f06da0a8436a86d10d9e2bd45798aef15ba19b457683bf15d21704415421186be0db415086cf07fa200c1088ce90d4a1d8c5af43fd8daa1b4c3678aeb15ea2bc45778add0c62174c6b8421186be0db415086d50d8a200c10a821119fe0a0c1a88b2b164a1a9c20d8607104a0ff2503ccf11326281a532c36706be0bcc3bc86cf06e231246218229187e309c2c3858505c630b462282150d4a2bd23bcc58b0b12160c619877919a928567f184448ef320f44c18d331a7e1de4143800b18d91de61b6835f0ef2280636a86d314022d1c59785951661284e2fe8283050e31a2503cd791f2a3412500c6d50da62a0c542859314fd27562c189cd8ace158c00383b2937b162c2c189b386e20db47f649719fce06723a2cb3f150216545a046f58e8a1bd461b8d531a9e25c42c3858d1a923544352802b0c0635324b8c7451a9e1b54369837106be089466c8215136616146a48983107a25c45388a770b2629e24d9c7451a9e336410a837106be08946a888558ac615541b6835f0016125415386328deb1d142b3855506e20d7c02286f50b0a1634112840d186626cc4c1883d1a8626ec6998d3b19aa215416681ef0ed621243ac819b036e3eba42ac6d50da221542e98aef0cde2c5a4ddc04506f21b443678b0b161219bc3368fb89367163451b49ad953e2a842c98a92932b)) (q (ReplayFast.packedGroup 6 0x1102222c37b088905460b48150814705bc051415382d2054a37bc6cf0ded1a76368869c8deb05dc38946e7861e412a050c16f01410536012814c8d8712d482446c18ec62ada058c177016102ae0bb80aa815305dc05440af82ee02ba056c177015904de0b98136827705cc09d416582e205920b0c17102c1183e36a860e8c1b1b54306460b8daa182a077c17501dd03a60ba80e881d705d407546bf8d9e1b0a334c6d30cd1057e0b8815e82c705c40b146bd8d9e1b02350c6cf0d7d18ce36786bc8c631b4435043b182ee0ec22dac31b206106ee0dd83550f3220fc3b2454384be0a440f6441186aa153481c879e87fb1e541aa43d986aa1e843cf437384be07bc148d0230f0d08b62b688090fe21b9c02283790005089e0228fa68393089c1ad822c830b2cd401286d50da616bc0e48184834b06943b186328353217c3be41a5834a1b4c3678854827b1a9442540998d4a00aa03ac6d10d9e2092017c7f10e2100a601286d50da6159c2b1837106da07541d685b4804b02640d48029013206bc017802500d615cc2b3855506e20d9c1af822308220bbc1fe8591052204f41ec84130f2e0dcc4158cd514ca01d40cd43738da21b3c5758b0b16122b84337883d19e104f6014841107fa1644148836706be0bbc017802500d6158c2aa8589027a1cd424a82111002042a148c9b3013108461af836d05421b4c2b185550bfa12541a88b270c5e2cb2014c09903520844017802500d615cc2b38555082600a44158cd514322994428826704fe1bd2014c02504221e5c2aa856700d6104c1af8371045600bc04c857306da0a4453283730e361644014898a86e715cc36886cf05d61a2a148c02504221e5c2aa856700d6104c368835f06e208ac58486cf16160d9c14882f315d60dcc3378ab1100a35ba1b9c36706be0094108879705220bcc132882701310a4601780250ae61b44367868b0d12415c50c8542842302642b7837106da160c2c58fbb03ad069636986cf034a3ef41a841a58c5e18d459d4099804a01ac1b8835f0132161c2c58229034a260c50341a58132162c2c38025042202642aa8567004a01ac2c58413005e15cc0d28a65130620ac4d641a586ce0d7c0d2841105de02642aa8567004a01ac2c5841302161dcc69d41a5813215542b3802500d6162c20985871306069450c882b135a34ca0d2c09913060dc41af802500d6162c1148587140e02642c58587004a0694108c2171ac1069604c802f130615542b3802500d6162c209858d0ae60dcc1b3835f042226b441580770ec629943a58d7120a20bcc1488a890b2e28e204cc099034a0ff4208c02f0ae61b44367836706be1a2c34484e905d90ff601283fd0f2e15542b3806b08260dc41af8223005e15cc36886cf06da0d9c177841114ca20ac5858b0915d634cc33785851af20a84526441186ce0d7c177802507fa1e5c2aa856700d6104c1b882230daa1b4c367810b15d62bbc5788af51a661bd42e9863114d5069604c802f004a01ac2b986d10d9e159c2aa841108260694532871b09d21a2238dc5550ace0094035841306e20d7c1118797105634cc2c2871b1aa226ec6bc471b8aaa159c012806b08261b4c2b786d1149a27b438cc2610c45069601284110f2e15542b3806b08260dc41af822306ce069450c82f304ce09fc4f686f5804a1e5c66a819f00eb1d64424876b1a860d9c1af82f306e601ac828883b0f2e0dc41af806b0446289c03a81ee834b00942088797005e15cc36886cf10560694345868920ae150e16684c1190a336401e871a834b009420887970349104604c83fd8b0634ca06bc27f059a099a04cc37106be009403582230132035c09e87970ec21644537413d86e20d7c012806b04461b5436785890bf61cd46768d01132628641098d7905be0ff206bc02f06e20d7c012806b044615cc2b3855501ae04f4209879714d21bd209ec0990b220dc41af802500d6088c01785630aaa162439a8ced1002084c24a89cd0ec1035e2c8837106be0094035822301ae1e5c53840d7804a01ac2c487351432150a04cc62d027a1644012806b005e158c2aa858f0e6a264c50c809902162004273849501ae046a04cc02500d61644316858f0e6a286409e899306be0db4150837104461b4c04c8411139a1d845008a890eda18c43bc859716a5104604c862d06be0db415086d30ac615542fe8495165a18bc3a2413d8c5a1644012806b0ae604f438c858e827b00940358411143200bc316859106e20d7c012806b0446158c2aa8543100212544e687610eda036c01785910aaa18b42b18801092a273410884e7140218c44c48573005e139c1e6880106e615741b380070eee035c1f3813d0229262636986d1171a19b45c145438b220dc41af802500d6088c1b9856706da0d9c82882f304ce0a9c4e687610eda150c00380ae8edb084c67845438ec21b4c3bc85430b26165c3b645438ef2084436986d10a8626224c1c5870ace158c4c145438a8616543378a98935b1b544d68a730b3216545bc4a738daa1b4c5d4859716f529c65038a6f8ace158c1d584a3005d29ae2c18fc294d320ac532c4e7079d293657086d30d9e2c2c3188b06943300bc2b9896d8da21b3c2728688906f208441b484d904221323b6ca1900de25b237ac6d50da629cc583859516091ba627586e8805f00bc2c6876d001e) (ReplayFast.packedGroup 6 0x29944b6810b04ca099c2b8896d14ca1c443a5837106be2b740c380290eee28dc0d5822480531b54369857b0052069c2db418795ba15c4388874b06e20d9c1af8005001208a45678187040a1efa0c3c57b030e350c3b082e319352b762b887110e96159c2b1837106ce0d7c1d583ad0af6001410282290f7f1e345b282e3193a07dc640423b86be15c438883710f7e08ec40147bf8ae21c4469d43518afe35a466081f70f7d08462b8896d06e20d9c1af82110e22299417983510216002c1148d3b10071dcc575435184220d422fec3e7079508462fe848b042117f601286d30d9e192c108c5710daa159c108800f16861e621a8c57112da0d7c1b38a6505e6099c13280db0c3e1132108c57112da009436a86cf0ac615541b6836706be00340058b43054e12542fb845109ce0bcc13385fd021608441a88b2b10062b725bbc21707712dd616f8fc896e702342074b6f844e353a5b2c37106da0d9c1af8d6f03ee33125afc0090eed2d761138d26951b05ac1838051151929ee53d85ce96b306d40cd4b539ff22c523d0c0450f410ee602283b896a306d40be8ffd03352d360cd88119fb62042555c27f04d2098a513c1af15550ee651383b8969700341124b4986f63e1a5a3c6d10d9e2d3c5c3866f17092d0e01286d50d9e0dc41af82250446102c2fa4b4183e207a259ec14100f91a9e35381ee967708640cd47a38f460e0a59cc21503352cce7b381ec8f431e840f74b31a0ee1c6a3d0c7a10ee12cbe10a9058965b08540cf4b2789961112577c5d3162d2ba61bd8ae895d72bac36a86cf15de2bd2415c03310552c966ad86a51ab92bbe2e98aee9647359c3528d62963b05f458ccfd70e9d2bf67bc819c959f085c10a8c2c8f1b1b54367878c957308547be478d95961e3455c4acb8ec61b543678acb0baa2b3a51bc6d50d9e28dc3b18af90ba62bf258ac03703d52c4e7fa81ee961f32ac65e8cc1042a1d82586cb0d17da06d45ee4b0d836606e46704b0b8be61afa583c2bf0cd10d4e0b787450e6a1bcc18480a306a60392582c511062204ea581c2490c1d0d0e1a1816295ff180c53d85cc95f70fdc10b87b8951313a422747b9808a0de47c38f8f0f7220745444af7848e02c24ddc2dd13752bc66388c6f06e92ba623c8850953708548024a89953607aa1e9c3d315112b9e141819c95cb0a1c0ce4ae389d21142429c1f110a52b6e142825e95b30c5412183749593304c6088374958b325c64a8374957f13047df4abd8c3a1a3a548c1f11522063a55dc1eb03e2063c0d7819a956f10d48214ab5897203aa558c435155b093c3074aab84d2064253bc283033a06bc53b4aa9906e1d7253bca7703212a9e0ce8f04947311e451c4aa5998e1ac2551c2c103b92a8613b82628c2316043088253049e063a0e8c1d1153f09e40a746f5886e1bd254ec1f900a9289e51387bc95370ee42e285dc95333fd44114a9587523012154c38120de05f2148c29104b90a96154835905492a4e16e8fd2952306bc8024a8987762a16260844f08a60e12541c46907252a060db819c94fb15f4234839494f7204c3724a7988d2113236cc6d9070129de134825a94eb10d43074a73885e183a538c2a3035929be301859c94d704540b981350ad529a61218204949b15dc2ba402f805e1dc251cc28701a10dfe1cb837e944f3fd40f54a19836605f2503c21703d5280610b8f7c93db0ee42eb85cc939b0a1c0cf49bb85060dca3a4c74906a91e6e41b879a9367084c0cf43ff87fe26b63ca874493270f442298394931715e42ba4989836640124c1c21303d5217e0fb818090ab114c3f84853835e063a3f2c7e50ad9214606f80cf0e562ed2425cfa30f12096a424c2790382053a423c7450f620e8241fc581032520f621b80ae863f145c18f859e906b0b340f643ed87da0e52416c33f02c920ae04a8054904f07dc407482581be02e2410c4791d19205622c8384901f06e40be480d8dbe1b5c7c78fcf03da20260c087c9859a1f22402c7070ee11ffe13587fe8f9f11643e747ff84b61e063c081808ffb0b742a147f985ba1fde12e81ed0feb09a40f881928fe71f0c43247f18b020e523f6c37b00051fa617582648fcb1f5c22047cf88821f2e3e783848f9309a413247af899a11123d0cfb707791e7e022879d86f63e923cdc639088a1a8c26086908ddb0dec376412b883a04aa076c16d01d91e66012903a8e2b129438a438586ee0e1232dc6cb0cb519663658658825b05ac09646af8d8e1aba358c6c70d611ab636386ac813f05bc04f437f86ee0dfa1c1c37707050e061bb83808caf1b2c32b46998d921a62052c16f014903960b680e481c305b407040e382da038a34dc6c90d350ee61bc83b887770de41dd43bd86f20ef2302c6cd0c091e5e3fe87e88f271ff43e547498ffa1d22001c79300051e2e3c9878a8e4b1e4c39247098f261c22380c7930e011cf63f8873c8e5b1fc439647238fe21c8a383c7f10e0d1bfe3f886fe8f2b20b43e44787907e1f923bec83f0f5d1de642987ec8e77208439d472190421c823b6c83510291c1641a87048ecb212440746fd90921bf23acc847101915b6404856c8a9b1ffc2a647458ff2153239ac7f70a991c6e3fa854c8e271fcc2a643558f3a0d52375c79b06a9000e37580028e231b5401286cf0be9134e364851f0cda13e4269444186f6)))) (q (q (q (ReplayFast.packedGroup 6 0xf0c5b68ad505be081459a8cfa827b0d9c1af82ef00521b4c36881850c42188c22982691a860dfc25182df0ace04f2251c5630aaa33cc251848c86ff350c01480250daa1b4c1bb813d0ada0b7c3d48d0101321a9467d861f06fe16b22b3c6cf06f60ddc48786a50f7504f66a1813d130e34043c5825c830b1b4c01286cf0c9a0d7c1b6818501b60a7a0c2c6d300521b4431080250d9e19341b3835f05de350c14e80290ace158c2aa848f0946111c0c283ab16be2d1a38cc029004a15d41b38371040a1b4c368826d0fde201c38c8802900f2d742dd8f928fdf2d7401480250aea16ec36986d10f1a35643108623088e0984560426d96ba0f041e2826c8f7f0f9c22147b986ee3e923ccc3330d61032e39580ca8ef71a1c089477797561d945374775940a294407a8b548ec713a408a474b937e288407e8a1c877301c403783b880b3187c02c426d8daa1b441368ac715a61704568426d83e21b543688bbb04d9026630180988e8306dc0cd473f85c607ba39cc1f702f91c467fa81ec8dd33e7c50c468b86ee261a2e4c6d50da200ac58b866d162115765b580f514210e8601d8b3c80f700f47c840758e1a01ea014c5710daa1b3c01280750bee17d401485670aaa2dca136c6d50da21d02013c027074108ee81b873480eb15fc1b38371040a00a42b38555081a34dc03a823b196e07dc136878c89a31b54368855c847715fc69b807504761d8c659804503ee07ac7c784d08abb008c2e98ad689a300a47b58f86847715fc1b38371040a00a42b38555081a34dc03a855d04762b2c36085c70e7e0fbc1c4838b084108ee69b87b900e908467e88fc504b501d65b78029805215c436a86cf004a01d469d85f70bea102c619803d041e34dc1bd8f871f1e07ac0fb857f196507f601e807a83c313446b54029805234ba03ac02900ea084469b857f03ee32e203ac21100ea34dc2b8837b0476180c0fe8f870eda207480585c907a20f341e583f5098217740f0867683fb01d469b823b0c0600ac352821103fa15fc268c1f7198507f6301802b0cda07f211dc57704750b5601186d50da22bbc584423b842234dc2bf84d0842334dc01482110c3e08ea108c029042215dc6aa857d0afe344c65c83770dca3f3c0be880f036a2fac0048cdc8423084403a8d3705aa07f433685cf0eda2d22312c76d0b9907f601286cf0da6192c23881fc85ab15c41e883cd09820dec01286cf0da6084432584711429084603a8d37005219ac108861f164a0dec35286d30da2158c2ae857d0afe330c3a6826905a9187e01585c10045084610886a5047715dc01586030da61b446aa857d0afe0dec68a8cbd0dca3f3c7d68181070a09a422986248423356c1bd8aff0aee358a03ac6cf0da215c403a8689005234dc1e683d10afe2d946ae837b15fe15dc6b3407580ea34dc01485710daa1b44367855d0aaa0dc41b6836706be13c434586e904223374562823b1f1e3e1c1bb8d130b0215e41028cb91aaa07dc1a8c60311c108ee16680291f32085c0068c3a84230b342bb857f06f61b947c38fcf1f1e084402087ef03d9084664d8c851902209c0048bd880eb01d46a141fd86f6285203ac57100e9053623c8a14805334dc0a680290c0615dc699410b9f9e0602014c1fd027e00a42b8896d06ce0d7c11d82f302160efc108883b0ae225b46a142118daa1b441b8836716e22d5c2e38ac30afe0812085c13f047600ac199844f08a215c44b6835f06ce0bcc108843f076e158c2aa84950c5a0d44085861f04c90d4601586d50da22dc42698b66847705342e882110ae225b436a85670ac615541b8836d06ce0d7c2738761023608ec228844f05de12541c58731168600142bb857f075a07543bb8b0f161a2a5a0fec029042215541af83510e2207f439c857112da1b543688a670e96139c52f866d1a851d2e36a86d114ce0d9c1af82f3194e19bc52041fd86a205342e8874b0aee07f23a5c711029a17543a582110ae225b436885670ac615742aa836706be139c3b081150236114422782ef092a0e2c39883f31686017c51685c314351d2e01482110aaa0d7c39c471186a205342e88029042215541af802b0046170402c83bf0e221ce604581648e2300ac01185c100b2170c367837106ce288c102820900be15ec08a81fc86a308442b8896d0d9e15541b8836706be03c40b082f306a200ac0118a470b86042c511871104c90d462b8896d06be0d9c07882f3042215540b0814d0daa1b441a88a6713aa2902388c18904090d461af836701e20bcc2aa81610baa350c17188bb100d08ee2b8823b0ec105360a685710e221d841b883670afe08142ae8367209e019a0a6c0290f3213042b887110ec20fd4108896d06ce0d7c1a8806b05e61d2c0a6820f16861ce408581ab04cd1ce61b883670412159c03580ad0aba04ec3bd8739193a1dd4600477b86e20d9c1048c7517fa1dd60fc877a8e7300ec39c474b86e20d9c104835f05e615540b08c7919421dd40a0874b14390d462b887110ec200a44b68351081630ca1a8c37106ce08241af82f319421dd43a588d506a11e662b8871107991d8627383cc8e2300a411d840b1a7508ee2b38029077e11441088571004a1b5436986cf0ac6155424a87990c9a06ac5a1402f805e01f20c3ca3d1462031c4cf40298ae225b41b3835f14ca0bcc2be823b0ae2) (ReplayFast.packedGroup 6 0xd46124049809205dc0b98237013a04ac13044918d6a4172130c041191908de01b8c0c8257342411b800502560f2c1e885690abe2a3c1c087a71f1e0fcc0bb817102e6044c1668091041e2d04591418584ee053a024c17702e208dc048820f025601240b98001008200dc64c8c1502262c8c1668184846f00f4618412b82ee05cc1e185bb01e6018c59a40f382ee05c41b7835d16960242024c3cb07a22bd421f85650aae05dc0b9835d09822cf40248047013a34f41308491163629342c385830d7e31ac23c84450fa21ca47b889b901e62cdc1438cd081e715a41b7860f08f226dc0bb81730ba6346467389cd050e28e43e78237130227a4079812a936f05c40ba8b3f14b6030c4db49b982e205d45a28a5d018626e25a3c2cd02252c6e2bb836b06ba40a41534261967a2bd421f85650aae05c40ba8b4315ea2cf40248577007a09840058b1a84c305dc0b9809d087e15940b883650abe13ac0898631168e09842378628968f0d941ae82ee9687123406e404995ea2cd4006800b06ba0dac153843f0aca155c246817702e6303469e8c6b19a211e41438048967b0f2c2c28575166215ec5924b35981a00cc6184b318ad2157c4c583f296572cc46954049930201244f44b099872139c6124af5961205c40b98041006e2cac59181f1166a325408982cd15e92cd60208b3189ce3232595c36b06ca0dbc1ae8ac909ce2ffa592c36506de0814591c17702e6018258dc04118492c5e022803d18691e063c0825c96132c240bb817300c62c32584cb09162301140208c90961f19743114b0996122c360228037181d2c26584817302e2044c0bb806102e205cc1b285690abe0dbc1ae80451a8a343c3b182ef094608148138469161709dc3144b098ad2157c1be83ee95eb0dac1b2836f06ba00dc01e84e7159230e4579820f03d23fd4000898695e705dc0b8817301220efc0314aef861204e20a8c52d06660542575c30b0d3529fe2bb865d0b6526ae0bb817514fe26ac00a897e951f0e645f0420b88622a3a103c20706c6082a56ec2410852168a24bc2b70956038c58d80a28927125c2a8849295b301bc1978152848b0aec12281a103b92b5e15b865695ab15040b24ad186ee0de4795416395aa099c80e833902c612245684ad5867e0364569c16315a314d42284acf899e3fda3eec3e70fb908060ff820103c12b361a085390c8e1afa565c5bb08160f2a563c42f0c152b0e2c08190952f0d1c2a081628a1314243184a8f848e021c0564a6b8a661a143504a67897612dc0e14a518bea29262ff8a478492410a51bc52f043612bc25681c294630ad429b81c3095a086a516c5810fe20f341c884b50a621414216821a85ab14bc16a4a238c06173250ecb310d35285628a859e940b14442cf49d583260b040c749b5839e06424d0c399070125b6286821a929b063c18a8190907707140c74837862e064a40fc53d0d791c0638087aa900f14f4585480581be00820efc5ab03bd200e298853708a11fbe272845085ab12bc16a47bb87ee0ef23d9c837103d1e36188810f209d1dce15d873081b30cfc06c853b02c91cc6125830f03c11c960e285870b651c6639287d88ddb320c08f8c508dab00f400146d385de044a368c17702e205d44da894d00e22682367c53b02bd1b06256862b8a6e086a30fc3791ee9178e1408afc8b930c6c827456b896219a22b3c5b90ac7160c526455589161132268c5390682191c35044a3863a18c21bfc25501610dd62f1860e86e307e454e880516290db627283cc86cf156c2ac854f001a123c1af82f70a161444227435f8a0e143422742f780ce018c12680ae8047008c56c42f5804629aa16ac0230c550ad601182b484db008c524421b804615aa0f0c02306e900a617a835705ed009600782a280472d7401185bd005200942ba41a58aba298a09ec0f713fd042e0198fa2813316ec2ba405990a607a2015caf315ea19b457640239a6e008c5ae8029004a15d42dd8d3a804700a401285751a8602643d98b5d0d9e0d9c1af80230cda00ac02c85c30782042c1778773121e3e32085cd4301321ecc011866d0056170c5ae805907821b3c1b8836720be08144738acb1f19008e6a180990f6617445ae86d106e20d7c0858023044a04f447d83c1151e06160f88f8c8047042c6a180990f6613042e8837106be008c6a180990f6600a401286d50da61b44367836706be1934398827f05de2bcc5b8890d0342180c2d78fc919f5008e011821b0b91008e6a180230d4a1b441b883670c062c8c59a820503c207a44728f7e8217350c01186a501321ecc36a86d106ce0d7c10a85d5042e2dc41778cd50e62003462240998132417c085413d8d820b52085c5d106e20d7c04c810b0e62089436980250d9e193413f864b08e2350c0148575027a0d9c102826d0f1a07dc6558215033e0b5433786ed0e31042e6a18099005200942ba813d0d4a1b4c368837106ce417c661820503c209b456581850cde07a4311876904d2042a0c2c6d109a22b3209ecb5d0d9e0dc41b3802b004601642e183c315aa417c102409986ce0d7c1778d430052009436986d10d9e04f4325862304d2026468082df0ace3f2a04cc0250d9e1b4c32585d116ba00a41b8836d06be0264352802b004601642e18185054208940d283c10ae906165ae8029004a1b3c1b883670aea)) (q (ReplayFast.packedGroup 6 0x8e60b98a0f0d96157c1b2863102e22724193817712b2059c2b4836f0b22159c2bb865b0c1e2114506824107b20bf417d89d713ca027c34885730f8216ba04fc55706ba19ec28e8b44813705c40b989c9064e05dc4ac81a50ad21a4c180809b141e0adc25584c90d1a13ec2c8809f047208d412089d713c228342f48aac813f1a4c34684ab056e1b242ab816706ba0f6442286590c5a027c35f44fb8d260adc25584c90d1a1b240b9817712b2155c0b3856906de0d748218a0d048210a41ec884509f61964808862d0ba21afa27dc85b00561a640b9836f0ad2410c50685931406216c0b8802b0b821dd434d856502e615a427d8a0b070e0eaa264c6c902e605dc4ac8171139200ac2ab81670ad20dbc1ae8d6d09921a84044852d0c8e16448218a0d0482180c552464782e61b240bb895902ce191c506824107b2211432d464782e205cc4e4852d0ad20dbc30785d10d62218c2d3d0370cb51326364817302ee2564015817102ce15a431684c90b22196441c884510ba0f6411c82350482275c4f08a0d155a17a42e886ad0111132631686c902e605dc4ac81670ad20dbc82185a7141911fe133864708a1026e18086c90d2605c40b989c9064e05dc4ac81a5005615941b581670ad20dbc04d868d011235b423f90430cd23594506862d0c060904356886110ce41dc1ec869b055e13ec4f28619141511fe015817302ee25640b889c905122fd400b8015140616ac4e84289800a001c623814118f9061e018801517e9026e349855706ba026c35f86a1013f16e4347409b86021b240b8817313920c9c0bb8959034a00ac0b3856906de05d4316863d0c7627ac06e80c3055631f435a860f141a090416e83fd0f220a22015c55706ba19ac01586a1013e18f431d809b05c605c40ba855f06ca19ac318817702ce05cc2b4836f147e26145b589f913622d8c59486c90a060c2c24f852705560cac32e904316ce09042148410813719ac2ab835d0d4218b435e855f06ca18c40b8816702ea131c26784c90e92126c09e86c9013603dc32b8187147a127c39a878708fd026e364817102ea03740bb816702e6270c4a989e713ee030c155832b093e11fc63987eb0fc61a5c39b83fd0e26026c071474982e205cc3b3409f8056157c1b2866b0c6205c40b9809f0e921d9e08180fd0ce2272a3a4c66b0aae0d74350862d0d7a05dc0b987450e92195c07b8953085210744fd85e713e51d2624d84ab056e157c1b2866b0c6204f436484c9098e0b4e0b382d28e8b05c40b98a4301ee27f209ec17102e604f232bc17702e2257c214841d1482179c51d449b82e205cc0ba899901ee267a169c7c31086195a04fc66b0aae0d7401586a10c5a157c1b2863102ee05c40b3856906de05d404f90430e920b4c51f898516d626c45b48b670d920c2c15b84ab0482126c16b873707b2051c0a182db8142047c07042d382ee05c40b382d305b6069407a8a6114c6259c3a28a5e8e9305dc0b3817302ea27e45088a0f12b2267450682d305b61d1636482b70956169e12083d90937211432b409f8cd6155c1ae802b0d4218b435e855f06ca18c42c882e3013d0d4e07a850314c506960b8817302ea268c07a899c813f17440bb817102ce05cc0ba8a3f130a2dac4fc89b116d21b2428182b7095619644208843150e2b745b385e716b614ac20e87c28057157c1b2866b0c6205dc0b8816702e615a41b7817501121b1c0d28a45147e26145b589f9136214b42818749093608e4120823d046a1d9c5b38a8b00562ab482185a70b5217ac5b48b4f16b612ac00b842700e21d141a986f3023e027a24dc17313f2157c1b2866b0c622dac281830b02e228fc296833302ea26c40bb89850d8e059c2b4836f09360f644338845202618b45bc8b67208616445be8b690b4a2d3c21384a908212df60ba89b116f712ac32d4b7982ce0f644188175136205dc4c2856506d610a456e84110b2212ac3348b68893705c451f852d066605d44d88177130a1b1c2b2836b02ce0acc15582b7055e2a2c5948b69163e2dcc5b3842916f219a430c862d0c822d848098b6309361fca5bcc5910b56168c5a7882f09521f0a5b9c56906de169c82147498abe0d94335863102e205cc04481a5148a27e45b5830b147e14b41998177130a1b1c2b4836f0ba2183c5b385d5048210a40158175136205dc4c28171147e059c1b7835d044a08a4035874916520684545801505661bae05186f30dd51d2606182ab0e92054a0d2c17102e619cc33781a4948b05c40b9866d027b04f45224b7186ca0dbc10249bb842a26ea5b7c2b9054d2db61a285f10456163435f4b658a1617225afc2e504c92d760fa817c96af00f44c14b55858612e40774b4b842e17725a4c50b02752d1635085670d7d093602f8a14816309340584b418076000a59fc46b08da086a3c0c1f70f012cf60208002963700fc58d4b379fe207b2017c02f03dd2cd61e6842b079d0fc628383f096370de41fb8f7495eb141c0e18433146d297613282b904cd296e1f383c88ee70cd40c98773029d1b06215835f08a21b042274a3988b23fda4f4c5bb079d1f561bb87d4937316144c549b79f0e207481e498186f63f92024c049008a348a3e8c1c50b610fbe2b4855f07de1ca23e7c1811ffa067a024c23700920efc394c17702e6018a095c12b006600ec5ff412b97ee) (ReplayFast.packedGroup 6 0x191441c89f700d6279c49180c902a503b604d849b09560adc0bb817301ee254c21486cd0a420b4a070c55706ba1afc0b980f709360dac0b8836506de05d416880e513ce03740618c7318ee180c32e8af0814b05dc0b980f712a610a436685210936059c2e885ed0be217cc4f98071016602943a282d101ca279c4fb80c3093e0ac2052c4ab014902ce0b984f909ea27fc30d89f4814b05dc0b9895308521b340b383fe813f05dc0b9809b01ee254c44f8101093600ac0b8834f0666051c0a1832f065602244ec89e701f20b444fd87450852125c00a8fa3139e1d7c09881a1033204e467785ed0d6a075a04dc17102e6026c51f809f16ce0294199832f011203e457640a582e6026c4fc8171147e15a41b7809f16ce183c82180a10aba0c2c28185d102ea26c40528b6909560adc0598177130a00ac0b380e1011214b4358886510ce1f0c1ec841d046a2d6c2f58aec81c315a41b7860f02ee26140b88a3f02ce03e42f38aed16b608d4295841d082102d6296879881430d942af85670c61027e0ba809b136202945b484ab056e02cc0b989f902ee26140b88a3f02ce0d942af836f048210a405a855d0c62027c0508303060e04840928b1f15822c8400a87c11515027e0ba89b102ee26140b88a3f02e60ccc0a38143065e0cac044849715da2ca404f8013002a091454540a181da10a4120841106aa048c093860914a602840a080e081db090407640b5848212ac15b830b016a03b60a58149028a0d543048a5305b502d618585030852090425582b7082215340a3814305ae028408f80ec814b02cc04d8175136205cc0bb898502e228fc01580ff014a0acc15582af15162ca458f8b7305a22d9c04484290a5a05d44d8817313f205c451f81670c3218545b0855d09fa129450e40b3813605c451f802b02e615a41b786cd0d8e1b245e78b670112157433d860f2086179452640a58136069407f80a502ea26c40b989f902ee26140b88a3f0056059c1aa903f14a641dc05a8a8b002a1c540598b60816b026c0d280ff014a05dc4c2802b16e602d42148b66834b05c451f817306660cac04482d1165103fe0b9809b13f205c451f830306162c7c30a855c816b05d44d8817313f205c451f816706aa40fc529907701662d8427e84a5016a10440a280e08167184c2ae85030d3502960bb8985047a09045458b7316cd026e015817702e2059c0d2809b01ea0bfc4b380a50a96152425284a90956295c5258a61016603fc0d483d9047a090450b826f14bd06a60b882af0c3228ba07fc17110b6184c16740e58aca155c1b5835d0c7608e2059c17102e60c8c1948a3505a20222052c171013603d40bb896705fe0694015816702e602cc50b8015047a0acc07f808905b2297c366842903520c8c51a82d114c2165407280a50b4e1c5a072c2b3047a00540b8817306ca0dbc023804b023e1d2c072820d0e6605e437c81bc83530acc11e801506aa06a430481de85b305dc0b8896702ce15a41b7860f0bce03e452a8091145610743a18325178e1baa07fc1a5056605dc0b880f512ce08f400a82ff02ce15a41b786c7065206a41ec8355023e219c30480a50a8e10a43588a5f0ba2183a059c171013603d40bb8967034a00ac0b3817301fe02cc1a682ab056e0abc51a8a61145e2dcc52f842905a2022416c862d0c82296429286af10ca1f0c30a835285b305c40b980f505a202240bb896708520bfc2b2836b02ce1854334835314c61a342c88d770d36215c42c8a870f861aac56e42d18aca155c1b5835d0c7a08e65a2866881670b6405941d78aae0d7434786a082730dbc1ae8224826306842ab836b06ca157c1b7835d0c6219ec04f84c903ae1afc322900881f315a41b785e90c1d02ce04d80f501fe05dc0b889670056059c0b983650ad2157c1b780b3046a09045158a5f06ea183c13785d10bd617a45258a5501121a4421385290c621ac41a987f28167026c07a8171016628bc0d2817712ce059c07f82ff02720c241aa860904720f741ec87e110b6230c07c82d10c3a295c27e80b502621b6422f42d181360bfc07a802b02e20d4c167c69b14c509be2b4836f0b52410a11cc017084e03940efc11f014903fe0b886cd0d96297c5b98a608167026c0d280b318ad026e0d2836b02ee05c40b3817306de27244ac83270136284407f86150c26279450582fb055e02dc2528bc9035227445b98a0d048204e4184878f01ca09bc009801702f2077c50141a9802a08f457780e481ff0d940b9809b142205c44e480ff064e05dc4ac81a50ad20dbc50782b7095608e48218a0d048210a416881a905fa0bec16789d713ca0c044e880150b2a196c67c884104ee1bcc106804701490c061b2836f0f8106a60b9817712b210a412084ab056e1b2c2ab816706ba0f641fe8355108a20c449181a90c12196c56b85930b2a18b450186bf0ba21814180817302ee25640b889c90aca15a40a480a300260eca180c17311560c044c344c986d60dbc2f881a12012075a180c55706ba18b435f85d102e605dc4ac824102e227247ed8ff5060227840f5880703f2282403880a086032b640378ae504390b460b9817712b20dbc2b4809b1422069450782b7095608e48218a0d04821b2c2af83650c6205c44e480ff064e00ac0b38691011216f429682d107b2219c42286b10cb6180c2e9861f1a95))) (q (q (ReplayFast.packedGroup 6 0x1cca39ac5bd0ae91cce13486288e4b0b741408f768e330a047cb465b8afe196a38bc45902461fb43d546c9836a1b222f9c3450be6207a38ac28110951c3e1cc816e8df3401c2e646f383ee07aa375c0df01791b661cc88048d3f1a7c34444c587321312364cf7916751826304825e8d633f9c4d943ff882e0ffa356c4eb079913f627e83848d570ddc536469d85be097a34dc73b02111a6616e8f6c8d2f11e411e468f935a0fe2342c2151f35196e2bb8eee8cb307dc2a3465786ee152a07ec60301f9176e2ed89868c8f1ec43ef464585be07ba2a3c0410a8d08ce6ec85811bb506ee11981ba8c7b00dc7d2462b849e410a312ce130816373230dc0351f451826084873d0f1118163c4825c83cb079400145f1963216aa0c5c1dd0315179630181b7169a16722edc7550b55172627583ce8b5709ac0bf45a98502169e0d985a5963205fa2d1c03b1f4901f6387807c8abb07dc1ee454d9d9e0b7478b454b807a3e92159c26b05651526135885e8a8f0b740f64535835e2b9a296c2df03d90aa61cc81b90551104620885cc8a570a1441945298e3202fa280c78b109d12ae40784ab070113f631287a681fb177407e8b5889f73e7c41344f988b206e427ac0df0732048c3808020899315dc2b8856f034b1ad452481a4898b06e440244c3a08617e2255c5c50b3912a62a78559091d018603080650a2a413a252c1e1208a159424744a385e6099a24fc061107a019a24dc3150409125e08e810689230c34133445f8dfe1d4a22ec293035910760c085cf08231db43a843fd86ee1e8a1f4d07107090f7602082dd1f8d0dfe2b0849486eb0d143264371866a0782158c3e305610db62e4806486cf0f3c59a862a86ab14d40af4353857a03aa0ecc00903b10d3e12380ae869b120c10d4329868a1af2193c11309e50c8e401840e861314dc20943059f5a048a181c29304c50c061718f6c85ff141428683cc8087010c3ec87ae8087010c00142fd88060f8c1e542db89ca054c16cc6c1079d0b4e474844085a31304228422d86ee08b2167c4cb13010ace16f878085630fa410d42af89e20052155c0410f710a264c0826f8faa13041e883cc849b01043fc423d86f61f920b7c3770db1034e0b780d2805f00f4017423b806e0dc211cc501151908d602089ba843b15fc3b9420d945a0f2a0efc03715390406215810081c3174407041db8b7240620ecc00f06cd027e2c2809e8137161404d41d78a062baa0dec57f161506a60ed836903b106962dc8490834315ec41d418783f22c520b3c57b0e49054e2de836c81db0cec076414b863609320a2c34715a9050e21e837e827b0cec53541398a26128a098c5810721049628b869c82470e641c14121863a04162878630820310b407fc57d072103f640e875a81f70a5413140f98ae615bc1f08391085a0f2a076c68501cb14cc35e40e1832a05c40b9836f06ba01ac10c822b1381034e120842901a5030e7c38f8f16ad02d62c1898a8167102c4f440a586de0d74111858b045102863528638802b00540b88173022e323204fc5770cba16b204dc5770cba16ba044c81b0bb500ae1fb8b76802b026c00a810301fa04140b9817111263e9200ac171002a026c0b989c301f622ec7d240158136126c0bb817102ce05cc1b2855f01ee14844a980a501121b1c05089fb0852005431886910b7a00ac3a286130c2a27d44f184f5094a02dc38d8c5b0ff6133422e402b8abe0d9400a8631014a1a442de85710ae605dc0b9809b01ee254c05089fb085205c404486c70a42126c2b482b7095602cc061859313de027c0b9809b01ee02844fd852102e2029404486c702ee254c214849b0956227c080802b02ce1f0c4328987016a3fd42ea81ee8187059c6a3865b098a08ea059c65502ee05cc4a989fb0852059c2b4855f0b2216b432d88430f86027e27b84f513e23ec44fa4015813e05dc0b9809b01ee254c05089fb085205c405280890d8e148424d802b02ce04f434684f91ada35cc3018d65002a1d1415b84ab0f86210c32d401582ee05cc4a9828917ea005c00a89ef0b56273a04fc17702e6026c07b8953014227ec2148171014a0224363809f0a42126c015816706ca157c2e886b110ca030c318813d09f21f0c25580b30e89030e2dc86908167218483b886502ce05cc27c869b0f860c1425289e30c3227d2050c17102e60294044809f02ee026c07b89530a42126c015856906de05d430790430ba2164405086b10d1a218c81b80b30e8a2dcc2d28187139d02ce15b8b7a814b05dc0b9809b01ee254c01581710ad20dbc05289fb0c1e410c07c85e713b202440378567188d029604f8173013603dc24d802b0aca155c1b5817106ba05d405280e101661d1416880e513ce03740618c7d0d6a08e2059c5d102ee05cc07b895313b201bc21482410d9a227c08085210936059c25580b30f861c4c3bf882f124608742d18ad90b2a030c57e40b382e615940bb817106ca15a42af84f909ea130c4ff89f50c62028433d80b30bde024461e8c390b2611a41d589ee81c3026c07b8173014a27640bb89530a42126c2ab835d0d7e1af4070862d0e8a12ac07684f913fe19ec0598ad70c86191441c89f713ce248c0648ad8814b027c04d852101ee126c2ab817306de0d7405286bf0d7a18b40708745095603b427c89ff0cf602cc56b864316da) (ReplayFast.packedGroup 6 0x8242c083ee8ef7155c0b8817306ca157c1b7820914221dec27743278aae05c40b983650abe0d741778327002920561fb8c30900f084c5a8472f82261c761668fc68cd30bb4403463f86f2348a296c1b9036e32a217ac5570ad2160c209426182ee05c438e41ab8aca155c310844d0c7e12520b7c37d03e20f445b883ef12c205bc0d582f504c20df41f784e709ca10fc002837700923e8c3b8852d190601fc677452d809214b44c18c468a5b01fc0618b0884c3001413042f586fa0fbc29680051422157c1be83cf05ea159423783cf0aae15a4209856506d615fc5028567203219a217ac01502e205cc1b2835d0ec60bb42288007201209dc1318649140506ae5b8816f06fa0fbc4b081f107a20dac0b8817306ca0dbc1ae81ab05ea0f3c00a852d0ec60bb4228857f030a09dc0ee82630696036c501452d802a15942ab817106ca15a41ae8a0c85eb0df41f781f106ca0d7427384e505e60bd413b826485eb0df41f784e509ce01241bb82f51ff2151c2968ca485eb321c6818ff900fd06ae0d5826186ee098466d80c3187109861bb82610092000c36f87ab1f1e20541b5836506de0d7460f8b5718a509861bb85650aae05c42b4801505ea0b3413080030dbe1eac7c78815141d0986020803d184906ae1be83ef06ee05dc0b881ab081602441e7820f00923df20d5c37d07de15942ab81710ad20dbc1ae822515e6005417a82cd1a7206ac10a8cd083570ddc0f4877104c23e8a0b7c00d0e5e02945b8837d07de25844d8872f16e20df41f780a5035600241e88a1d14520624131816f142128a64b085748e5f2dc41be83ef12c215fc397416f809205ba50eca8f1a61283e60f803d03d925862b2855702e20d942b4835d078616f4507472f8ad22dc40f8872f142e2ab2397c56900120f442ab835d142e104c69c89610b0e163435f8d351a6215a41be8565075a2a3c301872f15f217645c549618ad20df42b28009075a0ddc3e88d3515fe34c238eca290e3a25e403b89608e3b05dc0b8871c942f162c2ba4a118aca155c0b883650ad20d7400a82f505d9283e00a8a0d85ea0bca461c57b1185092e12581dc94170cec1794a098af216ca502c2770afe189a28bc3390a2d03ae25980ea89230a4c24883028a6714cc228445d8b1a1172501c451089e12b429b849493ff003c0d68293092927f62b58277060515ae334856b096e11324fdc50906e218c237bc6bf0dee14e422847798586098a259c4b30e3712e422644ff885a0ad41d5857d2081129e2bd84fe804f129c00c8599004e028a26ac71b0ef21352153c335054d27e62c0818e93af016c4eb48518ab6167a18bc31714090dc6233844e85730ae41b8429185ba0a442a346fb86f63e8a37cc6f903d51b6654081b70df61b6241cc3db107102f64288bb504fe1c8405e82628a0b1414299821a821300ec08449c985fe27222f5c42f0bd62c0a4fbc2710516098a4fac55509160a5407d89f3800e2d5406e49f18526163432949ef84ce2dbc13249eb8f6e279e40d898e93cb410427849e38226145e19f82668277145c09d49e18a22413a4ebc515027527461b1904e843b09dc131821d04c9273e226857d138117a632e858d001a06ac0d1864d013617a41a282490451272e0e2857b0321020e031843101060bda16cc57305b20f324e4c4ad06cd270e28284ad0a5e086a4e0c9c1072500e601c83d5077527061ca82d5089d25b61c98391095a25b24ddc3e7072126d60fb8b50936315ec2ba49ad8116046a3e1c37703cd1e8e2c287c28dc710b43d146cd86f61b8a069c6cd01a50b6e2de82da93472bd43f8499f8aee2c3a427c577109d0bf62dd82fc933b3dc44d94985859a04fc08d4967842600f438c483d832620f40c7431d84960c74104495f87e60f224acc1b51639254e21c8aac9247161c2de8a4c9187074c0c847f7850626ca3c2cfdb14ed1ab62de86ac8b9316f42e441e785022eac7d28fc91ee2079c0cf46ef9f1e3f143fb416d842a01620b5c16b02da02ea02cc6ef04d209743c187851ee23e3c02c819a8ddf06440c981af03e21bbc0cd4867895a1942430c19103260704100485f886a216242ec5390651216e2d9885984a6183a42bc5bb20311f2e20587ca909f197431047339f8a213412e87330ced01fe020807e908b16ec307484384a202ba420c5390c6519e635286a68a03140433c481f8c4626d440f483d84d206bc7ec483b868e1afa3e5c45907960f3c1e884c10f9520e601b8a6c90633de47ef482f8b7a402240fc4b70cd11f2e3e58a389017037c067480789de0052084c14102111fee10b81ee8d0b0a0416f868483cb1d543c5818103ca09723fcc2df10150bc6288846e855f0d742af836505e20aba3f9c78b05be0972208c41102f91f9622c86968e7f010439f47e18a721af23efc7550a911a6e01d81410d362ed23e1c65d013e16cc1298a7285a7273423c82d28f83143428882f68f5f16f41e747a38ab6154c21984f107910c161bb83050dc91e6632e8626817b037c13480bc8e030e640db81230e0220123c8c2151575192e32e864a8f1f19740c987818c4e0484311477f9aae2b6a3bacbab050e3dc459647499fce1d223b9c041042a2a4455c476786761afa3a5c27b03251d261408211144e06723a2c6290e871884162c2c50ad509367c389871f1e1e2c12647338d26)) (q (ReplayFast.packedGroup 6 0x2cc20c4c56502ee05cc2b4809d05ee2c8c0b783ad16e20efc1e18189185e09842ba85850e39036e1b7835d001e088c14f85650aae05dc0b881730ad205d45a18323013a018c003816f077e036c6668c2f17be0eb4368821304c2005c4be43238ec605d42b2855702e22d0c1b7835d001e088c14f817702e60c8c6158c0709da0efc00380db17b602544ab897500a22632276c00f02ee05c400380db17b613b404a896513210c8e0ba85650aae05c41918b4289df05dc0b88173034a1d1c2778aaf0096276a277c06f00e6293a191c36f06ba003c11180db064630c2276c17702e6277c4be804b15650c8e0bb81730426277c4be8ab30096303214fc0430aae05c40b9855f053e13bc82d84ec853f002c015865b0ad20c8c1b7835d001e088c61a8569000e2c8c5f28c0f07e20a7a32dc00b008600ac007856906de0d74191822318623344260817702e6196c7df83d1034a01a4606465b8f6e1ef4261cf711fea12964d980d720010a861e88f8484b7334425290008087010c67a416f964605bc394422b813a08660158b228087001c0078cd10e2e002c6188043133a1e0a021c04304ae0dac1ae8219054218b4668871702e205cc12f82cd0226323417084c2843308ac1cb8043001630c4668871717c205c40b9817501ba086440a87d90092111c62b865b1fa6096c166826b022632bc64681c305c21c742b38d408fb305c40b98175002a04541668c8d0076097c32dc7830f123dc40ce801b11163e8a115c00b19a21c5c5f0865b0fb208644aa856506d615a41b783b303ba26aa10ccc3119a2155c0bb81710ad20dbc1ae8d390456104c10c897692ab15941b5856906de16ec2c1898b0aea0eb42bd81d513551f66021800b1862334438b843f04ae0dac1ae80db05421fbc6a0845116560b8412f87831ee22a047ef8d311a7216ec28e465b8c7e348c66887170aca15a4618803f0cb60eb41d9857918ae212c134826b0056064c6574717808605c40ba827f0506205406e465b8aae15a42078c3106de0d7411182608bdb05c40b981148993161c4c542af83663e8214ec2af0e6a19a2070ccd11a72155c0bb81730ad20dbc1ae8c31082608ac10c80e112a201c44ee40439a5615942ab817102e605d462b8043053a03745a1800708e2002c61885ed099204522f6cbe106f6095c2b28569055e32342de8b41007614743ec83b31a62110438b84530842342214ec04318ae34ac1bd825704fe17b414e8cd102e205cc005800718622f8432d80490076283232dcbb51f463f143af825b1fbe2a041358d390cb6215a2f6c36b06ba2552021cd2b04ae0dac1ae8d23008617b44aac00f054117b66958d23008609fc14e85ed19a1010e1bd817102e605d406e8471001630c401f80430d9a323426081148bdb348c62b8d2b06f6002c0038c3117c200fc5da8fa31f8a1d7c12d8fdf150209ac69c8caf0cb617b2264c4c100921b32157c557055d130e2ab8569102a34f46a087ef08a2348c00584c1081e130c26481da902b122c69e477b86ee0de468745ed8ef600ac13b81928bc3162432685e10b590fbe1099004864f0f5c7e6429f82ee05c40d280950e8d06960bb8171034a0a7c193805112b601dc4b7432782ee05c40b9895100ee253a14fc17102e6013c038804d137d0696052804d138d02960bb817312e601444aa402b853e0034015829f014a16345b885650aae0dac2b4840f13060fbc0d28327102a0a4c4fe85750606194432681830bda27fa1f7c29f014a16342b883ee834b15a42c685b90349260e58b8983041e18fc82a498396e20a7c0e2857b0056029422e877b83b60c9a015c29f014a16345b8800902ee05cc1b2856906de0d744c18229005615ec0e287fd08ba0c9c3bd82090c1e018c2d787d10c821b0e361844c80570dbc1ae85570ad210344c1822916e20a7c00481f10aca0ecc4f782610e3a16041c883d11a4600ac69c49ef9862260e006829e814b0a7c00680a4902b155c0b881730abe25842768114834f0fdc10b898e814b029414f8b71030a09dc0d382628e3b287468440a5853e003c05244c398622c6c69c40a586ba0c9c1b784c3045202942dc83ee8987155c2b4840f06ba0dac151832716e20a7c1b787fd0e3a162c2dc84c28ffb07142c381ac8e3b155c2b4840f06ba0dac1518cf5186234f46358d390e3a0a1410b8ae08e5f084c10b8ce68e3b348c40a8d388da72d5c252cf7313650a7e508800b1a4601144c181f10ffa319438e8cc9064e16e414f8c8305ba151c3b783ef1f8a162456d8cea853f3194664836b06ba0a7c0b8817306ca0dbc36984a5202e33ac1428b470a851c7669180450c7e07c40b881730e3a1cbc4b0471d9a4601144c1863f03e216e41f785890e3a0d744f747fd9a4601144c181f106ba31ac51289610b721ff4507877103da0b344f7858907dd1ff664681f119ea0a043fe4a259a46011431f81f102e205cc3974a118c7e2c5c7d24a0f8c7e3e8a506c1151919271e0b8817313ba01bc4e3498386ca0dbc104817702e6018c1e885570ad2103407981f11a72260c0158c30930718fc66b80c3186925862ab83650abe0d744b0497795c225dc0388a248cd3155c1b2855f06ba19a23b1c36506de0822369c17102e60d941ae87630da5258617984f300290fbe5b8836506de0fba3bdcb7106ca0dbc3bd83ef8aea) (ReplayFast.packedGroup 6 0x5cc0ba80fb1106224c06288a8806b3234095817302ee027460680351f4900560708d3d01c2159400d8557092a03cc3f7812b02e605dc04e81a5014a34ac23c8d2b025605cc0bb809d181a062c3668771098200540d5c2cd064503ce10c80f282df09a441f40f381e604ac234816e834b010427640f381c2159400d8557092a03cc224816f9a5632346918c0d1a6a0104266832681e703842b2801b0aae12542af904c81c303cc07081a5025606ac2b88a7908d2113c343867f02de099a0d5c1a5025606ac112c469089d06ae09581a514f203cc07081a5088e04ac00d857d047e06ac324868104cd06966468d2b00821e720c5c6fb1a5503861b2835d031603cc1b2835d01c20a4c25140e181c20d742ab812b034a157c279885702e605dc04e836f044a098407d835d06ca0bcc0d285570abe13cc42b8049098202940b9817504b60dac4418be101be315a1b5c0f306ba0d94179826504d206942ab855f09e6215c0248bb50e420dac5eb83c518990dae5da872106d60f141718c60878b2094052436b887e2fc212dc173113e27645da825b0e76041a130c35d06ca0bcc052836b02e60dbc0ba8c0718a62f6c376826101be2662070c12b034a155c2af84f310ae05cc0bb809d000a0382176c4cb077503ce07981a58afa04aa079c1a510ae03cc0528cf51a7233443928c8c834b19a409581a5072a0f441b2835d05da00542608b110c7e000c3de829d9f7e348a0d2c469025503ce095858d0aea05dc0b9836506de0d741768015053a02741e185bb078a082407981a4853b00ac591812b0b1a0a741b2835d05da00542b483f114f905be3208620825705bc0958d088173037c5da8721017113b601b8bfe85eb084c7d98b5682df05bc68442ab809a01444a3429f82ee05cc0ba829f132e013c4a2416f82de0bd435682ab191910fe7c082150db60b3430342f586ee05dc0b9802b00d22c347d2420384060bd214fc17302ea266c0bb8175134e012c4a5420382ee05c40b98203138a012c4b1420382ee05c40b98051009e253a0b7c16f053e080a207c17702e2000c7c887bd041e0ef41fa8090853f0a7c3bd840e85eb05dc0b88173143e26fc026895a853f05bc14f80a502e20d941ae82f5185e103c1bd8d11030a0bcc64581411175103e0b7829f006e1b7c7c781ed03f2345a17ac03702ee05c417a800d199a3e4410782150122102c68c43b99a560614646416f853e0ddc0b780371f461dc4191c1ed03f234d20b7c16f18190bd61bb8d08853f0b340b8817302260a7c64582e31a390a7e166801500921ee2130cc8305c633ba12dc215193d088e00a855702e205cc2af811309e1080e3948c0a834b08a460684ef1861062e1798014831305c40b98112830b139c2f640f5872e070a052c01b18d5011e3ab819c808706cc0bf401b8036010c0158b231819006e0058043008e2c340c2801b002a0b340c48379014a30a40fa8fc6814b0dbc0c28007001e0d7411181890086011c586802b003600541668caf02ee05c40b981f503da1dc438380a517b6084c4b78a1b13a601341dc40a583ea155c0bb81710ad2025407a882b12b601dc20780a483130614021802b02ee0dbc1ae8c35196a003c1118cd7042603d40038be4830b003c003801b02e205cc08a804300560dac1b781850316010c015857b032506161b2801b002a0d7413b82ec81c3038407dcc8d18ae047c60640db8b064052021c01b002a0dac0b8817306ca0dbc1ae800b0086003c003811505e616f41e683cf01f607740c280da825715a42af816f07e5036e0058c310086006c00a835d06ca05c40b9811505e616f42b4800b0aae0f3c20981890bde1a242af83cd16e22c8c1f98565000e03ec1d9856f07261874131827f0256003c16680da83130dbc2b4800b003600541ae836502e205cc08a82f30b7a0f341e78557082603ec821855f16e22c8c1f9812b0aca001c0078223059a05d42ba85f707161ad42278b4304fe036c0c440fb85ea03ec5928b30831330ac6148c3d17ee07d44ac40db86de0d94101836b03aa05dc06d8ce317b632a466f8c0703ee14b404a896881b72f8406d819d0eb63e3c7ff40fb85ea26c206dc1b3036e32ea00dc00b053e010c007836506ba006c21f84e709ca0bcc133827f165630c46a082e304b5006e0078cd102ea05c400d8471000e037413f800f053e036c618804902ea05c423880dd04fe26cc37d875e81b70dbc1ae8223009205dc0b98c3917d2084c4d9875b1f1e03ec0f780db013a05bc68840fb82e205cc4de811281eb02540fa896e81b70dac0bb817102e60d941b7835d18722b245628213012a254407a895c8037003c668800717c2010c007829f02ea15942ab817101b609fc5a1800701f60dbc1ae8223031230c40bb83650ad230341098095003625e41d683b30b0a0c8c4dc897b078a08240d2401b82ee0dbc1ae822302ea25240c4836b072e098400d865b03ba25aa06dc043001e0a7c06d829501f6001c618836f06ba088c0c4856506ca15a427683ad076616144dc83230b760f14104871709de085c60c44ed86de0d7411184ed04c215f41c886d1077e1624397871782ee05c44bb46d18aea0f0c1c8465b8b0a15e4191839084c30624130871d078a1472276c17702e225fc56f806f146509861b2836f04c21c7460685850646082427743238786))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ea18bc44f04ca0c5c08c47ab887e215a0f2c37703c91bd60fa86e887a71eac1e9405d80ba1bd22b2c523093a1592433c6030b220f441f08a230c16205c4708fa2891f12bc2474863801a393a3d0c3f7042e1e82430c2ff096a217e204806890b7118c241844890870b8c282483b8b7a08fa41cc1b71671209602080371bcd20561f38aca8ff7101c03447db8c063d123ecc3e70d591f46171802e8f830a0c2d346eb976a1c8437547bb8b66217c2d647a390b616b237dc7a30df638ca3d1c213042e3c023ccc4d700d1039632e852b0ca20d04072478d896a080a3c3c49d0739142e285878c819f033c580819e8ef719742bb8585013616cc21c83ac8ef306e40bf42b9806e0ae22f0c5710bc11d9e01e8a008d0300f434041078082041a150c3790fb500fe01f82a0853f010414f42d585aa367a013c427004d0c2e2bb87a2825b0c2c096460f8a46183a173c2e713c51d8e2c387d08a1f15dc2874757807a281a136c57904d91d1e02281ea8e7715dc3cc4171857605c221ec31308790dbe25a836e8e63150441d472f8cba15dc31083190f3117a62c285e903591ca632885390c9900b621d802d10851c761bb88388e2f1a1c1004713896201a202dc05b07e51bb637681f503ee373a381c2dd1f211bee10a8e468def12bc21d80688de7102c2e4450383ee37ba0ebc2271c9904b60eb850302591ad67498f0d08f23c12346c5390ecd008e19b80228c3b141c2978068829b0dec0a640ed852a122c1318451089a186407644e98d6a282a23fc4e915121fa417590630c3a2af434683410b7211fc37b45018a022b6a056c8f510f210dc05646ed9b8a07e471846d98cf6262a282c505042e279c3b54645807a085c322410780fe0b8c08342c380620b0c55a41df8e06077a368c2810db10b1e16380e68d8b0a8c024824f01351b062718a5a89b72ce47b984da8d6700f437944bb89760eb2340c217140e2a6481e432d8c6a0cb2307c41907f114261bb8ee8865b0cb4359443d8d02142212ac43d04aa410c2c1860e8d0f154c2b0848e8cff03841c845a587c201a21a9c5bd0bfa26ec7f0842d06a507560da85a481db099c328864f0b1203b204fc65d0ae215cc04f85b304a60752334c4df0aa6153c4af465b8ca2193419d87e08c971194034464980c62d9403246418ade189a31fc55b0f81188e2be8a828c3f3f841f386078ae20f2a2f6c1af1585021e21880868ad300fc3dd41e1861a07822b2c7130abf1f8c23e455786f61b6a287c65d0f32143c311452d896e219a295c5850c950d4e2de8189070e13841e640eb81d612e41a987788a0b00f43fd40f58b02064c0c78269035e1bac402845301e913fe227844d09ae120c03444f389ce0f9c1f083e508c201a4188853b10010c4608d811506222852043c087069d13be820806889db07d40f544db842a2c52266c2831501128e3c3886280430e5c010441d83f6107219cc1150672046221fc4e7087e114223bc0a700c511ce7a0848b1d4910fe2b884e70771108e272844e882f113426b80e0881f11441dcc22b089d00d62dd83cd06be00d2088c11102c627d21b1c347077105960038164856b16f415a422986ae0d8c11440ad848e02b21a2c3450d410cd6232844e82e30cd40b843f18d7a215c35043c590c61e1c23d43bd85be3cda1ddc5710c410b2e16584bf20410ce619c8164877315040b0436f8a1a10cc03440a38852028a1b5c36b1de207e46f5436b83ee07d47044367890e11421b2c4cb1f990d767f0820114b50d3605283cc864f16ec191c3e701e5086e234821a85b714ac56d42d99e3a0b561cc8f10857307d45a9412d884604b215ac4db0799041e3b8873d020d09060fa8df68147090405142b18586039a088c9f5091600ac0888450855707d40c042a187ee27ac1de40898c0602245d5429f8d4a0b8c10a86a6853b0a4c133426d885609861d1839084b7132c30f421d8ac2154c3624015802a087211cc015138108de00a896c845700544e44223802a0d9a10dc015139d086600a84fe841b005416c4203802a1412100c0151385078600a82b88357005443041a5802a0b6a0c5c0150561062600a8b3e830b00541004177802a0b520bac015134505ce00a86c082e30054398412b802a28da07dc015146103ce00a820c8047005401140e1802a0ad2052c01504d901a600a821a809300540f04035802a0f3c59a8451080e0d32015c29504cd006e02e80b0802b006c26080150092006a00ac0f3002a04ac0bb817102e61b7c7c7802b013a30340d58112805700d469180a501f611dc23980f300061ef40708bcb002a03c40bb817302ea0a7401583bd07a201a420b8c0d053e08e4026894681f700d40798bb50e42000c3de80e108e20054078817702e605d469583b91a46315c1dd83d1089a00ac229806901760aac60640f3802a03c41bd83b90c7d0386095817702e608ac01a80a5018a0054078836506de303407083b906f61b7c7c78209002a06140b88d3503f207b451082cd09d6088a070c0a5006a03140158d230c7e0a841014035802a03c401a83b9025605cc0bb809d046e1b3201ac17702e600d431f8d23186200fc00187bd07760f440158069181a0f5c69a4035802a062416685ed009218fc2078d22803717b400ac01512c204ac0b98177013a00d407085650036155c24a80a502e2) (ReplayFast.packedGroup 6 0x122407d86bf079616ec29784e7088e135c3cc81751fc20e34103836b026e1bdc254c43911b2236c44b886d11c201340df8e0a8913181c35f435d8b82238217ac2f51c2207d477c42f583f2140a0dfc13d0ba6175c473885d11a504ae1bd88e111ce237c46d866d0ba6173c7b240fb85ea034435f81af027a00041bd84a91e9a3d1c34384890b0203ec095835d1c0a07e41e489e91e92216426d8f05038a06fc7a288670c06082418e893f126e0c3c338890889130dec7a381af1dda166c24443bb8e0e0eea2cdc37b1dda0bd42498f47027a3d340d782cd06f607dc16f817d1e361d3c7b8826704fe0a4c55342f580160dec727859b05ea18ee0078f0485eb0dec7028f47035e07e417a45a19c0a3d1c0d78eed03f60bd20d4c00f000e06a22cdc0d10d7e0dec00780071e0a166c2bc85810351166e1f3837b1c9e06bc4dd802d00ca07c417a450993760f9c4f283cd079210b42dd841282e303844dd40d186ee034474e800f02e11226000894682e30ddc1bd8f2d01a23a742428489027a3cdc79886bf035e3bfc0b885bb0a12066c129875b1d9a3e3c3b08187031637fa284c3770426002c71f42538e86066a0b8c3771dfe0dec79680d11d3a122c79a813d1e6e210479986a5042a23f400581c881a31afc0d7813d06ee00041bd80d11e5a3cc479b84870906094c1fa81711dfe04247998b39042a1d6c7c7881d0602061c0f581ef0bba177c7668dff0b8a19cc273818b123904261bb83f506f63cb420587ab1c7e3b34109810882e30344129837706f63cb42418487027a1afc0b88f3308061e6401a425381a20ddc1bd8f2d027a3cdc06086bf04a63bfc2c685091e6616ec5328ecd001a38fc3678141093622ec0148491034613a42ff450986ee094c77f80d106f63cb424184870d7e04f40b8c5d106ee3cc40b881f103ee07e47748dff038a06fc0c58f2f0c1a019c3018125123e171c49f417186ee3cdc24d85d10b1a3cc40d7800103da2ccc3b58ee90eca07140df8f2f0c1a180c2cd890911c219540b8865a89370ddc16682df053a3c42129c0d106ee0dec7968483090e04f479b8f310d7e06bc1298dff093618ec799449b835e1afc1bb8f31027a3cdc068837b1e5a121c24182531bfe16ec5328ecd0b7616241bb800103f20b8c59990091dd1094e1bb837b1e5a062c1e483cb09ce16ec7668f33167208543a140d186ee3cd409e83771e6e030435f80d104a6126c24a854f0aa614bc42282228937034412986bf0ac2216442290430b0616842ba41c78bae23f2068c13d01a221040d7837708e23cc479986a50f4e250477f86031e5e07140e3850906ee3cc400081f71666239c16682df0936099478840d1827a0ddc23880d10d46134429c86a10676099c78882df05b503461bb86bf0182124c2dd81af08e220cc2058e3f01a23bfc2c581a30bed03462dd8ae5050e1d7c39680d102823b34451c4e7081d20ce2dd837714ca17d42fd8ecd0b16083c77f8ae50e871d6c7c7873e8d1f0de4347435382820d4a34fc6230d3d1afe1bc83770d1b3cac33ec21b0d3d19ee10989b48c7707e426d46398c7224f448b8597119d18e631c88cb0b26233231cc5990b2a2452246c141117e21ac03988b887773e74740439386f60ddc1c98f2c86a7047c449423f820603dc46a8b05112d086600081c383ee2cda09ec37906ee08640e183531e5611a409e867b0b720eec31d8638827b12340e1837906a60ddc795846915123b442be82190d4611c411f86431e8218e42c58f03027a1a3478c413d889e19f409e874304c91a361418833152518e60e18379091a3cec1a983771e5611a45448ed11e7a086429c8f3f159a1afc346860306b6099c3068f1905ba2422246c1c306f20d4c1bb8f2b08d22a24768857d0432036c79f8acd091a26e42648f410d1a3c0c13382351e31123634182248847085431c43538d3e070e0d281c30afa1f420e1c5bd043214e41bd85750c86108c3e883531c0a070c24647d186ee0dec79644238b7a13941158422843308640d28ad10436086234fc37906f63ce220ec57d06a508661bc837706f63cb479c857d06a60de41bd8f3906ee3cb441d8e05038610743e8837906f63ce41bb8f2d107638140e185bd12a2123428e83cb01c2086434f47d186f20dec79c83771e5a20ec70281c30afa0e4420ec37906f63ce42de83771e5a16941f2852f0445070e1bb837b1e5a15f47a384af096212b41c686210c82070c1e8869304d2107477645a587ca1692084c1410fa1013e171873f204a0422025c04f0096013446c404f9146013c44b49518a5e14dc1e3494f812a368a017c37707ea100c01782171e650f4e3de83d2841b139c10641e3a00a1b940f18a128383063c4a681c0861b099c18682628f33137c3cc494b929629422a6c54d05c60b7c764494b868a1a842fc835b156d25262dd83ca906b11643554639850e18e44e647a7850e2b9431ccaa90c711cee01e80411c4916760db859c8383412c104824f0bf106ae0df81c10afe06ac332c27b00910a9e13b8a051542099439d8665054d0fa61c283e90f4e09a47c7883504c9200e0c083e90ea6114c7db8abf089d105e1f58064881b15c4401840d05fe105c22742ff85fe12d4034494783ee2cca044c6a5011105fe555817e928b0ddc37289871f9e3f6c445c17f1556067209dc1250d5a)) (q (ReplayFast.packedGroup 6 0x141008ea6811f009c21583bf07ce169409e83a5011e2a5425b800506f6002478284131c9e160c50481d30b41023e013842b077e0f9c1f285a5027a0dec1d28e810b22011c7028f4709320fd41e88dad019204fc0a280791c9e02cc04781551e923a9c06f81df045612fc16385b68457223c44885d51111077e42c8ab114ea27e41b4836b01ce221a03cc001012a01e40ef870a828b0dec6d68e811c0a0ddc7698137023e22a445988a10a4a051423e87e70f6208ac1cd41458182037c0b0888306b2039a064c5a5004e0efc1f383e5027a08bc188837b1b5a3a0406f80c11c0a3b4c09b811f1152224c44180c901ce0af444e404787ce0dec01383bf07ca169409e8e05028a011c7538e8106223b4c09b811f1152224c06280c90282220c44e8e4f057a001407342019c9e3a041888ed3026e0d4a0d4c37b036a06e478280091b59011e1bd8e05085603041178f45040206a41bd8397074e12f46d680dd0016003c13f8e4f1e0a02540db804683530dec060822f1e8a381474083111da604dc08f88a1115a164c2cb88af112a299c0d4422f86f6381424c83770b220e9474083111da604dc08f88a91156228428d847d0fce1ec41cf839b002608ae2128427115a050c434414586f6009c21583bf0b4a04f404584130bce17bc0a28f450af20e942d684b70725051604581450856104c2f7837b004e0efc1f385a5027a393c7028f47078207e42ba837b0b023bb4403863a8403179c30541bf80d21434225417590f621c42c9887c827b11842254139915222cc31788ae82130ce40af402782121b1c351823f040205d409e837706f6341c79b8f2d004e3ccc35286a91e6a121c241818b1bfe08ac1178415085610cc0df813904761a54127844709ce213c76685b51e5e180c48a8931115a128408f902e837f23840df88da849f19b424489368477136c49f422f86ee0dec17a8f2c845710d4558861d00d2237c289866d11c9009e0ba837706f63cb409e8f37047e08041e880010b76009c1158601086a173430e881901663fd471f81ed00fe2d5c7668eff14ca003c24d8a02845716ec08486a30456160c2fa842b045d08ae013837702ea16ec09e8f3702121a8c10080d11e5e08ac31c822f080641742fa85fb1e6a2c1c162858b041e098c77f86f11e2108be0ba8377004e18742dd837b081e3cb2115c4330755009e0ba80d106ee12bc25880270c0205da013c0d102ea08041bb8561095e12c41bd8f2d090a3a742418f35004e16ec08486a3047e0f4400086f9041e17fc1df8a02804f0ddc2c1858b1e5e3bfc31c8287156e095431586d3045e231c47188d7004e21b20bbc6390b6e3cba084c17502ee08ac2dd837706f63cb409e8f370a72134411f820101a20f44000824f0d421624241848b03163a746ff823b1dfe04245328ecd00fe1dc43838f9d1cf508ee1bb81ad001a083c71f8009129e08ea127c37700021ae419d8f3504ce3c4416f8543050a0a0c74e800f1dfd08ae1bb837b1e5a04f479b853909a2034479987e10652210419d86430916099c0d68e9d1e221a1477f41778402239c0bb8941086a18ac1278ab1108a158a0bbc17506ee0dec796817704560f041dc422b827a05d41bb8f370402239c09c894302ee24ec338823f0c0203444688471000207b43b5882904563cbc30185951e6618dc2dd905d1e6908ae0ba837701a211c404d85771e6a18dc32a85af0c4215cc1154177827a08044738139128608fc0ba83771e6e1a541bd8f2d01a223441df8177088e24bc48d89330836165c250839b0c8e116a11fc37702ea3cc2100c1f102ea034409e837706f63cc47968201088e0f0c1df852f02ee07dc0fc8ee91bfe0f8c0c5818f09fe12c42b7857b12963cbc3058638840305d41bb837b1e5a3cc40f880d103ee3ba40c78571077105d61f0817506be0f840ba84af0b4a14ec0bb823f07520f9c068813d07a20dec7a38dad1e9a381410083870b9a180404d849306223b4c03f87710e0e20ac0058e4e870f0dec00088191fea07b403f82cd02363b4a11fc175070e05dc1c484af07a2034409e800106f608fc1f383e50b4a038429d838b1e9a38141008421102e20643838ff500ae07b403f811d059a045c769442186f63d1c7a285390b9e173451186930c023d242dd905d0e890e2e0ba835f82ee0e1c227423f847e05d217ac35f00d108fe1bc817706f6089479c420183e227e417a417582ea0f9c34f41758c4610841c582010a1a08fc25680690a7614e41e880d1027a166430c8ac30c260c440ba459986f63d1407d86390c56063a11fc37906f608fc1f386231e7108fe210850d095a01a429c838b040204f41bd86231e9a3d1c70281f9047e081c46f88e70cda19cc47288d50a070c4c318423f81a225340c781910412093c30c85b682eb081c1b588df116e2394473823f0cda3b7207dc37b1e8e3bb41bd8e051e8a07ec31c86010c56104446b859911c5034635f80d101f605d429b85030ba6166c1df844e8b37034407d81750a6e140c2e986bf0b3612bc07087990669174e256864a8b370e3c068450382ea0344216842b071e03440ba842b085a1afc07d8447045608e62b8839082eb03442be80fb01a205d4256823882eb03ec06886bf02ea0f8430e822489b7250c2e9892c891319b42e9892682eb1afc0ba83c8838f174c0e3417581a2) (ReplayFast.packedGroup 6 0xdec1aa815f02ba40742a7832106ae0cfc2a688ff121e241c482863509a618c4486401b812e00c401380fb0fde2004023806b0036024400580ac8037009c07d87ef1002011c1bb8437001600140068ecd1e6e368c7888e9d00363bfc170828104be1e0c7b8819d150206bc0d98f2f1dd215ec0c740ad86f20ddc1b180290a9a23ac4878903120a0cc42ec852308021e4c4329013065a18b431788ff12160cfc15f82a2812f025c0238377004e03ec3f78f3710023b3405680c904fe083c1bb873f0ed63dc40cf80a28193099c186901e815b0ddc79b8ecd1e220b8408f800d1dfe0a040058e9c8147003477f4097804e028c07d86c3004e03ec04b84df08a1025e0518103008e0ddc71f8da3004e00c407d88010686032404b818b1bfe02b404a849d10e1025e04b8027006203ec40083430146040c02383771c7e368c25f81070212005c48880711179042644280711119040e21b834e812f009c07d88010686011c1bb8e3f0146040c1a78027006203ec02383771c7e20041a18103021212640518da31d9a03240838097024e22f400b871b1109049e1bb837b029201c40a0847d122224ac3f387b1073616442c98a471251041e1bb80470062126479880271c7e03242ac80fb0fde3cdc4008ecd1a16341c1bc837b10e221d443584190a46050423e85650fce1a543ca887f0c1e041c31840ad804e00c402383771c7e03240518da301f61fbc79b88011d9a342c683820f06f20dec6ff809510e221d443584190a46050423e85650fce131c0938795015a21a43078b49020f174411441038146011c1bb8da3004e00c407d88011d9a0dec20a8435086e0f8c0648dff012a21c443a886b02ea12741cd85230282157c3d640a3814610cc013810301f5028e01380fb0146040e1bb8103008e3ccc083810908c6113208fc20f00020dca084c799037d041e07d803109be27a2051c3770206011c01380311e6603ec3f78f3710023b346858d0700260de420a8553086a10dc17e8dff1e620424083854507f21f3416b811f093a245443880a300d601c41a188bc823f24d443b811f0145041e1bc8377020e244c1ce87ad0f8a0fec08fc06b06860322083c37906ee148c34783f90d2a049c3e3877d020e246409288a082130ddc1bd8925122224a443a849d073a1eb43da87e305ae028c0358343117e05240a0847c820f10643c341038ba2002400281c881f7011c3e840f78c0623da077c4610f31032643b892500e2230205bce5f0c063972047c08f05ba0b8c792408f9d960b7c76e4079863218c202ac3150411011e013804707c201543cc845080ab1184226404787ce0dec7a38e0503f20f841f3837b1c0a011c047857d00aa3c6c26083d1000201e476984eb1e9a0b7c0f687330edd01e6000837b00f2151a047c4c106f6062474084e109c63d34769808b823e041a02ac04706f63d1c1f083e707a2022c2be80550e0a1c1c3a888170b9e1a4c047818909c2138c7a682e31da5023e1bd8629037a09a40c08eec80ab0dec1f38e8107a200c41f08f47008e022c1668e05004e000402b8f9d02523b4c27185a504ca1264134827706f638146968d291e8e000477682070302236c46e87530ea2148c3838f8f0eda01540c385cd0852175c347408b86f6381400081ed0ee21da4383881300ae173c349837b1c0a15f4740811f1da6138c0c48629037a09a410c8eec808f0f9c1bd8e051e8e0f9401883d1000207e4023808b1da617244f483cf1e9a3d242b8808f1e360b9c08a8119059a07b43b488130b9e17343008489015604ac49786e7038d02ae2a083f0811f00c41bd808b1da627a47a485c91e9a3d1c1f38e0503f20f4400082df03da1da43b788131f8a173c511825d0d263d14134899f1e963f4c56d8f05001e3a9a045c37b1e8e0f9c70281f907a200040458f4d00f201fa045c0310f5d01e61dd8770808f0dec70281f90002047402b87070ee2205c0f681870b9e173409b837b0b9227a47a68f490ce2175c493403180f20f9c01884090a7e14f420385510a32153c1e083bf004e0dec18881370116011c7028e4f1d023b4c08f8893116622a40a08147011e19ac34480ab0c5a04e431a86150c26227444d88a7160e0afc05b8a9501de220a055c37b0155023e08f88931156040c44f88b306f63d343528503011d022e1bd808b1e9102ae24084a30d5d023e08f837906f6224c45988ab1162051c269408b88d2112203cc3bf004e0ddc1bd84511e5900c61bb803106f63cb4023c3bf004e1142018c3bf0856009c1e8837b07ce0f942d2813d1e8e3814023808f1e8a02ac03c8eed028a36b400285a506f6009c21583bf07ce0f9409e83d11e8e38140478f45008e02ac03c8eed028a36b41d381fb1c9e002478281b50b4203ec46384bf00ba00c203cc13d0932299c03c808b02ca0d5c003859f021101e61bd8f47011601e2055c02708560efc1f385a5027a0dec0478f45008e38147a3849907a20de40648dad028a3bb4533807900d602cc7a48ac70c0624dc49a8941118a24f428f83330c5e11ec26987eb0f2e24fc097886502a21abc07b866b024a22b203cc37b1b5a38141fa84131c9e02ac2e8809500f221e443b888110fa1484199862f078a404a0a2c37b03f606e440784110ea6180c3838f491056102c72740c9804e0efc1f383e50b4a04f41bd8e05000e))) (q (q (ReplayFast.packedGroup 6 0x2b2046c017003600040f581ef03e2171c03381250191021e013837b00360f342dd8f491e8e0ddc7968a5b07ea1ab47a68017000217cc2f580871e8a180c81e8941126e208c3398b12810f009c1bb837b1e5a296c00d86ad0be60f342b889bb0b763d241fa8f4d002e00042218087013a019409a81f101c207ac295876b13ce3d2a027c02706ee0dec796801700363b4c0278a5b079a0fd47a385710b7616f47f08f491e9a1cfc171876b103617740828601015a040c02888fb061e407a027c02706ee0dec796801b009e2b2c2dd85fd011a15f4052408d804e0ddc1bd80e31e59013e013837706f63cb400b801b1e92013c1c88f470ae215e42fe8f450c1614c4209808d01ed013e013837b1e923b4c1bb8f2d012e013c20985fd0ae216f4284404f804e0dec72784c1002e006c00084e11e9a013c39f82e31d4e1dc4003873d092e0bda04bc02706f6005c006800500163c146d68ea7012e13847a682530d0a06cc78d80151dd9025e1cb802706ee0dec79680171e8e17947a28579074a13ba013c0c7004e139c2274027818e03ec00b8377004e025c79b8f311d9a1cfc171876f109a028c2b8844f098219dc34986290e6609a47888219037a3ba2051c01b0795025e013801b1292031c013861f004e031c00d83c909be1fc40628137040e0dac1e5801b0ae211341c684af0dee12a403440278036009c0628096805f13fc26f844e804f009c1fa80c701f6005c00d83771e6e3b3439f876b0e1a206c0178e9d074238fc56584091e66263c27f8f34805f03ec1bb8f37002e3b3439f876b1036009c1fa80c70aaa3cd44c78f330b76028c3cc84850899009e1fa80c701f60ddc2018405004e3cdc7668f331c7e0b8c421802f1e6a05042aa8e9c804f10b401340c788d2031a068c0a70c91032600b893911f619cc2f98942818f03ec00d83771e6e031c16682df05c63c44766826709ce046c08c84510792036428884ad00e1031e1bb8f3101f63cdc00b801b000207bc3b587710ede3dc440d873d1f8a031c26084e7088e1a9c76686a308c639ec3cc8fef1bfe0bf479986791e6a14ac797903d07ea0f2c2b9865304fe097c0cf8f1113e23bfa063c001002e0ddc0f7876b10363cc407d8f370036031c08180c908ce118c07f8f3301a2041600b801b0bba177c2e0866d123903fe2dd83c708061fea064c377003603fc0648f3281ff005c47d833700020ddc0f7876f109a03ec79b86751e621a9479a80ff0c0201441878243040a01244fb82ee82070c4c08240ff8002005c0f7876b1036006c2ee80d187ea0f22063c01706ee3cc400d88eb015a24242f583c8815b006c48085c50b822354090890c8147006c1e640978afa11a453c80e10719014600d8051012e170c2e3891e812f006c49085c5127d01e62328079012e03bc324843b0862181c1c8409788c21194228822314b6038411c407989ce10fc228867f14b500661c78395085a103200bc017012e0062038c40510bd014600d88e506ba236200bc37b00e2005c10b88628097012c439886900a221b2038c37b1e0a085400b40198032005c1bb82171c7d006600b8377042a028a00bc37906ee03fc795837701fe3ccc00b837700362b2c71f821300123bfa00bc37700362b2c71f820f003202b403c801704263bfa00bc37706f63cb422884df003616ec3b08acb02c6368c7668e3f0b16003c74e814100e21234435840305fe1e6445e84b9002e2212038c5bb00362b2c1d885f90bee100c3c68203015e12dc128807080f300641bd8377003616ec796876101f615340688eff0b16003c1bb837b1e22006c2dd8f2d0ec23b3407d8acb1c7e3a740a08079078e00a4203815f117501e61bb8e3f1d9a3a740a0800109820d5403c860911823cd413f80c70ca20b2c44240d186ee006c56582131c7d02b600c837706f611347964019803616ec1bb837b1e5a1d845658951015a03441bb8da31d9a38fc1bd8f2d095e12c4242807102be3a741d88141117a21ac00c88b481ff006c33e80ff07be16ec00d8acb06f615f42348e4f0426285c78240ff86f6086c7a440fb8036054a071c01b01fd03262dd83cc818b135c19a40ad8b760f2c1e684030f31025e00d8a7c804f006c2be838c80370de41bd801b004e3ce203cc00102820a1430440478c8201e43104031800a36aa013c21b15a2006e013803101f6006c22884df089a011c4008097015a01de048800b0a2e0582038c37702ed011e02383771c7e01c400d8027006203ec400816308a2137c226836f06f601dc49288bf1222149c0b4832f00de127443a843700ba1e6446d84b3096e08c4446892b018a1b2c15b847d0fd60f6417c830713ae229203bc0710036009c07d880102c611442268077015b10dc231879880e3006c013803101f620040b1845109be11341b78097008e0ddc1bd88f111e622e44768527093a1064056807110de10dc3cc84b3096e222447c80c5056e11f43f587e70e6e1ec4071839b0026164c1d888f6815b0ddc71f401b812e00c401380fb0fde20040238377003602b42a68029019101de03b807310d503261bb88bb11d6240c03b8e3e815b006c04b8031004e03ec3f78801008e0ddc05680290a9a030454b80c911fe0cfc56940c986f6243c4758903120a176431a8523065a128c24040ad8036009c07d8801152e1fbc023837906ee) (ReplayFast.packedGroup 6 0x1f40ba824702c607bc07181f30656208c0d8870d1696034c0fe400380060bbc1758ec51bd61bcc15480371de63b9c005821504223a32175c00305d6172427583f5069a37141a1c03d06850d360018e2f05d600dc2e483f509d60d0e1098229130a01f2175c0030e761e72001c2eb00060aa41268dfb1c1202b43aa85491bad0bae4128026855313ac2e482eb1359049e3f4812720c5012e56583d105523b32001c24d000603540258027007a047c0008dc10366001c6bd404b9b8e012c061400385de000c05640d589d617242de80d505d60d0c29e86908687418c175882d023501f601e821300fa057a06ac4eb20c60bac06a811a800705d400180371b850cfe0fc829486670dac0514331842a03a406b8228865f051426180ac865b06dc05442b58b7a0ad41e583cf09c2062a15ac40900e2062c15a432981523a82190c2f713a202ba18fc21304510c7602081e284570854115431980820c62112c4e504490c6609b87710ebe129218ac2130d650c4e71f8f2f0cf63cc2052c3e70bfa0f342bc80a507210c1e78f81f7060d0c3e1418e56860f030c71b42ff800a36ba12fc25f1fed0abe0fb81b5055e05f2167c479059d03e607c856f0fba0f9c1a685fc81f315bc3ee8fe10bfa03e443042f99b5a08ee10a823a85eb393c0028dac85df010401342e783ee030a16bc1f705510b3e14389cd0eba15cc7f5879a83ab09a413f81d4859704dc3b842c78506006a162c045042a0842091c5790cba048a160c1af08b90af623c8b26829b132c0a64253808a094a15dc04507aa07d437081ed0f92200a15cc1f7008a059215bc57d20310abe3aa80ac824f09fc09342a383ee0a5638880ac850b04dc302426d8cb6099a12fcfeb02b909567d6815084a7000c1e9402b80560a5432d424f82a23f3c39c41e383ee0592000c00103c50936000863c84930004374408980020222123c00107dd090e0008fa0847f00042ed423b8002262211cc0010dd508de00086f48463000438140b9800202e2117c0010efd08ae00082b8845300047c842238002186a05ec0010179042e000810a8433000434d421180021c62105c0010e29081e00083dc840b00044b3420380020932100c0010ee9030e00080c283f700043a441ef80021b220f3c0010ee5077e000855c838f00043fc41bf8002168a0dec0010ecd06a600084fa8347000459e419f800229ea0cdc001136d05de00085e282eb000436a416980021dda0b2c0011019058e00086da82c3000436b415f80021b7a0aec0011769054600086e4829300047c34147800215b20a2c0011755000e0008002828700043a6414180023f7209ec36513260b3a09dc1b7020504e600082ae826f00047d14135844e3b42097ce29000a365a095c28301d104a60da8102824f09a42d341238b1a1944394800f0d0e123c11b41218002152a08fc00103cd043e2c2865d0a3a027c504835905760b04394864d0bc2267c36c86bc821311e4143880b16022b92083c0010506212c7d182690ebe14d40a741058002040c5138210820700044b840ff800206cc5d586e51ee23f3c0ce8aab008503f628e86830a5503ee00481c504361dea07bc0010421008e3fe8023034103a60008b2e81c7000441840d980022dd2064c0010afe1d22063c123132a1d02058c71f0e4d02b600089868153000454d40a380022ae2017c463005d025e0008fd080f7085c000807a810f1b740ce408585063922029c52f0e2501461168e4c809f0004802404d80023f2a025c1f703ea37f2013c0011f49006e00086b0802f12cc074400186f20ddc346804d0002090c013837b009e38141bb8f2d002e3d1c1038055030e2b0c3b581af1ee2066c0d18f048003009c1bd804f1c0a0004025831f004e0dec02683771e5a006c7a380510bd609241e585710b762114130860c8097006c0254001804e0dec00d804d009e082c1238e0506ee3cb41e585bb1e8e3d240fc800108863d1430683508003024c000802706f6013c702801b009a082c7a381f9002e061c3b8870700a604741e585bd0792091c57b81430152156c2a98051010a13c421e8112809b009c1bd804f1c0a005c02688d303f23d1a026c02706ee0dec796801b010e110c00b804f012e21bc00d802706ee0dec796804f010e005c70288ef009a226418d8851088636b404a8e4f15963d1c55688f70b8204ec47d4097816210ec0988206810f009c1bd8f47004e0dec0278e0506ee3cb400b801b010e23dc04b8eed03f6081c46940978c2204c2043c02706f63d1400d801711de013c1bb8f2d0b8a170446988fb063a081c4648ac30fe2165430c88f8809f009c1bb837b1e5a005c02782fd1e923d1c04380a30bfa15c44dd83a30872025a051c087004e0dec1bb8f2d009e3d1c17e8f49002e10bc13680978fb623da043c02706f60ddc796804f1e8e0bf47a480170036021c2de85fd01e60fd42f5826d1dda3d1407e81a90c063c140d188cc810f009c1bd83771e5a013c2a98f4705fa3d247a68329012e26ec1d186e3087210ec7a28087013a180c092810f127e25043378908812f0dec01383770afa3cb2027c02706ee0dec796804f010e138c26e8069011b15f42358fe0810f0dec013801b0d5a3d341bb8f2d002e296c1e683f51e8e15c42dd8fe11e92021c47788f5011a1dac40d85df0bba041433988fb0206)) (q (ReplayFast.packedGroup 6 0x2560d884950a76045203ac09500ea058a19fc0371bd90ce633187a2865b00dc19f4187806e061a18bc7f30159028e01b80a285cb15e44dd8fe100220e8c165c189056f1024360428b8cba196a015c5850cba00aa0c3c2cb030d088e165807e824f037c4d4407989ce01e400c800f089e114418b812709e60b942cf83c90a6e0ce2085c32d1dd63b9c77085bb04463bb408581470fae0a2c15b8ee9147239d2145c0ad1fb605247c784c101661294717410b84463bb42dd810b1dd239d4137c0971fd611641378a3882173bb40a387d71dea16ec2be857501f237ac0858e2f01661304222800b1041088e2dd88a31d8a088c7748eef028e1ea40df8e2f15960f444d0828a844716ec4518ec5028e088c0df8deb102a38ba017c5bb05fa103c0178798865b3b847738eef1de60cb46cc8005065e38ba1afc45907f90a2e0028d9880f3139c2278451095a1194279835c80330f9c03c80190c3d09ce145827286bb01c41e4412d8126019202bc12d00ad07b60fa81ec809b09ac02643558f161e121a9c037066109ce139826286a307dc03f434f8d4a108a027c1b7009d028e0fc80a2869b07c407a41cb8396063a1a3c15902350b6e35282da868700f4355432b908214cc319431f84d639ca154c2df007a08ba12ec2df00f5092e747801b1d29084e10982df00b10926171822884730a0c41e423785be0502105c75f0ee21e420bbc177046e082a0c8c1910496064a11bc2690bd908c62bf81d58186214c123416f88a609a411c40a18f121dc416f81ed04ba07c40b7403f8142085c23882d1007d02f62298471017903962c280e4824f153c09340478ade011a055c3470155016e28a805a8363111c38b41738af61d8a06ac2a901a9006e0bc801a82c315ec3c740d7808208c2050c3f70142035c282412789b2049c22740a181421ecc0d341278a220ce2071c4d906e1012e59c881114dd00ee0058126803700ec00180e3044e012c00d8e8b046e0a042f881b303a9038e001816102e6089c0718e72835300146c441738362012a0b0c11f0095007606f801c826b00146ce404b809604d400d80031e3204e402281a91e3d012e025813580763c740b9801b007611fc00181350082058409b8fcf0ebe0014124888a82e705cc01d80031ebe01140f18f628633002c74b4315836a00020eac0051b75012e001804b00820752124c1b31b5d08de0058eb283ab04d43f481d520c50666020813482e71e7c001803b1e7606d41278f3c827300146cf4127800a3632078c5830ae9026e16b8953013500ee0b9803b08fe006c0018227000a3c6473f826b15c603c42d48daa81e336ac3e08472807700ec00d8003044e036e005811f1d49010e02283308077010c01d8045003605cc002857901b6367c12481f71e3d036e3f480db04d204e41988db28077006c0b980050af2000c07881ef007503c600187e920c6036c093826904fe36fc6de821503ee1f3a03ec037046d010e0218003044e3ce2021c07d00861e7c00d80031b4a39f40d980f11e2617c4140800b1d3d03c60018da5024e05ca021c22700fa05cc07880030cd6010c6d58e7f1a4a34840d98459033216aa021c17300063c643f4826901e219ac6d58e7f1a4a348402184590331081605f8721012d05ce00181351f5208140018135008204dc3b886990cb205ca102c003026a010478c81e31e7906760f18f5281c7002c00d407d800a006a01dc0051b41006e00d800303ad006e071801b0076084c01e81370ebe1dc45ac819c8077000c109803d040a04dc3af87710fee0c5479e8747200200ec18c807d0af20c7c0ed8f5280fb00f409b8771062a01f218fceaf000e36d2071c00300360c7c1138e4101c638620ccc1990ea50c7e0018307045a030c0fb8f30863300f409c4307842600f409b87710d663cf20ccc7a90fae0e141c184411fee146c27b849d083e13520bdc03d0f3900ee0bd82590331006e1138003007604d400d8e390fd209a472d81f70285006e0018307000600ec09a906304fe006a183c2e71e4d05a61fb906080773ea401d80031c9900ee183803b02d10c1e18c830680fb0fdc03e431391d22b92175c5b901690b5e2c28a7e8423078c72d404b826e1d7c025419d862a3d3a0b9c5671ec105a616e831e809706d40ce8aab0485000e0d2804b00063bb2069c39902d1012e001804b0422034c27586ad001617240b9811f1d4d0846025800301a613ac2e486ad02e60aa478d40d3834a0bbc0018ed2809706940018e4f00060bbc02585c907ea13ac1a1404b807a084c0af8f8f0d663b7a001c0d30006012c35683e704220aa40058ee91dce1f0c746421181a607ce05681751c5d07be0d98001004d034e001804b0d5a0f9c0f786f30552002c0698f331e223a7414080e881a7002c15486f3000a034c3e18d8d04763ab2069cf1f1b3e3c840fb80d283df000c02586ad07ce03540f781f31e623c4474e81f705021ffc73d41f381aa0c1c3e18e2105ce3aaa0f7c00300961ab41f381f3062607cc00386ad07a207bc0d982471ca60b5c72841f3800e159c0f781b30152091c72a41ef8242360a025c2ef00963b120b4c1b702d1012e001841d009506c60da823e81c709ac0f2868a8097038c03582ef025e08ec76c8ed703ee012c2b38ed481c70bbc0908e2881a706cc50c8ffd167101f610a803d0186) (ReplayFast.packedGroup 6 0xbe61138db885ef002c6c742e5807a38a207bc30f01ed0b160fd820303aa3872081c203020607541418e2a8583011401b8e00857b122c2aa86190c9d021e1408086857310e42d742a983e20292109cea30426387a0afc15d02be0b7c37742a186260af201cc7a91f6e00e214fc2ff1ca100e61ea8a8500710a4e0058eac84033c8474b82011e45034e75b8d931d7e034c75d4287807a00dc6e0426d807a00dc6e4426b830a063a114c27f02090896734800b1d6d088e1118e3e810b0754042810484470b1c79a42118b5e254c2d941f58b7a0c8a0ebc3eb08ed070e10181d51c5106fe17c8f48833339ac16f8e3a824f0014729412383aa38da088c045007a396a075cf1d1b3e20e479040d585be05b205ac5bb016902960208222807f158401f4073902a029202dc43700b5017e006801880a3095c2b1810a803b16ec451401983e6007406a801900a204840398e4d1ca601140914051803a035400c829304ce0c0c13480090b1a0444090819908fe196c10d865d1c4238fc6c18e5105ca385a00cc01d01aa048400c819908fe017c0288e3e80bf0264273832b08a2113c0078453095a02541bb8a0300120f2407583d100be1f547248e4b1c3e391c7228e151b021a940fb812683330074090826a8033007406a80190242394c0cc8e59037e38a404c829e833303540908079834a075a00cc01900f216fc26481211ca60b147284079803a0354090801908fe066411382108033048400e80d5044a006403c86ed029205447c78fcf0386370c03f8dd480f3006403c41c383ea202405e40738526099c2488303013201cc27486171ed1048e14982630386099a06ac227024239340908e4f01aa048c11485bb0b1629347298e5100120b4c6c142298cae048a0f2c1e31ca50356091801d050e16340078293001208a47108d8301aa09b432e8e1709f2394206ac29304ce0b34131826901aa38a402081e4850f048c0908e57050e1f9470b41c384d20b340e142298526098c1338269059a08a2091c121024638fa14fc2b91c99090e1268dca8247090c00e8293053e048c728429f815a1d5414f8e5284d738a418e8e528487393c72b824304d60a1e0078e2084d73964135814d1c9909ae0048d8304d639442bc8697004e114c01b8fe11b9509ae0dc824f1ca5090e0eb801d01aa0bbc7144229807a07961148243041e0b020b1c26b03c903e632e86210e5e27ea04cc43f00e5024e190836d05ed01ce2c5809880df15cc07c401d80120c04773800f1d1a0a1c77b82df1c5e00f46cc825d055208a40ae82951de63bd41078fc503e2162c34e827f035a06bc19a803d02c61bf40ae872b1cea037c00e809300e601bc03280cd07a211c415086530ca23bac35b865f03150cd616f803d06d60a5201ac4c100690c0618081211c6d02962dd80a486030a1c090804d9cb20b7c0268e1685cb1de422f84c485c715f42348fe082e3139c21f8801066a05c452d42a385be0a8a169c1b90732051c05681510f521d543ac84aa850f0b4c143834085a70a1c169892303f90b4e1438f1f1e3a093c0dc80091b3d0b160568755053f209c0048d82853b089c7014287824238bc729816f1c2d09562c590148493002c1bb421784aa26820fec2271e31067e0fb819e83db00ac77941bf85c60104151413d808a04f20d3cacf0fa601fa0b7c7df015905a61268dfa819f09346fc40cb81be032c0ae40bd806e07b203acf5b05663a1a021c24f1e2900fe2bb8338805700fc03a802b08fe05a201fc075008638bc05e8009007d01e603c800f06ed00fe01580431c5e3bdc73a8075007e02f61978ee0807f38bc6cc8217007a00fc77580bd04923b1201fc03d007e069c77a84c1001e0c0c227816f1d1902f66cc8e2f007a139c0078451089e02f4746404380863b14020800d037e3b82021c075001a3b8402180ce837f0cc403a40cf8056174477082151cea01d412b8eeb0216002c2738e8d08a2113c23884ad000a366406f80cf050e3bd41b3837282f7011419f402b8ba200aa04fc28715d1022e23c834e80570e1c015807501aa05a2015c1bf00563b840218074805700ac717817b1dd900ae73a8eed00563ba422c807504ae06fc085808b047a11c4002809e811706fc77082151cea3bb477484591dea0b4c1bc402b80ea095c0df810b1dc23bb473a802b1d8a3bdc2678301053e1dc477a87d7159e022c2298382805706fc7708075000a095c0858eeb1dee3bb40fe8ef500560d4c1728dea83fb3b840058e8d10420d3a0d3c5690f6e206c3d081a7059a0a7477a41bf801a07ca0b4c2ef1d8901d61c3807506f6000c0048ee0825b1164182407586f60b146cc8e2f00ea06fc7624075807a05d409b81630f7a1dc43868757070a07c410b83891dd60fdc0b4807503fa0f440968dea87131ab41f3836a858b3b9c1bd800d1dc2000c77582c506f10e1e1138eea870b1a2c774408b9bd60dac04543838afa0fb4427872f0c610dee1bd8ee71dee0974717437b801a3bdc7738ee10d0a0de60058e8c84c30fac1304075806601d21bbc4e7089e114425684950a6e19a21b9c4e7041a10fc071865d00e201a41e484330f750dc610a8f9486cb0d9c0c54341804e00f471643118d5a13ac1884273875a1e8a04fc5850a3a1974139852b04da027c1a086bd0aa615441d642db85be0b6a1b1c48b08a1)))) (q (q (q (ReplayFast.packedGroup 6 0xb5405081d301ba05c2050c01501b6021c00f8089028a3dc407540898afe16ec17e80b30aea139426b879908c6011c333856a80db005478e80db010e005400f841d064e3c8410a8f231e3e0224792401f80da02842bf801f03aa047c0038e20814315fc077801e80df15fc00a812280db001400fc01f1d06036c2bf8857003e36240db80a91d0d012e07184e7018e216c1ae401f81b6021c025801f0b7a07d40d2806d01b615fc03781d504de390a037c57f03aa3972036c0db0096007c0d280db010e07d40ff81b7048e38fc18284591c9d007e02580bf01b615fc42b801f0afe00540ea8e67033205b200fc06f01b615fc42b80870096065405081b70156013c013814702a21bec37f875907320c1400f859d08b201b405b8e6081570644134857f1fc226ec0468453076610ec04e811d040902862bf80bf03aa0a1a037c195010e036c0c8827904f609a42bf80bf02ae012405580e68097036c043806f056a078402580a101b616f41378f448143036c04381f50b7a18b42bf80a08097036c0378087056a07842bf885704160a2c06d85bd04de0e640db8f4900963d1a145c0db0afe215c04381f5036e0a2a105c0db00de021c15a81e103ff07fc06d85bd04de36b20ffc0db010e07d46d141e189ca216a037c0bf032a064413481e101b6021c0ca819103fe01bc134857f10ae01ac05f8287036e0ac43688399062e002c10542b1836e002c14ec57f03f60ca2145c0a91e650a1e2bf81fb019d03562bf8da901aa369a037c2790afe26ec046806f07660614053841683ff06540c88269017e002c073c0e7023e0c5c75c41e1862e3d42073c195010e036c0c88157154615fc42b827901ce0b8c1d78269017e07840db81ff134a037c18b820b9d7a012c76041ff8732082a0f0c57f032a064413480bf03f60c5c6ca41dd9b52362c3428da6817f005405f8f1d01b615fc42b808703ea005416a8d9f036e3c7c0258f20817f077400a8287017e0b640e980dd86be078205fc0db0afe02fc0ee8087032a064413c81ff04f6012413483e71fc226ec046845316aa0ecc08086e308760f24031810d023a004414d80dd08e20784294844083ff036c043857f002a0d6c0ff826b04a201941e883e703a60a2c7948e3b007a20d2145c1d3002a0b541da41dd81b6069406d857f010e06540c8827b04f2055c024828b01571554245829b057a02ac4f9415784f209ec2bf835b03fe09ac1288061018e019205fc0db0afe215c0438015032a02fc4ea818f035e0774128806500160f441f381d31e3a0b5414383810f4a1bf47b88805053a1d02063c4e710b60d9205fc0db0afe215c043801503fe02fc2de81f520120ad40e9865f00163c7414381570c82114c38080c7053b085474d4157802a3c740ca8aa300160ebc00a82d502ae0a1a05fc08701b60a742bf8195032209a413c818500de074c0a3872303c211644c080bf0faa130408e83d101060f220f0c0151e35055e0db80150562269406f8e9900963a6a037c06f07ce3f844dd808d08da18641d9807103c2075c05386e302ae0f2214ec00b0517005478e801501b6021c0a386ff05c60b5414381b7100a3a5a143c0151b3d0a1610690088473197c231862083c30cf41ba41d18b0a078414541918afe064c11c8190813715fc04d818e839b07442bf818504d6064c0e6866484db3d6475787251db508e63308780810f15fc04342338afe08e20e7c1cf153d082e08f8e9c83a700547884171802a39e2062c00b018a045e75080d51d4503160628fe081df005408b40d181523c82062c46102e203141f3807114b6034407741cb9cae076c72a40db844e036c05681751c99036e11380db002a3c620e0c0071c45021e00a8086833715fc41f8ac303220b243c041798b7602cc565840b0442141c2ff86bb09e105de39086fd069905a617b8d8480bb001c02e40f18b7603c20abc10d0121055671f8e5102770c146c140f3809206140e5408781e6021c12681d5000a371a08bc1d5000a38da083c1d30136129a02ec1d3094e230c1d48443152a017416140f3804e021c003811f000a0a1a06bc2850fea0a52067c0cf1b19021e0438154819f002c6c14087810e160406b8f110b0205e408f8027006e08cc005826c81433cd41a58f2e810f05a40678087053a16f4013803d006e03cc41285bd0b9213ac70480a10c5a0a0c11c813b0296041c08b82cd0641045e3488731022d041e2e882eb0c49028641d80a1050204ec70385851c1902860508dd30016378a050c5c907ea16f442b834b014208540cd83231b9902866f0800b1ba1021e067829d03aa028401b8e0f1b960b7c00580591bba085414080871c1604ec0d785bb0816381c2c181c0814307540bb8137020e0284105815710ae3b040058e6c853b009c0c3c045006e380a067c29d01ae033c1608f311bfe07e40c38207018608547668e3f0de63cca160c2c1004d0a7606b829d1e210c462dd8312853b035c7988dff077a0cb20abcec3001639ba06bc57f01ae05561268d7c81af05a418e824d053a1f0c6ee83351c16085406b8de70b921ab4188842b02ae05542094335853a009c01e88250de6372a18ec24d063a37ea191c00b1bbd0c7670782df063a0c860b68e0a863b089c70181c71b9616ec56583d1042e381c189c58320110c3e245830181ca114217fc2830d39) (ReplayFast.packedGroup 6 0x22c6d94061800a002c00d8061036601a4127806b1cfe3a241508e7080d7042475540699eba3d042be813c80c336ac01d8db5029a36da02dc00500b620540df405b83de0be2028c005049a01b2015c02100a600440ca81ed0056002c002881500d215f402d85b90f3e014202dc01100c23bd473a8eeb1b32011404f402b8042014c02d8069002207b40ca802b0b72089c028402b802205ec015806b1dea39d46588cad1dd63bdc3f684cb04b61ef412f86cd05da115c22a847507fd01a60088eec8043014c00880210006016c034800b102a15f40468fe1137611b40388a5b0362039413e81d70dc6029c20b8133021a29a40484069800a01a401b806d9afa06cc1278e0880d315f442b8331033900860298069001600140088195004e01147528e7f1b563cf40d980df03ee0c540be8f3b0e9e043c37e802080d315f400881ed03b63bb4775813d1ded01860088e8f027a3a42029c053043600447728043826a06cc021405384360182023c5bb0166102c565804f05fa137c26b818b1296118c2268053008d018601f802d800a00b202dc3b70022065408580b503d901660088386809f15dc078403f80223ba2016c0ff1b45007e7738011807e007c01680db002216f41188e4f04de385a01fc0db034a004601f8011003e15fc05681d50f16395c17f8e58807f01bc00fc02d01b600fc00f85bd009e03240058ea704de39c200fc00b005a036c043801f039a00fc1be805b00c201a410a857f00b20b7c0648eb080c3004406d8087003e073401f802d06fa016c00a8f231e363c84792808b063100fe008802d06fa021c00f81cd06b6036c2bf8311001600fc03082b509ca054c2ac866308c61ebc53a84490c4e03842db818300da08cc136406d802a15fc79081e71d950186043800b002a036c00f802d06fa004401f8311009e09b40478140807f002c0028311039a15fc10684e7007e113c228819308c6186424a855304e5013e06d801f001600441888015040100fe07184e702b20454227814b08c60d72008c02d06fa021c00f81cd06b6036c2bf819510ae14740838585013616f40b08183009e127c092884f0a22004423784b5007d004628e85bd061e0042027c04f00c101a63e18292809f021c2bf80db003e0734016837d10ae041c28e85bd06b605840e8809b0306013c32e8585107a09fc39486510016087424787a280c315fc06d801f10ae026c0d7801501a1013e28e85bd0cba161442b8357009e018405387a3075a15643188238809f139c1a3402d809e00b40348223010e007c0e6835b01b615fc20e83e7064e09843df80af00ca07c403682830da639540408e5880db3d740e38e5680d300b4034804f010e007c0e680db002a065403680850b7a29342b38f351e5a3ccc10a82351d9a002c17482cf1d390216034802d002a065406d8087003e01b402781cd00b63cd479983bd06e1020610a86f080b716ec2c1840b159608840bc85ff02b20cec048805b022501b60e6857f083a0f9c7f089bb011a0984236818900e20adc0ad8a5b005219243c6800b054a02041a4402d80d2036c2bf8857003e021c04d851d0b7a05840c18585020e013c0e6835b00da00b424f8125010a213c14d852d05e101b606d857f10ae007c043809b0a3a16f40b08183039a013c1ab806d0016021606d857f10ae007c04d851d0b7a05840c1883d0502045a034c04f003e021c06d82e3062201a479a82c7034a38fc005808480d3007c06d8311010e0b8c027857f013606940b0830f030601a441e8281042502167998f370d0a3a72034c01f01b60c44043857f107a0a04062404f8afe00540278123010e007c0e6835701b615fc00a8f111e3610747f0808d04c211b40368f2508a601a40f881a7056e3b2a016c3e7137600b4032406d87ce3f84046826108da019c03881890d822782027c0db010e00541718f10803f013c036801f0afe05140fd80ad03aa02aa027c01f032a036c02785bd2012163c2e8808900da15fc05681d506aa072a027c04f003e0224036857f03f607540e082df0282395a027c04f0112007c050806d0afe075408282831cc6386c0968d86809f022400f80a100da036c043857f032a02140e4804f07ce26ec04683b30aa60404371843b082e066c31983c9013a060c13c850b021a09ac1148348810b007c044806d01b6021c2bf832701090286044806d01b6007c043857f016e02841ab8007017e038c2738631089e207c13481d501ed02fe044806d0afe0b1205bc0db010e0b8c044806d003e15fc05b804f0406075405f8103036e35fa05fc4e7089e114c09d404f811201b40ca86fb009e035205bc08901b601b42bf85bb050a070a044c06d0112007c035857f03f6051405680ab9ee21e2c53b82248113007c06d8195016e163c4178005016e022400580aa8113022406d808700da01ac2bf8fe11376023423683b300e2075c05386e314b604342608091041e15fc04380db1fc2114c0fd8981009e05a205bc00500da036c56583d100d602dc08f8217019d02de06d8087064e002c036857f03f63a72044c0db003e021c2bf819505c6002c044858f0e6a0014055c06d003e15fc05581fb028a034c7b88283099a03a46c840ab80da0a740db81dc80db01b400a8f1c80db0054036857f024501b6002806c8143073c2bf81850e9603ca036c01500da)) (q (ReplayFast.packedGroup 6 0x7c04880d11e0e3c2c784860300f237d405b81f900a2173422988171032113c01c8ff50136035c03f84e71d8d01e600f8f0904a6035404d405983c63b8201fc043007e016403c80470052003c7848afb0109016611381a51e7d00fe01f8f330cae395201fc07b005202b412e8fdb1ca2030401f883900b101ee79b86571cb1014e322805280e7114c38e406786b20d841798a5c80cb0c0c13b805e807f00fc6c140558aa60dfa020c029008201ca029ce350087002c0144041801e00a201ac09513f22b0c4a6805520960d6c53840298086003412680291b960934014803d01ca038c01a843f034a057c7074035849a00a46f382dd007a036c072807b045e086470580351c1900a607180e50086002400680db034a00a427380410ec220041e485bb08e20fd40418537089e0474209845308c610c424a80fb00ca07c4029811b027e02240338e851c2e3a0c3408e8680cf037c03340899b66360c12e8db680cf02ec05880cc80a7010c07280290082200427383c90a6e038c00680090436113c2318495008a0a6407d8453041a036c1668337035a06bc0298e3f1b06385c27a8e508083039401484e7087e010c00480e301b60694020803d02be014c0458db680a7038c0728029087e0222020c02901ca010c00681a501b6396406380991cae014c72a402981ca010c004825701c6003410d80e701b606940478067012601041e884c1016a086401440b59d9a38a46cb8edd007a02d43878ed480cf0f8c033404181ca010c004800d0436039c04983d1089e114c0208ecd068638a2020c0e501c6086c0d280410d56033c2b8840e81cf002426b81d90c7e112a033c257034a023c2ad80e7079615c4074806703e2081c172829481d3413c18d883681cf156c041843106d9022e0458e8881cb010c013802f801a00ba071c05f0085014e16f82db0d4a11c416885008087014c071804301ab005c013404381c637d406a82df0085038e040805380a6036a070c1f3002201aa06dc0db044e3a946c6821b1d3a0384756804f1d52038c7108acb07a2085a071c21b0cae3a72070c2271d4a069407180e11d25038e06d8d8d002207bc74640e1801a3ac412e8e2081bb002403540db824200fa06bcf0301ab069478740b58af6057a055c0b5001e004410d80ab1dfe094c78440d380ca064c0c78251154503460308efe819f0ef406b40b5844e02d2065c1c50afe03ec07c84b505ad02d60678f0300a6033c78180cb003e3a3c05a8eb5063e0c5a067c05f0197005406580ab0afe09547a18f190afe0b7c01780d68197003405540c9844e3d0205fc257003e02fa062cee100963bfc05fc2bb1be9016e02d8e3681730a3414b8048816f37d41ed8f0880e7048403940b58156092a057c1c7003d02ae0088f028153017c77040a79e120acc73b40a1849a37c204ac36906c208244ea407182ba155c0bb81bc8097020400b81e31e11005e00b8ee1008200f47638e3509ce02cc785800b1d260694787801500963bec2288f0d08e20b6a00bc041007a3b1c71a84e7034a002c0028e7701663c3c7498d9b1e123c2c06f844f08a2005c0fb84ad08ce012c0388f0d065602541e486a5029626a204fc041006e379204ec173097616ba04dc01f1e05024600f8efa80c70fac031843b0261022e16681190236047409f80b904b2032a044c03d01ad021e08e814b10aa02ea042c1a51e0502061138f0280fb07dc1204073801638d2037c1751c6901b6002806b824238d2034c99f0a1e2d7c3f4863080c3095c00f405b84ae016c00f8e3480b7005400c4029802238d4004806100b6086c03c8017075e38fc72c8e171c6e39447108e291b060e6406f82e1005226ba030c0611c52004471a81c5029e068413481f1052101860088e3500f238f471382a90341016e0088059801e38d2029c11f003d014630181f907b613f2023c011003607ca022c57f109206ac13540038022000a021c32d1e1100ee0088ee900363cda019c0111dde006c7a84031862a009a015cdf5006638d200fc01f007602b43aa8f1f05ce07dc71b8a190271007e01d801f006200aa01fc007000a3882018c12101fe00c409081490eda051c3eb872308b205ac51c87d507fa08f420f84f7093a146c01f81f7049e172c0da8846806306a470b402b8062007c01d8043065e03fc0568755034600ac4a2812f053e06bc2bb80f101c6139c1068451089e12b422987d507fa0f441cb83c90b6210bc0388308808703fc19782f48063007c01d87b9045a000401781b3006100fe0938db08077004400f803b1dda004402c81f303da39d42dd87ca807700447738195044e3bac085803b00823b1445185bb03d900ee0088eeb0662013c779402f808a00f4726402d86160f22010c02f008d007e0908021003e38da010c01f004200b40908e45002207cc0fb80ad0eaa3f6c01d8e43002207cc0c0826904c6013c13f8b2d1c8d00ee00882af03e500b6010801f024200ec72a8e53002207cc016824f045606cc6e587bf1b0500ee729802d00e6090a016c01103e60abc728402b836a05fc0944021803e0cbc7268045002207940f9401f8042007c02181fd000a367c0d9807d015237ec40a8f20803f007c010c021005a00fc010c053004200ac00d80510016001402d8061102a00ec0d9824f1eaa3d4c7ab808b1d5500ee01d8db51b6e) (ReplayFast.packedGroup 5 0x4847294005802e00240098005006602bc14f4005802200c400281f2801300240364017800a0374002801f002207cc00b8021015a058c00e4021807602bc71f401d8242385a00bc0050012007404d801f00ba1efc0f980090b22004c6678cd3005637d409b8016803b01740f98443001200843df801c804307cc1e8836b00423c240158df503be05bc056819f05461c2402b4021808e030c026401d9e060c1c726401b807a38fa00cc05f038a003c2f4828f0532272c13d86c50341005e3b8875316ba0aac05e84ed055a0bec19281ba800f001c00c8017008e006c00e80011cb1007600b801b05ce001e00c80170036001c09080311cca013c0888026802f005c00c806a8037005c00c80e0800307dc00f82df0546036405680011fea065c0f440198032006c00b8023003a37dc771803700fa010c0b28efc803b086c126801b0086008400b8023000e37cc6f480bf1e06007404f81e280470104002821b000e005c0118f031596006c05984d707e610dc21a84e709be069420585bb004a008400d800700ee019c110821f068a01242fa8275061a15bc2c18265048a1b9c0c64025800e005c0118f030b7616248044023800e0edc0554021802e028200dc01b002e0064040401b800e069401040198086007a00bc00f001a00a40284007802e00e4003801b000e00e400780291e42017c0d0800d03e206f402d40178072001c2c3802300ca003c0148f1f04363c442bb865d04a63c640d280cb060203e400c84870906119c00b844706b9008e10d80070072017c0118025155a0682012c1c5001215ec2c3809c8047001c01c802300be014c15f803f06b6009201fc039000e017c029803f0095014e0e2857b0b0e0ae40b3404b800e00e44e5805e807f09ec30c80b900aa1132011c007002a017a00dc26704c6017c1388022802f0dbc3dd4007800e3d4c7858011003e3bcc00d8074800f00fc0038017003e04ac06440178102001e025803f034a001c78780171e1202b47fa80530122005402c4007834a004400f8029000e07b411d8db7046e36d2025c03f00960184008800300e63bc41158e0880e7007c039828301463832039c01f01460364707406184363c246fa81f9076e02b40de8ff51c6a035c124807f1d8d012e0c3804b030e3c247818df503f20f5c0a3815102923edc4098f8f13da07aa025c011066500fe01f809100520d8c245803901fa0c3a01fc0610096005401f404b80c200e410d80d10aee3c2412b8df5016e00dc0fc804b1dc203141f4809b08a6069407c404b80c203b401c821b01a23c2403982a6807f012c7704039843600fc01c80518242016a01cc00d007e))) (q (q (ReplayFast.packedGroup 4 0x3bac6d5809b036608fc73f400b9bea089c0008e028007009c001802f00220204001c003001600541268dfb001a004c001800b002a003471b803d001e3a5c1db80051b3e005c00e832700e23c82005c003002a0242001c01d0afe0bbc1db80050022006c00c8d9b1d8e009c01b803d1bea38d400582b707ce3f840018e930312034c04b80df00c61c84043400385de004400c8ec7003615fc12680031be9007e7f082610311006600d82570afe003c00f8587038a068400c803515860c9c7f086190421007e00d800f001a00742bf83b7000a04846c18e2101be025c0a3824d0e421bfc6e580f5011a26ec04380630765006e013803d003a007c010800d0035008600b801d08b2009c01b803d003e0a241af89810faa16ec1cb84c107a20f24010800d1b9500861db8005001a01140aa835b14e605ca00fc007076e001400b80111b363bfc71a845900160a244c0823d0faa0ff418286b50b7613041e88397005a3c1a00ec171002200740068e76803b02b47fa824d1bae385c01e87b91cf60c9c0fa8e870c8a3a2200bc0ad000e0044782800d02ea393a009ce370cae3c42004c00b0d69000e7f082610595000600280090002007c00880031dee03641408378800307bc0018db7000236c2004c003001236dc0578d82801300440f981b3049e) (ReplayFast.packedGroup 2 0x3c24003800300be00040078eff001a024478280a9000a366c0fb8149015a0b4c0a18f8f00de3c1c13483511d8e39dc22c823d00d20022007c00300be00040548f0903ee0294763800300be00040548f09000a366c78180ad049e01bc0dc82b71e0e15f400f400d8006017c05380a880030014001805f0002)) (q (ReplayFast.packedGroup 1 0x2a000c2270006017c0008f03000a3c3c0038eff0fb20bbc76340078002000c02f8f03000a3c3c73b80070006017c2de826f1e090016001805f0002) (ReplayFast.packedGroup 0 0xc02f8001049a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28804 : (runProg 6 (evenMask 217) (s28804,get4 s28804 0) p28804).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h35 h50 h51 h53 h57 h67 h74 h85 h99 h118 h121 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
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
  have u58 := (R u122 Z2946 122)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s28804 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3765,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1138,Z5147,Z1138,Z1138⟩,⟨(R Z2003 u35 35),Z6044,(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨Z2840,Z6993,Z2840,Z2840⟩⟩,⟨⟨(R u67 Z332 67),Z4047,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1374,Z5357,Z1374,Z1374⟩,⟨(R Z2215 u35 35),Z6296,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3141,(R (R (R Z7258 u35 35) u74 74) u99 99),Z3141,Z3141⟩⟩,⟨⟨Z633,Z4519,Z633,Z633⟩,⟨(R u32 Z1523 32),Z5557,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2363 48),Z6528,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3359,Z7593,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4843,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5776,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u113 Z2558 113),Z6738,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3553⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3823,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1194,Z5217,Z1194,Z1194⟩,⟨(R u48 Z2044 48),(R Z6104 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u122 (R Z2993 u121 121) 122),(R (R Z7059 u35 35) u99 99),(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z377,Z4151,Z377,Z377⟩,⟨Z1408,Z5394,Z1408,Z1408⟩,⟨(R u48 Z2253 48),Z6336,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3208 u118 118),Z7358,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z677,Z4615,Z677,Z677⟩,⟨Z1572,Z5624,Z1572,Z1572⟩,⟨(R u48 Z2405 48),(R (R Z6569 u35 35) u99 99),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3417,(R (R Z7701 u35 35) u99 99),Z3417,Z3417⟩⟩,⟨⟨Z967,Z4931,Z967,Z967⟩,⟨(R Z1843 u35 35),Z5815,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2667,Z6831,Z2667,Z2667⟩,Z3620⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3862,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1221 32),Z5264,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6152 u118 118),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3035,Z7129,Z3035,Z3035⟩⟩,⟨⟨Z512,Z4231,Z512,Z512⟩,⟨(R u96 Z1450 96),Z5459,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2295,Z6388,Z2295,Z2295⟩,⟨Z3261,Z7394,Z3261,Z3261⟩⟩,⟨⟨Z735,Z4719,Z735,Z735⟩,⟨(R u96 Z1605 96),Z5695,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2437 112),(R (R Z6598 u35 35) u99 99),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3454,(R (R Z7774 u35 35) u99 99),Z3454,Z3454⟩⟩,⟨⟨Z1017,Z5059,Z1017,Z1017⟩,⟨Z1900,Z5870,Z1900,Z1900⟩,⟨Z2748,Z6885,Z2748,Z2748⟩,Z3675⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3882,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1281,Z5304,Z1281,Z1281⟩,⟨Z2164,(R Z6230 u74 74),Z2164,Z2164⟩,⟨(R u122 Z3082 122),Z7154,(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨Z588,Z4355,Z588,Z588⟩,⟨Z1485,Z5524,Z1485,Z1485⟩,⟨Z2335,Z6428,Z2335,Z2335⟩,⟨Z3322,(R (R Z7492 u35 35) u99 99),Z3322,Z3322⟩⟩,⟨⟨Z773,Z4774,Z773,Z773⟩,⟨(R u96 Z1648 96),Z5733,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2481 112),Z6660,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3506,(R Z7808 u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u21 Z1044 21),Z5110,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1951,(R (R Z5994 u35 35) u99 99),Z1951,Z1951⟩,⟨Z2815,Z6928,Z2815,Z2815⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3773,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5167,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2018,Z6052,Z2018,Z2018⟩,⟨Z2866,(R (R (R Z7004 u35 35) u99 99) u118 118),Z2866,Z2866⟩⟩,⟨⟨(R u67 Z343 67),Z4067,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1383,Z5363,Z1383,Z1383⟩,⟨Z2228,Z6308,Z2228,Z2228⟩,⟨(R Z3152 u121 121),(R (R (R Z7264 u35 35) u74 74) u99 99),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R Z644 u9 9),Z4539,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1534 32),Z5564,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2377 112),(R (R Z6534 u35 35) u99 99),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3380,(R (R (R Z7600 u35 35) u99 99) u118 118),Z3380,Z3380⟩⟩,⟨⟨Z927,Z4865,Z927,Z927⟩,⟨Z1750,Z5784,Z1750,Z1750⟩,⟨(R u113 Z2612 113),(R (R (R Z6755 u35 35) u74 74) u99 99),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3828,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R Z1198 u85 85),Z5225,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2050 48),Z6114,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 (R Z2997 u121 121) 122),(R (R Z7073 u35 35) u99 99),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z400,Z4167,Z400,Z400⟩,⟨Z1412,Z5414,Z1412,Z1412⟩,⟨(R u48 Z2260 48),Z6350,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3225,(R (R Z7364 u35 35) u99 99),Z3225,Z3225⟩⟩,⟨⟨Z689,Z4635,Z689,Z689⟩,⟨(R u32 Z1576 32),Z5658,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2409 48),(R (R Z6573 u35 35) u99 99),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3424,Z7712,Z3424,Z3424⟩⟩,⟨⟨(R u67 Z972 67),Z4965,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨Z1860,Z5832,Z1860,Z1860⟩,⟨Z2673,Z6847,Z2673,Z2673⟩,Z3639⟩⟩,⟨⟨⟨Z249,Z3868,Z249,Z249⟩,⟨(R u96 Z1236 96),Z5269,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2130 u97 97) u121 121),Z6168,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3045,Z7135,Z3045,Z3045⟩⟩,⟨⟨Z531,Z4259,Z531,Z531⟩,⟨(R u96 Z1457 96),Z5480,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2311,Z6406,Z2311,Z2311⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7434,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z739,Z4737,Z739,Z739⟩,⟨Z1624,Z5704,Z1624,Z1624⟩,⟨(R u48 Z2461 48),Z6608,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3465,(R (R Z7778 u35 35) u99 99),Z3465,Z3465⟩⟩,⟨⟨Z1025,Z5068,Z1025,Z1025⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z5887 u74 74),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z2755 u50 50) u53 53),Z6891,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3684⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3979,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1307,Z5309,Z1307,Z1307⟩,⟨(R u122 Z2170 122),Z6252,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z3103,Z7161,Z3103,Z3103⟩⟩,⟨⟨(R Z613 u74 74),Z4375,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1508,Z5533,Z1508,Z1508⟩,⟨Z2340,Z6436,Z2340,Z2340⟩,⟨Z3326,(R (R Z7522 u35 35) u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4784,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1652 96),Z5744,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2485 112),(R Z6676 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3517⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5132,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1959,Z6002,Z1959,Z1959⟩,⟨Z2822,Z6946,Z2822,Z2822⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u99 99),Z3800,(R (R u67 Z139 67) u99 99),(R (R u67 Z139 67) u99 99)⟩,⟨(R u21 Z1149 21),Z5185,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2027,Z6074,Z2027,Z2027⟩,⟨(R Z2892 u118 118),(R Z7017 u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R Z350 u69 69),Z4119,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1400,Z5372,Z1400,Z1400⟩,⟨Z2238,Z6318,Z2238,Z2238⟩,⟨(R Z3157 u121 121),Z7319,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z660,Z4559,Z660,Z660⟩,⟨(R u96 Z1548 96),Z5577,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2387 112),Z6542,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3388,(R (R Z7688 u35 35) u99 99),Z3388,Z3388⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4877,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5788,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2628,Z6775,Z2628,Z2628⟩,Z3572⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3832,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1203 32),Z5247,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2065 112),(R (R Z6134 u35 35) u99 99),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3006,(R Z7090 u118 118),Z3006,Z3006⟩⟩,⟨⟨Z405,Z4183,Z405,Z405⟩,⟨(R u32 Z1426 32),Z5423,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2274 112),(R (R Z6367 u35 35) u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3235,(R (R Z7369 u35 35) u99 99),Z3235,Z3235⟩⟩,⟨⟨Z697,Z4659,Z697,Z697⟩,⟨(R u32 Z1581 32),Z5669,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2429 112),(R (R Z6578 u35 35) u99 99),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3434,(R (R (R Z7736 u35 35) u99 99) u118 118),Z3434,Z3434⟩⟩,⟨⟨Z991,Z5007,Z991,Z991⟩,⟨(R Z1868 u99 99),Z5837,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2677,(R (R (R Z6851 u35 35) u99 99) u118 118),Z2677,Z2677⟩,Z3656⟩⟩,⟨⟨⟨Z267,Z3874,Z267,Z267⟩,⟨(R u96 Z1244 96),Z5280,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z6182 u74 74),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R Z3049 u121 121),(R (R Z7139 u35 35) u99 99),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4311,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u21 Z1474 21),Z5499,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2315,(R (R Z6414 u35 35) u99 99),Z2315,Z2315⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7453 u35 35) u99 99),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z748,Z4754,Z748,Z748⟩,⟨(R u32 Z1633 32),Z5713,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2473 112),Z6624,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3491,(R (R Z7786 u35 35) u99 99),Z3491,Z3491⟩⟩,⟨⟨Z1030,Z5083,Z1030,Z1030⟩,⟨Z1924,Z5956,Z1924,Z1924⟩,⟨Z2787,Z6897,Z2787,Z2787⟩,Z3699⟩⟩,⟨⟨⟨Z309,Z4011,Z309,Z309⟩,⟨Z1335,Z5330,Z1335,Z1335⟩,⟨Z2189,Z6272,Z2189,Z2189⟩,⟨Z3115,(R (R (R Z7179 u35 35) u74 74) u99 99),Z3115,Z3115⟩⟩,⟨⟨Z618,Z4391,Z618,Z618⟩,⟨Z1515,Z5539,Z1515,Z1515⟩,⟨Z2344,Z6448,Z2344,Z2344⟩,⟨Z3333,(R (R (R Z7534 u35 35) u99 99) u118 118),Z3333,Z3333⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4802,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1656 96),Z5748,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2507 113),Z6696,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3524⟩,⟨⟨Z1095,Z5139,Z1095,Z1095⟩,⟨(R Z1974 u118 118),Z6014,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2831,Z6960,Z2831,Z2831⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨Z160,Z3817,Z160,Z160⟩,⟨Z1167,Z5205,Z1167,Z1167⟩,⟨(R u48 Z2035 48),Z6086,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u122 Z2988 122),(R Z7045 u74 74),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z366,Z4135,Z366,Z366⟩,⟨Z1404,Z5380,Z1404,Z1404⟩,⟨Z2242,Z6326,Z2242,Z2242⟩,⟨(R Z3180 u58 58),(R Z7348 u118 118),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4583,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1558 96),Z5583,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2401,Z6554,Z2401,Z2401⟩,⟨Z3395,(R (R Z7697 u35 35) u99 99),Z3395,Z3395⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4910,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1834,Z5807,Z1834,Z1834⟩,⟨Z2648,(R (R Z6797 u35 35) u99 99),Z2648,Z2648⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3858,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1215 32),Z5258,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2073 112),Z6142,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7120,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4199,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1440 96),Z5430,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2281 112),Z6376,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3255,Z7387,Z3255,Z3255⟩⟩,⟨⟨(R Z720 u74 74),Z4703,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1601 96),Z5683,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2433 112),(R (R Z6586 u35 35) u99 99),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3443,(R (R Z7769 u35 35) u99 99),Z3443,Z3443⟩⟩,⟨⟨Z1005,Z5046,Z1005,Z1005⟩,⟨(R Z1894 u53 53),Z5862,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u113 Z2718 113),Z6856,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3665⟩⟩,⟨⟨⟨Z287,Z3878,Z287,Z287⟩,⟨Z1255,Z5298,Z1255,Z1255⟩,⟨Z2145,(R (R (R Z6200 u35 35) u74 74) u99 99),Z2145,Z2145⟩,⟨Z3077,(R (R Z7144 u35 35) u99 99),Z3077,Z3077⟩⟩,⟨⟨Z557,Z4335,Z557,Z557⟩,⟨(R u21 Z1480 21),Z5505,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2328,Z6420,Z2328,Z2328⟩,⟨Z3318,(R (R Z7457 u35 35) u99 99),Z3318,Z3318⟩⟩,⟨⟨Z764,Z4763,Z764,Z764⟩,⟨(R u96 Z1644 96),Z5724,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2477 112),Z6640,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3500,(R (R Z7792 u35 35) u99 99),Z3500,Z3500⟩⟩,⟨⟨Z1038,Z5104,Z1038,Z1038⟩,⟨Z1937,Z5972,Z1937,Z1937⟩,⟨Z2807,Z6918,Z2807,Z2807⟩,Z3706⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4031,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u122 Z1348 122),Z5337,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2205,Z6280,Z2205,Z2205⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R (R Z7239 u35 35) u74 74) u99 99),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z626,Z4411,Z626,Z626⟩,⟨Z1519,Z5547,Z1519,Z1519⟩,⟨(R u48 Z2351 48),Z6510,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3341,(R Z7547 u118 118),Z3341,Z3341⟩⟩,⟨⟨Z883,Z4816,Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5764,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),Z6712,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3531⟩,⟨⟨(R u21 Z1105 21),Z5143,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1998 u35 35),Z6032,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2836,Z6982,Z2836,Z2836⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3767,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R Z1142 u85 85),Z5152,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2006,Z6046,Z2006,Z2006⟩,⟨Z2841,(R (R Z7001 u35 35) u99 99),Z2841,Z2841⟩⟩,⟨⟨(R u67 Z333 67),Z4051,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1375,Z5359,Z1375,Z1375⟩,⟨Z2218,Z6298,Z2218,Z2218⟩,⟨Z3145,(R (R (R Z7259 u35 35) u74 74) u99 99),Z3145,Z3145⟩⟩,⟨⟨Z634,Z4523,Z634,Z634⟩,⟨(R u32 Z1531 32),Z5558,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2364 48),Z6530,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3372,(R (R Z7597 u35 35) u99 99),Z3372,Z3372⟩⟩,⟨⟨Z920,Z4848,Z920,Z920⟩,⟨(R (R Z1736 u2 2) u50 50),Z5780,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u113 Z2602 113),(R (R Z6739 u35 35) u99 99),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3825,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R Z1195 u85 85),Z5221,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2045 48),Z6108,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u122 (R Z2994 u121 121) 122),Z7067,(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z378,Z4155,Z378,Z378⟩,⟨Z1409,Z5404,Z1409,Z1409⟩,⟨(R u48 Z2254 48),Z6344,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3211,Z7361,Z3211,Z3211⟩⟩,⟨⟨Z678,Z4619,Z678,Z678⟩,⟨(R u32 Z1573 32),Z5649,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2406 48),(R (R Z6570 u35 35) u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3418,(R (R Z7703 u35 35) u99 99),Z3418,Z3418⟩⟩,⟨⟨(R u67 Z968 67),Z4932,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1856,Z5816,Z1856,Z1856⟩,⟨Z2670,(R (R Z6839 u35 35) u99 99),Z2670,Z2670⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3863,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1229 96),Z5265,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6156,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3042,Z7131,Z3042,Z3042⟩⟩,⟨⟨Z518,Z4235,Z518,Z518⟩,⟨(R u96 Z1451 96),Z5460,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2302,Z6396,Z2302,Z2302⟩,⟨Z3262,Z7397,Z3262,Z3262⟩⟩,⟨⟨Z736,Z4731,Z736,Z736⟩,⟨(R u96 Z1606 96),Z5696,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2456 48),(R (R Z6600 u35 35) u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3455,(R (R Z7775 u35 35) u99 99),Z3455,Z3455⟩⟩,⟨⟨Z1018,Z5062,Z1018,Z1018⟩,⟨Z1905,Z5871,Z1905,Z1905⟩,⟨Z2749,Z6886,Z2749,Z2749⟩,Z3677⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3883,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5305,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u122 Z2165 122),Z6236,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u122 Z3092 122),Z7156,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z590,Z4359,Z590,Z590⟩,⟨(R u21 Z1486 21),Z5526,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2336,(R Z6430 u118 118),Z2336,Z2336⟩,⟨Z3323,(R Z7496 u118 118),Z3323,Z3323⟩⟩,⟨⟨Z774,Z4775,Z774,Z774⟩,⟨(R u96 Z1649 96),Z5738,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2482 112),Z6668,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3509,(R Z7818 u118 118),Z3509,Z3509⟩⟩,⟨⟨(R u21 Z1045 21),Z5116,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1954,(R (R Z5996 u35 35) u99 99),Z1954,Z1954⟩,⟨Z2817,Z6930,Z2817,Z2817⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3774,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5173,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2019,Z6062,Z2019,Z2019⟩,⟨(R Z2887 u118 118),(R (R Z7005 u35 35) u99 99),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R u67 Z344 67),Z4075,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1390,Z5368,Z1390,Z1390⟩,⟨Z2231,Z6310,Z2231,Z2231⟩,⟨(R Z3153 u121 121),(R Z7266 u74 74),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z647,Z4543,Z647,Z647⟩,⟨(R u32 Z1535 32),Z5565,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2378 112),(R (R Z6535 u35 35) u99 99),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3382,(R (R Z7601 u35 35) u99 99),Z3382,Z3382⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4868,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1755,Z5785,Z1755,Z1755⟩,⟨(R u113 Z2614 113),Z6769,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3561⟩⟩,⟨⟨⟨Z185,Z3829,Z185,Z185⟩,⟨Z1199,Z5230,Z1199,Z1199⟩,⟨(R u112 Z2058 112),Z6118,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 Z2998 122),Z7080,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z401,Z4171,Z401,Z401⟩,⟨(R u32 Z1419 32),Z5416,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2261 48),Z6352,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3228,(R (R (R Z7365 u35 35) u99 99) u118 118),Z3228,Z3228⟩⟩,⟨⟨Z692,Z4639,Z692,Z692⟩,⟨(R u32 Z1578 32),Z5659,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2410 48),(R (R Z6574 u35 35) u99 99),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3427,(R (R Z7733 u35 35) u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u67 Z979 67),Z4992,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R Z1865 u99 99),Z5833,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2674,(R (R Z6848 u35 35) u99 99),Z2674,Z2674⟩,Z3641⟩⟩,⟨⟨⟨Z261,Z3869,Z261,Z261⟩,⟨(R u96 Z1238 96),Z5272,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6172 u74 74),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R Z3046 u121 121),Z7136,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4275,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),Z5484,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2312,Z6408,Z2312,Z2312⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7435 u35 35) u99 99),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z740,Z4742,Z740,Z740⟩,⟨(R u32 Z1627 32),Z5706,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2466 48),(R Z6610 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3467,(R (R Z7780 u35 35) u99 99),Z3467,Z3467⟩⟩,⟨⟨Z1027,Z5071,Z1027,Z1027⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z5919 u35 35) u99 99),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z6892 u35 35) u99 99),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3686⟩⟩,⟨⟨⟨Z300,Z3983,Z300,Z300⟩,⟨Z1315,Z5312,Z1315,Z1315⟩,⟨(R u122 Z2176 122),(R (R Z6258 u35 35) u99 99),(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨Z3105,Z7162,Z3105,Z3105⟩⟩,⟨⟨(R Z614 u74 74),Z4379,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1511,Z5534,Z1511,Z1511⟩,⟨Z2341,Z6442,Z2341,Z2341⟩,⟨Z3327,(R (R Z7531 u35 35) u99 99),Z3327,Z3327⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4785,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1653 96),Z5745,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2487 112),(R Z6684 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3519⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5133,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1963,Z6004,Z1963,Z1963⟩,⟨Z2823,(R (R Z6950 u35 35) u99 99),Z2823,Z2823⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨Z141,Z3810,Z141,Z141⟩,⟨(R u21 Z1160 21),Z5186,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2028 u99 99),Z6076,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨(R u122 Z2984 122),Z7023,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z353,Z4123,Z353,Z353⟩,⟨Z1401,Z5374,Z1401,Z1401⟩,⟨(R Z2239 u99 99),Z6320,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3158,(R (R Z7323 u35 35) u99 99),Z3158,Z3158⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4567,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1549 96),Z5580,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2388 112),Z6544,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3392,Z7689,Z3392,Z3392⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4900,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5792,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2645,Z6777,Z2645,Z2645⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3852,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1206 32),Z5248,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2067 112),(R (R Z6136 u35 35) u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3009,Z7097,Z3009,Z3009⟩⟩,⟨⟨Z471,Z4187,Z471,Z471⟩,⟨(R u32 Z1430 32),Z5425,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2275 112),(R (R Z6368 u35 35) u99 99),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3236,Z7371,Z3236,Z3236⟩⟩,⟨⟨Z705,Z4671,Z705,Z705⟩,⟨(R u32 Z1582 32),Z5671,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2430 112),(R (R Z6580 u35 35) u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3436,(R (R Z7737 u35 35) u99 99),Z3436,Z3436⟩⟩,⟨⟨Z992,Z5028,Z992,Z992⟩,⟨(R Z1869 u99 99),Z5849,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2678,(R (R Z6852 u35 35) u99 99),Z2678,Z2678⟩,Z3658⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3875,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u96 Z1245 96),Z5284,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2136,(R Z6184 u74 74),Z2136,Z2136⟩,⟨(R Z3051 u121 121),(R (R (R Z7140 u35 35) u99 99) u118 118),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u67 Z543 67),Z4315,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨Z1476,Z5501,Z1476,Z1476⟩,⟨Z2316,(R (R Z6415 u35 35) u99 99),Z2316,Z2316⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7454 u35 35) u99 99),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z749,Z4757,Z749,Z749⟩,⟨(R u32 Z1636 32),Z5714,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2474 112),Z6628,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3495,(R (R (R Z7787 u35 35) u99 99) u118 118),Z3495,Z3495⟩⟩,⟨⟨Z1031,Z5088,Z1031,Z1031⟩,⟨Z1930,Z5960,Z1930,Z1930⟩,⟨Z2795,Z6899,Z2795,Z2795⟩,Z3701⟩⟩,⟨⟨⟨Z310,Z4015,Z310,Z310⟩,⟨(R u122 Z1337 122),Z5332,(R u122 Z1337 122),(R u122 Z1337 122)⟩,⟨Z2193,(R Z6274 u118 118),Z2193,Z2193⟩,⟨Z3121,(R Z7180 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z620,Z4399,Z620,Z620⟩,⟨(R Z1516 u85 85),Z5540,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2345,Z6496,Z2345,Z2345⟩,⟨Z3335,(R (R Z7535 u35 35) u99 99),Z3335,Z3335⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4805,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1657 96),Z5749,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2511 113),Z6698,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3525⟩,⟨⟨(R u21 Z1100 21),Z5140,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1976 u118 118),Z6016,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2833,Z6961,Z2833,Z2833⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨Z161,Z3820,Z161,Z161⟩,⟨Z1168,Z5208,Z1168,Z1168⟩,⟨(R u48 Z2038 48),Z6088,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u122 Z2989 122),(R Z7051 u74 74),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z372,Z4139,Z372,Z372⟩,⟨Z1405,Z5381,Z1405,Z1405⟩,⟨(R u48 Z2243 48),Z6328,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3181 u58 58),Z7349,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4587,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1559 96),Z5585,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2402 48),Z6564,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3397,(R (R Z7698 u35 35) u99 99),Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4912,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1839 u35 35),Z5809,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6809 u35 35) u99 99),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3859,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1216 32),Z5260,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2074 112),Z6144,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3031,Z7122,Z3031,Z3031⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4211,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1444 96),Z5448,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2285 112),Z6378,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3257,(R Z7390 u118 118),Z3257,Z3257⟩⟩,⟨⟨Z721,Z4707,Z721,Z721⟩,⟨(R u96 Z1602 96),Z5684,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2434 112),(R (R Z6588 u35 35) u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3446,(R (R Z7770 u35 35) u99 99),Z3446,Z3446⟩⟩,⟨⟨Z1014,Z5053,Z1014,Z1014⟩,⟨(R Z1896 u53 53),Z5864,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨(R u113 Z2719 113),Z6857,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3668⟩⟩,⟨⟨⟨Z288,Z3879,Z288,Z288⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5299,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2157 u58 58),(R Z6202 u74 74),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R Z3078 u58 58),(R Z7147 u118 118),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R u67 Z558 67),Z4339,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨Z1482,Z5508,Z1482,Z1482⟩,⟨Z2329,Z6422,Z2329,Z2329⟩,⟨Z3319,(R (R Z7459 u35 35) u99 99),Z3319,Z3319⟩⟩,⟨⟨Z770,Z4769,Z770,Z770⟩,⟨(R u96 Z1645 96),Z5727,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2478 112),Z6648,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3501,(R (R Z7793 u35 35) u99 99),Z3501,Z3501⟩⟩,⟨⟨Z1039,Z5106,Z1039,Z1039⟩,⟨Z1943,Z5978,Z1943,Z1943⟩,⟨(R (R Z2809 u51 51) u53 53),Z6922,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3708⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4035,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u122 Z1351 122),Z5338,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R Z2210 u35 35),Z6288,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3133,(R (R (R Z7248 u35 35) u74 74) u99 99),Z3133,Z3133⟩⟩,⟨⟨Z627,Z4415,Z627,Z627⟩,⟨(R u32 Z1520 32),Z5548,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2360 48),Z6512,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3351,(R (R Z7579 u35 35) u99 99),Z3351,Z3351⟩⟩,⟨⟨Z894,Z4817,Z894,Z894⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5765,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),Z6713,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3533⟩,⟨⟨Z1114,Z5144,Z1114,Z1114⟩,⟨(R Z2000 u35 35),(R Z6036 u74 74),(R Z2000 u35 35),(R Z2000 u35 35)⟩,⟨Z2837,(R (R Z6983 u35 35) u99 99),Z2837,Z2837⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3769,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5160,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2007,Z6048,Z2007,Z2007⟩,⟨Z2864,(R (R Z7002 u35 35) u99 99),Z2864,Z2864⟩⟩,⟨⟨Z334,Z4055,Z334,Z334⟩,⟨Z1376,Z5360,Z1376,Z1376⟩,⟨Z2219,Z6300,Z2219,Z2219⟩,⟨Z3147,(R (R (R (R Z7260 u35 35) u74 74) u99 99) u118 118),Z3147,Z3147⟩⟩,⟨⟨Z638,Z4531,Z638,Z638⟩,⟨(R u32 Z1532 32),Z5562,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2375 112),Z6532,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3375,(R (R Z7598 u35 35) u99 99),Z3375,Z3375⟩⟩,⟨⟨Z922,Z4854,Z922,Z922⟩,⟨(R (R Z1737 u2 2) u50 50),Z5781,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u113 Z2603 113),Z6741,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3826,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R Z1196 u85 85),Z5223,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2047 48),Z6110,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u122 (R Z2995 u121 121) 122),Z7068,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z379,Z4159,Z379,Z379⟩,⟨Z1410,Z5405,Z1410,Z1410⟩,⟨(R u48 Z2255 48),Z6346,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3222,(R (R Z7362 u35 35) u99 99),Z3222,Z3222⟩⟩,⟨⟨Z679,Z4627,Z679,Z679⟩,⟨(R u32 Z1574 32),Z5655,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2407 48),(R (R Z6571 u35 35) u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3420,(R (R Z7704 u35 35) u99 99),Z3420,Z3420⟩⟩,⟨⟨Z969,Z4942,Z969,Z969⟩,⟨Z1858,Z5825,Z1858,Z1858⟩,⟨Z2671,Z6840,Z2671,Z2671⟩,Z3633⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3864,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1232 96),Z5266,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6164,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3043,(R Z7132 u118 118),Z3043,Z3043⟩⟩,⟨⟨Z519,Z4239,Z519,Z519⟩,⟨(R u96 Z1452 96),Z5473,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2304,Z6398,Z2304,Z2304⟩,⟨Z3264,(R (R Z7402 u35 35) u99 99),Z3264,Z3264⟩⟩,⟨⟨Z737,Z4733,Z737,Z737⟩,⟨(R u96 Z1607 96),Z5697,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2457 48),Z6602,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3456,(R (R Z7776 u35 35) u99 99),Z3456,Z3456⟩⟩,⟨⟨Z1019,Z5064,Z1019,Z1019⟩,⟨Z1911,Z5872,Z1911,Z1911⟩,⟨Z2750,Z6887,Z2750,Z2750⟩,Z3680⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3885,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5306,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2167,Z6242,Z2167,Z2167⟩,⟨(R u122 Z3093 122),(R Z7158 u118 118),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z591,Z4363,Z591,Z591⟩,⟨Z1498,Z5529,Z1498,Z1498⟩,⟨Z2338,(R Z6432 u118 118),Z2338,Z2338⟩,⟨Z3324,Z7512,Z3324,Z3324⟩⟩,⟨⟨Z775,Z4778,Z775,Z775⟩,⟨(R u96 Z1650 96),Z5739,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2483 112),Z6670,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3510,(R Z7823 u118 118),Z3510,Z3510⟩⟩,⟨⟨(R u21 Z1050 21),Z5122,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1955,Z5998,Z1955,Z1955⟩,⟨Z2818,Z6933,Z2818,Z2818⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3793,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R Z1147 u118 118),Z5183,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z2024 u99 99),(R (R Z6066 u35 35) u99 99),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R Z2888 u118 118),(R (R Z7007 u35 35) u99 99),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R u67 Z345 67),Z4091,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1394,Z5369,Z1394,Z1394⟩,⟨(R Z2236 u99 99),(R (R Z6314 u35 35) u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z3154 u121 121),(R (R Z7311 u35 35) u99 99),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z648,Z4547,Z648,Z648⟩,⟨(R u96 Z1546 96),Z5574,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2385 112),(R (R Z6536 u35 35) u99 99),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3384,(R (R Z7603 u35 35) u99 99),Z3384,Z3384⟩⟩,⟨⟨(R Z931 u81 81),Z4870,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1759 u97 97),Z5786,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2616 113),(R (R Z6770 u35 35) u99 99),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3564⟩⟩,⟨⟨⟨Z186,Z3830,Z186,Z186⟩,⟨(R Z1200 u85 85),Z5233,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 Z2061 112),Z6120,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2999,Z7084,Z2999,Z2999⟩⟩,⟨⟨Z403,Z4175,Z403,Z403⟩,⟨(R u32 Z1424 32),Z5417,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2269 112),(R (R Z6365 u35 35) u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3233,(R (R Z7366 u35 35) u99 99),Z3233,Z3233⟩⟩,⟨⟨Z694,Z4643,Z694,Z694⟩,⟨(R u32 Z1579 32),Z5660,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2411 48),(R (R Z6575 u35 35) u99 99),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3428,(R (R Z7734 u35 35) u99 99),Z3428,Z3428⟩⟩,⟨⟨(R Z984 u81 81),Z5001,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1866 u99 99),Z5834,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2675,(R (R Z6849 u35 35) u99 99),Z2675,Z2675⟩,Z3652⟩⟩,⟨⟨⟨Z262,Z3870,Z262,Z262⟩,⟨(R u96 Z1241 96),Z5274,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z6174 u74 74),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R Z3047 u121 121),(R (R Z7137 u35 35) u99 99),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4299,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1466,Z5486,Z1466,Z1466⟩,⟨Z2313,Z6410,Z2313,Z2313⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7444 u35 35) u99 99),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z741,Z4745,Z741,Z741⟩,⟨(R u32 Z1628 32),Z5707,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2471 48),(R Z6612 u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3488,(R (R Z7781 u35 35) u99 99),Z3488,Z3488⟩⟩,⟨⟨Z1028,Z5072,Z1028,Z1028⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z5934 u118 118),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R (R Z2757 u50 50) u53 53),Z6895,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3688⟩⟩,⟨⟨⟨Z303,Z3991,Z303,Z303⟩,⟨(R Z1329 u58 58),Z5323,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R u122 Z2179 122),(R (R Z6260 u35 35) u99 99),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3108,Z7169,Z3108,Z3108⟩⟩,⟨⟨Z616,Z4383,Z616,Z616⟩,⟨(R Z1513 u85 85),Z5537,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2342,Z6444,Z2342,Z2342⟩,⟨Z3328,(R (R Z7532 u35 35) u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4796,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1654 96),Z5746,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R Z6686 u118 118),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3521⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5137,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1968,Z6008,Z1968,Z1968⟩,⟨Z2828,Z6951,Z2828,Z2828⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨Z158,Z3813,Z158,Z158⟩,⟨(R u21 Z1161 21),Z5189,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2030,Z6078,Z2030,Z2030⟩,⟨(R u122 Z2985 122),(R Z7043 u74 74),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z354,Z4127,Z354,Z354⟩,⟨Z1402,Z5376,Z1402,Z1402⟩,⟨(R Z2240 u99 99),Z6322,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3166,Z7324,Z3166,Z3166⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4575,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1556 96),Z5581,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2389 112),Z6548,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3393,(R Z7692 u118 118),Z3393,Z3393⟩⟩,⟨⟨Z936,Z4903,Z936,Z936⟩,⟨(R (R Z1763 u66 66) u97 97),Z5794,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2646,Z6778,Z2646,Z2646⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3854,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1209 32),Z5253,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2070 112),Z6138,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3018,(R (R Z7098 u35 35) u99 99),Z3018,Z3018⟩⟩,⟨⟨Z472,Z4191,Z472,Z472⟩,⟨(R u32 Z1431 32),Z5427,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2279 112),Z6370,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3248,Z7376,Z3248,Z3248⟩⟩,⟨⟨Z706,Z4679,Z706,Z706⟩,⟨(R u96 Z1599 96),Z5679,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2431 112),(R (R (R Z6582 u35 35) u99 99) u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3437,(R (R Z7739 u35 35) u99 99),Z3437,Z3437⟩⟩,⟨⟨Z993,Z5030,Z993,Z993⟩,⟨Z1870,Z5857,Z1870,Z1870⟩,⟨Z2679,(R (R Z6854 u35 35) u99 99),Z2679,Z2679⟩,Z3660⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3876,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1247 96),Z5287,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2140,(R Z6192 u74 74),Z2140,Z2140⟩,⟨Z3052,(R (R Z7141 u35 35) u99 99),Z3052,Z3052⟩⟩,⟨⟨(R u67 Z555 67),Z4327,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u21 Z1477 21),Z5502,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2319,(R (R Z6416 u35 35) u99 99),Z2319,Z2319⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7455 u35 35) u99 99),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z761,Z4760,Z761,Z761⟩,⟨(R u32 Z1642 32),Z5720,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2475 112),Z6632,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3496,(R (R (R Z7789 u35 35) u99 99) u118 118),Z3496,Z3496⟩⟩,⟨⟨Z1036,Z5091,Z1036,Z1036⟩,⟨Z1931,(R Z5964 u74 74),Z1931,Z1931⟩,⟨Z2796,Z6900,Z2796,Z2796⟩,Z3703⟩⟩,⟨⟨⟨Z315,Z4019,Z315,Z315⟩,⟨Z1338,Z5335,Z1338,Z1338⟩,⟨Z2201,(R Z6276 u118 118),Z2201,Z2201⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R (R Z7206 u35 35) u74 74) u99 99),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z621,Z4403,Z621,Z621⟩,⟨(R Z1517 u85 85),Z5541,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u48 Z2349 48),(R (R Z6498 u35 35) u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3337,(R (R Z7537 u35 35) u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4807,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1658 96),Z5751,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z6700,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,Z3527⟩,⟨⟨(R u21 Z1101 21),Z5141,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1977,Z6026,Z1977,Z1977⟩,⟨Z2834,(R (R Z6962 u35 35) u99 99),Z2834,Z2834⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3821,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1173,Z5211,Z1173,Z1173⟩,⟨(R u48 Z2039 48),Z6100,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u122 Z2991 122),Z7053,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z374,Z4143,Z374,Z374⟩,⟨Z1406,Z5389,Z1406,Z1406⟩,⟨(R u48 Z2247 48),(R Z6332 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3184 u58 58),(R (R Z7353 u35 35) u99 99),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z671,Z4603,Z671,Z671⟩,⟨(R u96 Z1560 96),Z5586,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2403 48),Z6566,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3399,(R (R Z7699 u35 35) u99 99),Z3399,Z3399⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4916,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1840 u35 35),Z5810,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6829,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3618⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3860,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1218 32),Z5262,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2076 112),Z6146,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3032,Z7127,Z3032,Z3032⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4215,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1445 96),Z5453,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2286 112),Z6380,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3258,(R Z7391 u118 118),Z3258,Z3258⟩⟩,⟨⟨(R Z723 u74 74),Z4711,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1603 96),Z5692,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2435 112),(R (R Z6594 u35 35) u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3447,(R (R (R Z7771 u35 35) u99 99) u118 118),Z3447,Z3447⟩⟩,⟨⟨Z1015,Z5056,Z1015,Z1015⟩,⟨(R Z1897 u53 53),Z5865,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u113 Z2724 113),(R Z6858 u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3670⟩⟩,⟨⟨⟨Z289,Z3880,Z289,Z289⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5302,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2159 u58 58),(R Z6212 u74 74),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u122 Z3080 122),Z7152,(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨(R Z561 u73 73),Z4347,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u21 Z1483 21),Z5521,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2330,Z6424,Z2330,Z2330⟩,⟨Z3320,(R (R Z7460 u35 35) u99 99),Z3320,Z3320⟩⟩,⟨⟨Z771,Z4770,Z771,Z771⟩,⟨(R u96 Z1646 96),Z5728,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2479 112),Z6652,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3503,(R (R Z7796 u35 35) u99 99),Z3503,Z3503⟩⟩,⟨⟨Z1040,Z5107,Z1040,Z1040⟩,⟨Z1946,Z5980,Z1946,Z1946⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6923 u35 35) u99 99),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3710⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4039,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R Z1354 u74 74),Z5339,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2211 u35 35),Z6290,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3134,(R Z7249 u74 74),Z3134,Z3134⟩⟩,⟨⟨Z628,Z4419,Z628,Z628⟩,⟨(R u32 Z1521 32),Z5550,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2361 48),(R Z6516 u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3352,(R Z7583 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4820,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1712,Z5767,Z1712,Z1712⟩,⟨(R u122 (R u113 Z2556 113) 122),(R (R Z6722 u35 35) u99 99),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,Z3536⟩,⟨⟨Z1121,Z5145,Z1121,Z1121⟩,⟨Z2001,Z6040,Z2001,Z2001⟩,⟨Z2838,(R Z6987 u118 118),Z2838,Z2838⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3771,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5164,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2017,Z6050,Z2017,Z2017⟩,⟨Z2865,(R (R Z7003 u35 35) u99 99),Z2865,Z2865⟩⟩,⟨⟨Z336,Z4063,Z336,Z336⟩,⟨Z1380,Z5362,Z1380,Z1380⟩,⟨Z2227,Z6306,Z2227,Z2227⟩,⟨Z3151,(R (R (R Z7261 u35 35) u74 74) u99 99),Z3151,Z3151⟩⟩,⟨⟨(R Z643 u9 9),Z4535,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1533 32),Z5563,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2376 112),(R (R Z6533 u35 35) u99 99),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3378,(R (R Z7599 u35 35) u99 99),Z3378,Z3378⟩⟩,⟨⟨Z924,Z4860,Z924,Z924⟩,⟨Z1749,Z5782,Z1749,Z1749⟩,⟨(R u113 Z2605 113),Z6746,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3827,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R Z1197 u85 85),Z5224,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2048 48),Z6112,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u122 (R Z2996 u121 121) 122),Z7071,(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z383,Z4163,Z383,Z383⟩,⟨Z1411,Z5413,Z1411,Z1411⟩,⟨(R u48 Z2259 48),Z6348,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3223,(R (R Z7363 u35 35) u99 99),Z3223,Z3223⟩⟩,⟨⟨Z680,Z4631,Z680,Z680⟩,⟨(R u32 Z1575 32),Z5657,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2408 48),(R (R Z6572 u35 35) u99 99),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3422,(R Z7707 u118 118),Z3422,Z3422⟩⟩,⟨⟨(R u67 Z970 67),Z4957,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1859,Z5827,Z1859,Z1859⟩,⟨Z2672,Z6844,Z2672,Z2672⟩,Z3635⟩⟩,⟨⟨⟨Z247,Z3866,Z247,Z247⟩,⟨(R u96 Z1235 96),Z5267,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2110,Z6166,Z2110,Z2110⟩,⟨Z3044,Z7133,Z3044,Z3044⟩⟩,⟨⟨Z522,Z4255,Z522,Z522⟩,⟨(R u96 Z1456 96),Z5476,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2305,Z6400,Z2305,Z2305⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7414 u35 35) u99 99),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z738,Z4736,Z738,Z738⟩,⟨(R u96 Z1608 96),Z5702,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2458 48),Z6606,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3460,(R (R (R Z7777 u35 35) u99 99) u118 118),Z3460,Z3460⟩⟩,⟨⟨Z1022,Z5065,Z1022,Z1022⟩,⟨(R Z1918 u97 97),Z5883,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2754,Z6890,Z2754,Z2754⟩,Z3683⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3886,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5308,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u122 Z2168 122),Z6244,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 Z3094 122),Z7159,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨(R Z612 u74 74),Z4367,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1504,Z5532,Z1504,Z1504⟩,⟨Z2339,Z6434,Z2339,Z2339⟩,⟨Z3325,(R (R Z7513 u35 35) u99 99),Z3325,Z3325⟩⟩,⟨⟨Z777,Z4779,Z777,Z777⟩,⟨(R u96 Z1651 96),Z5743,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2484 112),Z6672,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3512⟩,⟨⟨(R u21 Z1056 21),Z5127,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z1957,Z6000,Z1957,Z1957⟩,⟨Z2821,(R (R Z6937 u35 35) u99 99),Z2821,Z2821⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3794,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1148,Z5184,Z1148,Z1148⟩,⟨(R Z2025 u99 99),Z6070,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R Z2890 u118 118),(R (R Z7008 u35 35) u99 99),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z346,Z4107,Z346,Z346⟩,⟨Z1395,Z5370,Z1395,Z1395⟩,⟨(R Z2237 u99 99),(R (R Z6316 u35 35) u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R Z3156 u121 121),Z7312,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z654,Z4551,Z654,Z654⟩,⟨(R u96 Z1547 96),Z5576,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2386 112),Z6538,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3385,(R (R Z7604 u35 35) u99 99),Z3385,Z3385⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4875,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5787,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R Z2626 u99 99),Z6772,(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3566⟩⟩,⟨⟨⟨Z187,Z3831,Z187,Z187⟩,⟨Z1201,Z5242,Z1201,Z1201⟩,⟨(R u112 Z2064 112),Z6130,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3005,(R (R Z7086 u35 35) u99 99),Z3005,Z3005⟩⟩,⟨⟨Z404,Z4179,Z404,Z404⟩,⟨(R u32 Z1425 32),Z5422,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2273 112),(R (R Z6366 u35 35) u99 99),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3234,(R (R Z7368 u35 35) u99 99),Z3234,Z3234⟩⟩,⟨⟨Z695,Z4647,Z695,Z695⟩,⟨(R u32 Z1580 32),Z5668,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2428 112),(R (R Z6576 u35 35) u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3433,(R (R Z7735 u35 35) u99 99),Z3433,Z3433⟩⟩,⟨⟨Z989,Z5002,Z989,Z989⟩,⟨(R Z1867 u99 99),Z5836,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2676,(R (R Z6850 u35 35) u99 99),Z2676,Z2676⟩,Z3654⟩⟩,⟨⟨⟨Z263,Z3872,Z263,Z263⟩,⟨(R u96 Z1242 96),Z5277,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z6176 u74 74),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R Z3048 u121 121),(R (R Z7138 u35 35) u99 99),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4303,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1472,Z5487,Z1472,Z1472⟩,⟨Z2314,(R (R Z6413 u35 35) u99 99),Z2314,Z2314⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7452,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z746,Z4751,Z746,Z746⟩,⟨(R u32 Z1629 32),Z5712,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2472 112),Z6616,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3489,(R (R (R Z7782 u35 35) u99 99) u118 118),Z3489,Z3489⟩⟩,⟨⟨Z1029,Z5077,Z1029,Z1029⟩,⟨(R (R Z1923 u69 69) u97 97),Z5951,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6896 u118 118),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3697⟩⟩,⟨⟨⟨Z308,Z3995,Z308,Z308⟩,⟨(R Z1333 u58 58),Z5329,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R Z2184 u74 74),Z6270,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3109,Z7172,Z3109,Z3109⟩⟩,⟨⟨(R Z617 u74 74),Z4387,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R Z1514 u85 85),Z5538,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2343,Z6446,Z2343,Z2343⟩,⟨Z3331,(R (R Z7533 u35 35) u99 99),Z3331,Z3331⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4799,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1655 96),Z5747,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2506 113),(R Z6688 u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3522⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5138,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R Z1971 u118 118),(R Z6012 u118 118),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2830,Z6952,Z2830,Z2830⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨Z159,Z3816,Z159,Z159⟩,⟨(R u21 Z1164 21),Z5203,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2032 48),(R Z6084 u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u122 Z2987 122),(R (R (R Z7044 u35 35) u74 74) u99 99),(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨Z360,Z4131,Z360,Z360⟩,⟨Z1403,Z5378,Z1403,Z1403⟩,⟨(R Z2241 u99 99),Z6324,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3167,(R (R Z7344 u35 35) u99 99),Z3167,Z3167⟩⟩,⟨⟨(R Z668 u69 69),Z4579,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1557 96),Z5582,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2390 112),(R Z6550 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3394,Z7696,Z3394,Z3394⟩⟩,⟨⟨Z941,Z4906,Z941,Z941⟩,⟨Z1818,Z5806,Z1818,Z1818⟩,⟨Z2647,(R (R Z6784 u35 35) u99 99),Z2647,Z2647⟩,Z3615⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3855,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1210 32),Z5257,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2071 112),Z6140,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7119 u35 35) u99 99),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z475,Z4195,Z475,Z475⟩,⟨(R u32 Z1432 32),Z5429,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2280 112),Z6372,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3254,Z7386,Z3254,Z3254⟩⟩,⟨⟨(R Z719 u74 74),Z4695,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1600 96),Z5681,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z6584 u35 35) u99 99) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3439,(R (R Z7740 u35 35) u99 99),Z3439,Z3439⟩⟩,⟨⟨Z999,Z5043,Z999,Z999⟩,⟨Z1871,Z5859,Z1871,Z1871⟩,⟨Z2680,(R (R Z6855 u35 35) u99 99),Z2680,Z2680⟩,Z3663⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3877,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1254,Z5293,Z1254,Z1254⟩,⟨Z2143,(R (R (R Z6198 u35 35) u74 74) u99 99),Z2143,Z2143⟩,⟨(R Z3075 u58 58),(R (R Z7143 u35 35) u99 99),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R u67 Z556 67),Z4331,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨Z1479,Z5504,Z1479,Z1479⟩,⟨Z2326,Z6418,Z2326,Z2326⟩,⟨Z3317,(R (R (R Z7456 u35 35) u99 99) u118 118),Z3317,Z3317⟩⟩,⟨⟨Z763,Z4762,Z763,Z763⟩,⟨(R u96 Z1643 96),Z5721,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2476 112),(R Z6636 u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3498,(R (R (R Z7790 u35 35) u99 99) u118 118),Z3498,Z3498⟩⟩,⟨⟨Z1037,Z5097,Z1037,Z1037⟩,⟨Z1934,Z5970,Z1934,Z1934⟩,⟨Z2797,(R (R (R Z6908 u35 35) u74 74) u99 99),Z2797,Z2797⟩,Z3704⟩⟩,⟨⟨⟨Z320,Z4027,Z320,Z320⟩,⟨(R u122 Z1342 122),Z5336,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨Z2202,Z6278,Z2202,Z2202⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R (R Z7218 u35 35) u74 74) u99 99),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z622,Z4407,Z622,Z622⟩,⟨(R Z1518 u85 85),Z5543,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u48 Z2350 48),Z6504,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3339,(R (R Z7538 u35 35) u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4814,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5760,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6710,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,Z3528⟩,⟨⟨(R u21 Z1102 21),Z5142,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1993,Z6030,Z1993,Z1993⟩,⟨Z2835,(R Z6966 u118 118),Z2835,Z2835⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3822,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1184,Z5213,Z1184,Z1184⟩,⟨(R u48 Z2041 48),(R Z6102 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u122 Z2992 122),Z7058,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z375,Z4147,Z375,Z375⟩,⟨Z1407,Z5393,Z1407,Z1407⟩,⟨(R u48 Z2249 48),Z6334,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u122 Z3190 122),Z7354,(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨Z676,Z4607,Z676,Z676⟩,⟨(R u96 Z1561 96),Z5603,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2404 48),Z6568,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3412,(R (R (R Z7700 u35 35) u99 99) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4926,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1842 u35 35),Z5813,(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨Z2664,(R (R Z6830 u35 35) u99 99),Z2664,Z2664⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3861,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1219 32),Z5263,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2083,Z6148,Z2083,Z2083⟩,⟨Z3033,(R (R Z7128 u35 35) u99 99),Z3033,Z3033⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4223,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1446 96),Z5455,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2287 112),(R Z6384 u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3260,Z7393,Z3260,Z3260⟩⟩,⟨⟨Z724,Z4715,Z724,Z724⟩,⟨(R u96 Z1604 96),Z5694,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2436 112),(R (R Z6596 u35 35) u99 99),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3452,(R (R Z7772 u35 35) u99 99),Z3452,Z3452⟩⟩,⟨⟨Z1016,Z5058,Z1016,Z1016⟩,⟨Z1899,Z5869,Z1899,Z1899⟩,⟨(R (R Z2731 u85 85) u118 118),Z6859,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3672⟩⟩,⟨⟨⟨Z293,Z3881,Z293,Z293⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5303,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2162 u58 58),(R (R Z6216 u74 74) u118 118),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u122 Z3081 122),(R Z7153 u118 118),(R u122 Z3081 122),(R u122 Z3081 122)⟩⟩,⟨⟨Z567,Z4351,Z567,Z567⟩,⟨(R u21 Z1484 21),Z5522,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2332,Z6426,Z2332,Z2332⟩,⟨Z3321,(R Z7469 u118 118),Z3321,Z3321⟩⟩,⟨⟨Z772,Z4773,Z772,Z772⟩,⟨(R u96 Z1647 96),Z5731,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2480 112),(R Z6656 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3505,Z7797,Z3505,Z3505⟩⟩,⟨⟨Z1041,Z5109,Z1041,Z1041⟩,⟨Z1950,Z5990,Z1950,Z1950⟩,⟨(R (R Z2813 u51 51) u53 53),Z6926,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3712⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4043,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1360,Z5353,Z1360,Z1360⟩,⟨Z2212,Z6292,Z2212,Z2212⟩,⟨Z3139,(R (R (R Z7257 u35 35) u74 74) u99 99),Z3139,Z3139⟩⟩,⟨⟨Z632,Z4471,Z632,Z632⟩,⟨(R u32 Z1522 32),Z5555,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2362 48),Z6520,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3357,(R (R Z7588 u35 35) u99 99),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4839,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1734 u2 2),Z5775,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6733,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,Z3542⟩,⟨⟨Z1133,Z5146,Z1133,Z1133⟩,⟨(R Z2002 u35 35),Z6042,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2839,(R (R Z6992 u35 35) u99 99),Z2839,Z2839⟩,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28804 ok28804)
