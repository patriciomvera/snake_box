import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s23354 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123156980039726) (lf 57349) (lf 57349)) (node (lf 26940786647049) (lf 9372081021903331885156) (lf 26940786647049) (lf 26940786647049)) (node (lf 972895731106496662) (lf 114361021104176) (lf 972895731106496662) (lf 972895731106496662)) (lf 16712114389)) (node (node (lf 11544002701) (lf 7084261378811794538524) (lf 11544002701) (lf 11544002701)) (node (lf 61026049810447) (lf 87970325725196) (lf 61026049810447) (lf 61026049810447)) (node (lf 1144037465621446814) (lf 130857722298476) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70927023611969)) (node (node (lf 1269787) (lf 9298167905236374257692) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 90169885884436) (lf 16711622809) (lf 16711622809)) (lf 131407143297191) (lf 3178801)) (node (node (lf 1318945) (lf 9150620980841263448104) (lf 1318945) (lf 1318945)) (node (lf 128107132035271) (lf 127554087092256) (lf 128107132035271) (lf 128107132035271)) (lf 1648379043718676526) (lf 3416479))) (node (node (node (lf 2483101701) (lf 125357748158536) (lf 2483101701) (lf 2483101701)) (node (lf 128104984289417) (lf 84671522357256) (lf 128104984289417) (lf 128104984289417)) (node (lf 66526426865689) (lf 1622086) (lf 66526426865689) (lf 66526426865689)) (lf 141303956185305)) (node (node (lf 1220629) (lf 9150341751067296202780) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 127552744914956) (lf 1450033) (lf 1450033)) (node (lf 53332287299617) (lf 8560289170271767347292) (lf 53332287299617) (lf 53332287299617)) (lf 141303956250817)) (node (node (lf 18143888236565) (lf 7822176178857304195102) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575599) (lf 127553281785876) (lf 12953575599) (lf 12953575599)) (lf 57731273269289) (lf 3178833)) (node (node (lf 1008911880453079196) (lf 8486529189186280128556) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 663565) (lf 93469494558756) (lf 663565) (lf 663565)) (lf 62129722695761) (lf 92369446043676))) (node (node (node (lf 10134560903) (lf 138553498501216) (lf 10134560903) (lf 10134560903)) (node (lf 95669055742114) (lf 118756383326216) (lf 95669055742114) (lf 95669055742114)) (node (lf 136903762026649) (lf 118760544075846) (lf 136903762026649) (lf 136903762026649)) (lf 114852675792889672658419804)) (node (node (lf 10671562903) (lf 8264925057125391384604) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607913) (lf 81373390077966) (lf 132504104607913) (lf 132504104607913)) (lf 141302345441489) (lf 3326217)) (node (node (lf 121506572230797) (lf 7379472340983537303592) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197695665) (lf 90170288537626) (lf 141300197695665) (lf 141300197695665)) (lf 128108608430249) (lf 3293535)) (node (node (lf 88255274378863047984037892) (lf 9150548940839411433544) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 62128917192777) (lf 127554355527716) (lf 62128917192777) (lf 62128917192777)) (lf 141303419347177) (lf 102265185058846))) (node (node (node (lf 110511187370119) (lf 8264898033328603856920) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318390292645) (lf 7969930263337716285448) (lf 97318390292645) (lf 97318390292645)) (node (lf 139103053717661) (lf 127557845188696) (lf 139103053717661) (lf 139103053717661)) (lf 14093889002893577273406)) (node (node (lf 119307280507017) (lf 8855337961075482624028) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564839) (lf 127552879132686) (lf 1564839) (lf 1564839)) (lf 13134604257418583777378) (lf 3326235)) (node (node (lf 52228882915351) (lf 8265096200508301541416) (lf 52228882915351) (lf 52228882915351)) (node (lf 127008023060679) (lf 122056126218266) (lf 127008023060679) (lf 127008023060679)) (lf 13429788193594314358828) (lf 3285391)) (node (node (lf 8412526040113757855876) (lf 9150593984532266614870) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12544308438262711230484) (lf 108863060230186) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 2056437) (lf 126455112319016)))) (node (node (node (node (lf 286727) (lf 138550143057966) (lf 286727) (lf 286727)) (node (lf 89464347826477860678582308) (lf 9372063014101892137072) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 53332287348821) (lf 127555160834096) (lf 53332287348821) (lf 53332287348821)) (lf 16980549813)) (node (node (lf 148437156880390) (lf 8412426952121298173980) (lf 148437156880390) (lf 148437156880390)) (node (lf 105015240155307) (lf 9445453618654073847820) (lf 105015240155307) (lf 105015240155307)) (node (lf 53332690051105) (lf 8560262136579375169606) (lf 53332690051105) (lf 53332690051105)) (lf 70926889525345)) (node (node (lf 1270046982769180699) (lf 9150611967044938924060) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 11585104751532957843482) (lf 96766955749396) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1071984270166769830) (lf 3473719)) (node (node (lf 10625756967207516225564) (lf 9372026945722454507560) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 128107668971721) (lf 114359947362336) (lf 128107668971721) (lf 128107668971721)) (lf 1144046262788341934) (lf 3383707))) (node (node (node (lf 9463472261) (lf 139651399532616) (lf 9463472261) (lf 9463472261)) (node (lf 8560118005452542083208) (lf 87970057289736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 66526426767385) (lf 1818718) (lf 66526426767385) (lf 66526426767385)) (lf 1121530463204868280)) (node (node (lf 99516071190675) (lf 7379472334386467536924) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124826914795126824) (lf 120955675049996) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 123710025212121) (lf 9482770506747171569856)) (node (node (lf 51129237069845) (lf 9371720695450234617886) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819325087) (lf 8117459186528457113620) (lf 12819325087) (lf 12819325087)) (lf 66527500738633) (lf 3293521)) (node (node (lf 2885984291) (lf 9372026947921477763116) (lf 2885984291) (lf 2885984291)) (node (lf 1712327) (lf 7305703376888051138596) (lf 1712327) (lf 1712327)) (lf 62129454063665) (lf 109961632350236))) (node (node (node (lf 11208351879) (lf 136354743648356) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 108860778528776) (lf 1417261) (lf 1417261)) (node (lf 9150593986187843240136) (lf 129755660517446) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 141304224768221)) (node (node (lf 10671546503) (lf 9297942725255005323292) (lf 10671546503) (lf 10671546503)) (node (lf 1080969475564863656) (lf 8707556835206096961550) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 9445746397716005126304) (lf 3162383)) (node (node (lf 121506572181645) (lf 8486285992607378423848) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231119024) (lf 7305676349792728727578) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 128108474212521) (lf 3490145)) (node (node (lf 125906229436579) (lf 8855464086054305038408) (lf 125906229436579) (lf 125906229436579)) (node (lf 16175079633) (lf 7969885242734605287460) (lf 16175079633) (lf 16175079633)) (lf 141303419347121) (lf 123155906297886))) (node (node (node (lf 756688309476966532) (lf 8265042148516679974936) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130303739125925) (lf 9445732839631948070920) (lf 130303739125925) (lf 130303739125925)) (node (lf 138553297895580) (lf 122060555403356) (lf 138553297895580) (lf 138553297895580)) (lf 1153061709118554334)) (node (node (lf 101715094446217) (lf 8265096193911231774748) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543157) (lf 8707754993589701623822) (lf 4362543157) (lf 4362543157)) (lf 130307497681061) (lf 3277089)) (node (node (lf 105014166282395) (lf 8265105207707556298792) (lf 105014166282395) (lf 105014166282395)) (node (lf 1646665) (lf 140747824168986) (lf 1646665) (lf 1646665)) (lf 139104127590573) (lf 3482023)) (node (node (lf 6912598055) (lf 8855464099248444571744) (lf 6912598055) (lf 6912598055)) (node (lf 134705007239381) (lf 122057199960106) (lf 134705007239381) (lf 134705007239381)) (lf 2056403) (lf 139649252048936)))) (node (node (node (node (lf 1335429) (lf 126456320278586) (lf 1335429) (lf 1335429)) (node (lf 128104984289447) (lf 7305541231908302716936) (lf 128104984289447) (lf 128104984289447)) (node (lf 66526963769431) (lf 7969885249331675054128) (lf 66526963769431) (lf 66526963769431)) (lf 2039929)) (node (node (lf 95668115988614) (lf 6346436651858344083484) (lf 95668115988614) (lf 95668115988614)) (node (lf 131403519221927) (lf 93467883945996) (lf 131403519221927) (lf 131403519221927)) (node (lf 70925010329681) (lf 8191345275000580702288) (lf 70925010329681) (lf 70925010329681)) (lf 141304358969585)) (node (node (lf 102814874558611) (lf 9150620974244193681436) (lf 102814874558611) (lf 102814874558611)) (node (lf 137451705688218) (lf 8560081965106489327636) (lf 137451705688218) (lf 137451705688218)) (lf 66527500755045) (lf 3522881)) (node (node (lf 123705863954585) (lf 8412616112101741101100) (lf 123705863954585) (lf 123705863954585)) (node (lf 1044953874766045382) (lf 127554087092256) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 62129856946225) (lf 3506559))) (node (node (node (lf 11074117765) (lf 123159664394326) (lf 11074117765) (lf 11074117765)) (node (lf 32438747504683) (lf 8191093033839028895752) (lf 32438747504683) (lf 32438747504683)) (node (lf 123709622509769) (lf 2097280) (lf 123709622509769) (lf 123709622509769)) (lf 8389615675)) (node (node (lf 117110136316053) (lf 8855211860285916020764) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318524526761) (lf 130851279847436) (lf 97318524526761) (lf 97318524526761)) (lf 141302345490649) (lf 3195139)) (node (node (lf 51129505521677) (lf 8855301933377975222302) (lf 51129505521677) (lf 51129505521677)) (node (lf 17114325151) (lf 8560226080294565445652) (lf 17114325151) (lf 17114325151)) (lf 66528037642281) (lf 3359063)) (node (node (lf 15235063971) (lf 8265096203806836424750) (lf 15235063971) (lf 15235063971)) (node (lf 1827015) (lf 120957285662756) (lf 1827015) (lf 1827015)) (lf 141303419363565) (lf 125354795368476))) (node (node (node (lf 1122313) (lf 136354877866086) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 122054918258696) (lf 24741897609229) (lf 24741897609229)) (node (lf 9150593986187708924056) (lf 120960238452816) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 1153060609606975724)) (node (node (lf 18143619751945) (lf 8412553052910864777244) (lf 18143619751945) (lf 18143619751945)) (node (lf 134152768102564) (lf 8560054940210190172174) (lf 134152768102564) (lf 134152768102564)) (lf 6913040483) (lf 3293455)) (node (node (lf 990878240020267148) (lf 8265042157312772997160) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 118757591285786) (lf 1630279) (lf 1630279)) (lf 8855486620552901755048) (lf 3359079)) (node (node (lf 125906229469349) (lf 9150666034429723279432) (lf 125906229469349) (lf 125906229469349)) (node (lf 14430150867) (lf 8781623046772594769956) (lf 14430150867) (lf 14430150867)) (lf 132506789224625) (lf 138549069316126))) (node (node (node (lf 900812294652502150) (lf 8265096191712208519192) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 130304007577741) (lf 78074720927756) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332690001951) (lf 140752253354076) (lf 53332690001951) (lf 53332690001951)) (lf 1148555359906676926)) (node (node (lf 119309428072601) (lf 9298113862040845713436) (lf 119309428072601) (lf 119309428072601)) (node (lf 12416622761) (lf 8781695092272004923406) (lf 12416622761) (lf 12416622761)) (lf 134706081079461) (lf 3309861)) (node (node (lf 87421577519247) (lf 8412724196293774934056) (lf 87421577519247) (lf 87421577519247)) (node (lf 57730333745223) (lf 8117540254620284813338) (lf 57730333745223) (lf 57730333745223)) (lf 138554371768492) (lf 3424633)) (node (node (lf 15503532199) (lf 8855473108646722584676) (lf 15503532199) (lf 15503532199)) (node (lf 1098997070630109332) (lf 140748897910826) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 8389599349) (lf 131952938975276)))) (node (node (node (node (lf 89070240841860) (lf 139650460008506) (lf 89070240841860) (lf 89070240841860)) (node (lf 101716168319113) (lf 78074452492296) (lf 101716168319113) (lf 101716168319113)) (node (lf 66526426882073) (lf 8191327243009885143088) (lf 66526426882073) (lf 66526426882073)) (lf 13872528070710125068344)) (node (node (lf 10403094675) (lf 8264898035527627112476) (lf 10403094675) (lf 10403094675)) (node (lf 8781442908838841073806) (lf 1146892) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53332555800609) (lf 9445723876413158424664) (lf 53332555800609) (lf 53332555800609)) (lf 141304224751841)) (node (node (lf 102265185861787) (lf 9298275991627431346204) (lf 102265185861787) (lf 102265185861787)) (node (lf 4228341791) (lf 114359142055956) (lf 4228341791) (lf 4228341791)) (lf 62129454243913) (lf 3227975)) (node (node (lf 123708011454617) (lf 8265105209906579554348) (lf 123708011454617) (lf 123708011454617)) (node (lf 8560262142083443769480) (lf 8707836068278599090208) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 70926084202577) (lf 116558433779736))) (node (node (node (lf 4764803079) (lf 125359358771296) (lf 4764803079) (lf 4764803079)) (node (lf 102816082665643) (lf 96766150443016) (lf 102816082665643) (lf 102816082665643)) (node (lf 123709622493385) (lf 130856380121176) (lf 123709622493385) (lf 123709622493385)) (lf 17114816699)) (node (node (lf 7822230218758660702340) (lf 6862972507520915324956) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132504104607919) (lf 8560262104693537964044) (lf 132504104607919) (lf 132504104607919)) (lf 123709890961569) (lf 3178761)) (node (node (lf 88521223397517) (lf 8855446048566051340318) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691323553) (lf 8560289130689348747284) (lf 106115691323553) (lf 106115691323553)) (lf 108807751488355205353373736) (lf 3277145)) (node (node (lf 1351717) (lf 9150539925943575281722) (lf 1351717) (lf 1351717)) (node (lf 1826959) (lf 114360215797796) (lf 1826959) (lf 1826959)) (lf 132507192074449) (lf 138548935098396))) (node (node (node (lf 79791760605869319544422404) (lf 139654083887216) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926672416805) (lf 140746616209416) (lf 59926672416805) (lf 59926672416805)) (node (lf 68725987057693) (lf 130855843250256) (lf 68725987057693) (lf 68725987057693)) (lf 1153060609204256988)) (node (node (lf 48930482233353) (lf 9371783744745506291740) (lf 48930482233353) (lf 48930482233353)) (node (lf 1396149973103722518) (lf 114358739402766) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 15504007331) (lf 3162395)) (node (node (lf 52229017165851) (lf 9150485872852442087464) (lf 52229017165851) (lf 52229017165851)) (node (lf 1468220762355195910) (lf 130852219371546) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 1941613) (lf 3195245)) (node (node (lf 6641602578041397330052) (lf 8265105231896812109908) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1744981) (lf 118758665027626) (lf 1744981) (lf 1744981)) (lf 8892402629997261095088) (lf 105564391079976))) (node (node (node (lf 1206988891270258692) (lf 9150593950447406153752) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1433647) (lf 84671790792716) (lf 1433647) (lf 1433647)) (node (lf 1576312652513853470) (lf 140752387571806) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 70927023841377)) (node (node (lf 7969822190145161576596) (lf 9371909845535072895004) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953526425) (lf 87970862596116) (lf 12953526425) (lf 12953526425)) (lf 1099008067021611172) (lf 3195179)) (node (node (lf 8191210140627843104918) (lf 8486529186987256873000) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 48933703852041) (lf 7969786161343779700768) (lf 48933703852041) (lf 48933703852041)) (lf 62129856897071) (lf 3187075)) (node (node (lf 15503581351) (lf 9150666049822886068324) (lf 15503581351) (lf 15503581351)) (node (lf 52232775721031) (lf 8781623050071129653290) (lf 52232775721031) (lf 52232775721031)) (lf 8389566549) (lf 102266258800686))))) (node (node (node (node (node (lf 155653) (lf 126455514972206) (lf 155653) (lf 155653)) (node (lf 57727649128485) (lf 9150666050922397696102) (lf 57727649128485) (lf 57727649128485)) (node (lf 999917878962077846) (lf 118759067680816) (lf 999917878962077846) (lf 999917878962077846)) (lf 16712114357)) (node (node (lf 94568470126724) (lf 7822131141761518780444) (lf 94568470126724) (lf 94568470126724)) (node (lf 61026049777679) (lf 87970325725196) (lf 61026049777679) (lf 61026049777679)) (node (lf 1843297) (lf 140753327095916) (lf 1843297) (lf 1843297)) (lf 70926889590897)) (node (node (lf 32437673631771) (lf 9371954881531346681884) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 8191093040436098662420) (lf 1531963) (lf 1531963)) (lf 1071984270166999238) (lf 3211569)) (node (node (lf 53328528793629) (lf 9298194933431208296488) (lf 53328528793629) (lf 53328528793629)) (node (lf 114912455614601) (lf 129753110380576) (lf 114912455614601) (lf 114912455614601)) (lf 1648386740367253550) (lf 3441021))) (node (node (node (lf 1409392645) (lf 126457259802696) (lf 1409392645) (lf 1409392645)) (node (lf 6789194545579406164104) (lf 8191047997842755108872) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 66526963769417) (lf 1704016) (lf 66526963769417) (lf 66526963769417)) (lf 1153058410180968664)) (node (node (lf 15944596496403) (lf 9297915703657241051164) (lf 15944596496403) (lf 15944596496403)) (node (lf 26941189365801) (lf 108861046964236) (lf 26941189365801) (lf 26941189365801)) (node (lf 70925010214945) (lf 8781695135152958406748) (lf 70925010214945) (lf 70925010214945)) (lf 141303956119745)) (node (node (lf 18143888236557) (lf 8264898036627138740254) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575583) (lf 129752305074196) (lf 12953575583) (lf 12953575583)) (lf 66528037642341) (lf 3211601)) (node (node (lf 1008911880453079192) (lf 9150611975841031946284) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 893021) (lf 93469494558756) (lf 893021) (lf 893021)) (lf 70926084186193) (lf 94568469331996))) (node (node (node (lf 11208302727) (lf 139653010145376) (lf 11208302727) (lf 11208302727)) (node (lf 102266259734699) (lf 120955406614536) (lf 102266259734699) (lf 102266259734699)) (node (lf 123709622395033) (lf 120959567364166) (lf 123709622395033) (lf 123709622395033)) (lf 14020102025499227619436)) (node (node (lf 14429659287) (lf 8412499009715336232988) (lf 14429659287) (lf 14429659287)) (node (lf 1080961229026328744) (lf 8707529813608332689422) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 123709622460577) (lf 3178765)) (node (node (lf 88521223348365) (lf 8264916056523206393896) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197695649) (lf 90170288537626) (lf 141300197695649) (lf 141300197695649)) (lf 136905372803301) (lf 3318163)) (node (node (lf 88255274414891845003001860) (lf 8412724213885960978504) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1513271053890756680) (lf 129753378816036) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 132507057856721) (lf 105563719991326))) (node (node (node (lf 92919001325701) (lf 8412471985918548705304) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318390292621) (lf 8560226073697495678984) (lf 97318390292621) (lf 97318390292621)) (node (lf 138553499295956) (lf 129756868477016) (lf 138553499295956) (lf 138553499295956)) (lf 14093889002892771967038)) (node (node (lf 88520954912905) (lf 9150485866255372320796) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564823) (lf 129751902421006) (lf 1564823) (lf 1564823)) (lf 107598678076773038304280612) (lf 3522845)) (node (node (lf 34636696870927) (lf 8412670153098246389800) (lf 34636696870927) (lf 34636696870927)) (node (lf 127007083520135) (lf 127553684439066) (lf 127007083520135) (lf 127007083520135)) (lf 139104396091621) (lf 3309935)) (node (node (lf 1368103) (lf 9371954913417183887446) (lf 1368103) (lf 1368103)) (node (lf 121510599237843) (lf 114360618450986) (lf 121510599237843) (lf 121510599237843)) (lf 2007267) (lf 131952670539816)))) (node (node (node (node (lf 1161947396767268868) (lf 139649654702126) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 97318121824421) (lf 9372081028500401651824) (lf 97318121824421) (lf 97318121824421)) (node (lf 66526426882133) (lf 129754184122416) (lf 66526426882133) (lf 66526426882133)) (lf 16443547861)) (node (node (lf 148437157003279) (lf 9150296715071022415900) (lf 148437157003279) (lf 148437157003279)) (node (lf 97318524510351) (lf 90169349013516) (lf 97318524510351) (lf 97318524510351)) (node (lf 53332690018385) (lf 8191345269503022563398) (lf 53332690018385) (lf 53332690018385)) (lf 70926621089889)) (node (node (lf 1270046982769172498) (lf 9298185919634883772444) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 105015911211163) (lf 7305703368091958116372) (lf 105015911211163) (lf 105015911211163)) (lf 1071983720075411622) (lf 3359035)) (node (node (lf 10625756967207516225560) (lf 9298275998224501112872) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 119311039013001) (lf 118757993938976) (lf 119311039013001) (lf 119311039013001)) (lf 1974385) (lf 3408255))) (node (node (node (lf 10000343173) (lf 123159530176596) (lf 10000343173) (lf 10000343173)) (node (lf 8560118009301034123400) (lf 90169080578056) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 103972048106303450790821912) (lf 1900648) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 1153058409375531192)) (node (node (lf 99516339626131) (lf 7822194192156302082076) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124835161333678124) (lf 122055186694156) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 141302345490653) (lf 9482770504547611443392)) (node (node (lf 51129237069837) (lf 7822203200455068467230) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325179) (lf 8191246162823429537812) (lf 17114325179) (lf 17114325179)) (lf 66527500738601) (lf 3342673)) (node (node (lf 10699552938607316860963) (lf 8265006131814288850990) (lf 10699552938607316860963) (lf 10699552938607316860963)) (node (lf 1827025) (lf 7674638258362913259556) (lf 1827025) (lf 1827025)) (lf 70926083956785) (lf 116558702215196))) (node (node (node (lf 13355901063) (lf 138553766936676) (lf 13355901063) (lf 13355901063)) (node (lf 26941055131685) (lf 114358336749576) (lf 26941055131685) (lf 26941055131685)) (node (lf 8265118743802991411352) (lf 130855172161606) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 139105067180253)) (node (node (lf 14429708439) (lf 9371729701549977747484) (lf 14429708439) (lf 14429708439)) (node (lf 101716973625493) (lf 87970459942926) (lf 101716973625493) (lf 101716973625493)) (lf 9445746397715736690848) (lf 3211535)) (node (node (lf 720662262378037388) (lf 7379535391378320605224) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1153027620231119008) (lf 9445498662346929029146) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 136905372803241) (lf 3514795)) (node (node (lf 99517413531813) (lf 9150611991234194735176) (lf 99517413531813) (lf 99517413531813)) (node (lf 132506252353737) (lf 8117459195324550135844) (lf 132506252353737) (lf 132506252353737)) (lf 132507057660081) (lf 125354929586206))) (node (node (node (lf 900803497552822404) (lf 8855337958876459368472) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130303739125901) (lf 8707908112678497615880) (lf 130303739125901) (lf 130303739125901)) (node (lf 1135030266232471708) (lf 127558113624156) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 1153061709118554302)) (node (node (lf 119307280490633) (lf 8412670146501176623132) (lf 119307280490633) (lf 119307280490633)) (node (lf 8120705081) (lf 8560262105793049591822) (lf 8120705081) (lf 8120705081)) (lf 134706081112293) (lf 3326241)) (node (node (lf 122606352326811) (lf 8412679160297501147176) (lf 122606352326811) (lf 122606352326811)) (node (lf 48933703852103) (lf 8560181047596826542106) (lf 48933703852103) (lf 48933703852103)) (lf 138554573168868) (lf 3252619)) (node (node (lf 11342766243) (lf 9150612004428334268512) (lf 11342766243) (lf 11342766243)) (node (lf 121510599237781) (lf 127554758180906) (lf 121510599237781) (lf 121510599237781)) (lf 1859795) (lf 95669054717996)))) (node (node (node (node (lf 1204359) (lf 131953878499386) (lf 1204359) (lf 1204359)) (node (lf 101716705222821) (lf 8559919828922833928200) (lf 101716705222821) (lf 101716705222821)) (node (lf 53332287348761) (lf 8560181059691454447664) (lf 53332287348761) (lf 53332287348761)) (lf 70926621024345)) (node (node (lf 1204243) (lf 6862945485923151052828) (lf 1204243) (lf 1204243)) (node (lf 105015240155279) (lf 93467883945996) (lf 105015240155279) (lf 105015240155279)) (node (lf 53332689952801) (lf 8560280156475442823248) (lf 53332689952801) (lf 53332689952801)) (lf 141304358969537)) (node (node (lf 102815008776339) (lf 9150666010240467468316) (lf 102815008776339) (lf 102815008776339)) (node (lf 137451504222362) (lf 1212436) (lf 137451504222362) (lf 137451504222362)) (lf 57731273498697) (lf 3547567)) (node (node (lf 106113677893785) (lf 8486403088396713525292) (lf 106113677893785) (lf 106113677893785)) (node (lf 972891882211819656) (lf 129753110380576) (lf 972891882211819656) (lf 972891882211819656)) (lf 70926084202601) (lf 3309953))) (node (node (node (lf 11074183301) (lf 131955757547606) (lf 11074183301) (lf 11074183301)) (node (lf 1342097980676988962) (lf 8707601867903835865096) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 123709622509721) (lf 120959567364166) (lf 123709622509721) (lf 123709622509721)) (lf 8523833403)) (node (node (lf 6641530511650192507012) (lf 9150359765465805717532) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783085) (lf 140746884644876) (lf 106114751783085) (lf 106114751783085)) (lf 141302345490641) (lf 3227907)) (node (node (lf 51129237020685) (lf 9150539910550412492830) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581121) (lf 8560262109091584475156) (lf 1581121) (lf 1581121)) (lf 62129453998121) (lf 3408215)) (node (node (lf 11476983971) (lf 8855401021365870575662) (lf 11476983971) (lf 11476983971)) (node (lf 1958087) (lf 127554355527716) (lf 1958087) (lf 1958087)) (lf 132507192107217) (lf 126454307012636))) (node (node (node (lf 9740061028098481635332) (lf 138553901154406) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926403964965) (lf 127552476479496) (lf 59926403964965) (lf 59926403964965)) (node (lf 1810525) (lf 122059750096976) (lf 1810525) (lf 1810525)) (lf 1153060609606975708)) (node (node (lf 48930482233365) (lf 8855274910680699322396) (lf 48930482233365) (lf 48930482233365)) (node (lf 134152768102548) (lf 96766553096206) (lf 134152768102548) (lf 134152768102548)) (lf 6913024035) (lf 3326223)) (node (node (lf 990879889489035404) (lf 8412616109902717845544) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 56630687899719) (lf 120956614574106) (lf 56630687899719) (lf 56630687899719)) (lf 9150634525732254580904) (lf 3408231)) (node (node (lf 99517413499013) (lf 9372026963314640552008) (lf 99517413499013) (lf 99517413499013)) (node (lf 14295916691) (lf 96768432144426) (lf 14295916691) (lf 14295916691)) (lf 141303419117745) (lf 139648580960286))) (node (node (node (lf 900812294652502148) (lf 9150539907251877609496) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 130303739076749) (lf 8117206980551277395980) (lf 130303739076749) (lf 130303739076749)) (node (lf 69825498701855) (lf 127558247841886) (lf 69825498701855) (lf 69825498701855)) (lf 2105473)) (node (node (lf 119309428007049) (lf 9371900838335818137628) (lf 119309428007049) (lf 119309428007049)) (node (lf 12416622745) (lf 6051225691885624573972) (lf 12416622745) (lf 12416622745)) (lf 1099008067021611234) (lf 3424553)) (node (node (lf 105014032031887) (lf 8486511172588747358248) (lf 105014032031887) (lf 105014032031887)) (node (lf 48933166964745) (lf 90170691190816) (lf 48933166964745) (lf 48933166964745)) (lf 1135039063399366828) (lf 3449251)) (node (node (lf 11745419427) (lf 9150621013826612281444) (lf 11745419427) (lf 11745419427)) (node (lf 1098999269653364884) (lf 7969885246033140170794) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8121131109) (lf 136350985551916)))) (node (node (node (node (lf 1089541) (lf 109964048269376) (lf 1089541) (lf 1089541)) (node (lf 128104447385737) (lf 81372987424776) (lf 128104447385737) (lf 128104447385737)) (node (lf 66526963769429) (lf 8560262124484747264048) (lf 66526963769429) (lf 66526963769429)) (lf 13872496542763149099064)) (node (node (lf 14161191059) (lf 8412471988117571960860) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651726) (lf 108861046964236) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 70925010313297) (lf 8560289168072744091736) (lf 70925010313297) (lf 70925010313297)) (lf 141304224751809)) (node (node (lf 102265051635858) (lf 9372062967922403770396) (lf 102265051635858) (lf 102265051635858)) (node (lf 8523341883) (lf 118757188632596) (lf 8523341883) (lf 8523341883)) (lf 62129454243881) (lf 3260743)) (node (node (lf 864779649745649816) (lf 9371909854331165917228) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1044953874766045320) (lf 8781623044573571514400) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 70926084202545) (lf 125354526933016))) (node (node (node (lf 1543626759) (lf 126458870415456) (lf 1543626759) (lf 1543626759)) (node (lf 102815948431523) (lf 7969786148149640167432) (lf 102815948431523) (lf 102815948431523)) (node (lf 136904298930389) (lf 127558113624156) (lf 136904298930389) (lf 136904298930389)) (lf 139654890217658)) (node (node (lf 7822230220957683957892) (lf 7379481341585722294300) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751766697) (lf 9445705820233207054348) (lf 106114751766697) (lf 106114751766697)) (lf 141302345474257) (lf 3211529)) (node (node (lf 121506840682651) (lf 9371954882630858309662) (lf 121506840682651) (lf 121506840682651)) (node (lf 141300197744817) (lf 6493974574551758274586) (lf 141300197744817) (lf 141300197744817)) (lf 132506789404873) (lf 3162463)) (node (node (lf 24741763391523) (lf 9372026958916594040896) (lf 24741763391523) (lf 24741763391523)) (node (lf 1958031) (lf 118758262374436) (lf 1958031) (lf 1958031)) (lf 132507192074417) (lf 139648446742556))) (node (node (node (lf 9740205152083657170950) (lf 138555109113976) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 59926672416781) (lf 7674737322161552801800) (lf 59926672416781) (lf 59926672416781)) (node (lf 6241820701) (lf 140751448047696) (lf 6241820701) (lf 6241820701)) (lf 2089087)) (node (node (lf 84122774184073) (lf 8265042150715703230492) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564857) (lf 118756785979406) (lf 1564857) (lf 1564857)) (lf 126459139874978) (lf 3195163)) (node (node (lf 18144022421519) (lf 9298059825442386935848) (lf 18144022421519) (lf 18144022421519)) (node (lf 1468229558448218118) (lf 108861986488346) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 68727060930661) (lf 3211631)) (node (node (lf 8412526040113757855906) (lf 9150548947436481200212) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 51133264076821) (lf 127554758180906) (lf 51133264076821) (lf 51133264076821)) (lf 9445818464106941382832) (lf 109962437656616))) (node (node (node (lf 94568470126724) (lf 9372026936926361485336) (lf 94568470126724) (lf 94568470126724)) (node (lf 26941189349391) (lf 84671790792716) (lf 26941189349391) (lf 26941189349391)) (node (lf 1576329145255452702) (lf 129757942218856) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 70927023808625)) (node (node (lf 7969822186296669536392) (lf 8412724189696705167388) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16711688377) (lf 8560009907512451268628) (lf 16711688377) (lf 16711688377)) (lf 1892455) (lf 3309867)) (node (node (lf 8191210140627843104910) (lf 8855464068462118993960) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874249) (lf 1310752) (lf 57729796874249) (lf 57729796874249)) (lf 69826572574767) (lf 3219847)) (node (node (lf 15503515783) (lf 9372026978707803340900) (lf 15503515783) (lf 15503515783)) (node (lf 12617996333166656897046) (lf 8781695107665167712298) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 7852564565) (lf 105564793733166))))) (node (node (node (node (node (lf 286725) (lf 131953073193006) (lf 286725) (lf 286725)) (node (lf 57727112224777) (lf 9372026979807314968678) (lf 57727112224777) (lf 57727112224777)) (node (lf 999917328870719638) (lf 120958090969136) (lf 999917328870719638) (lf 999917328870719638)) (lf 16980549861)) (node (node (lf 1171471) (lf 7895918118056491204636) (lf 1171471) (lf 1171471)) (node (lf 61027123585039) (lf 7305631306099873546252) (lf 61027123585039) (lf 61027123585039)) (node (lf 53332690051161) (lf 140753461313646) (lf 53332690051161) (lf 53332690051161)) (lf 70926889590881)) (node (node (lf 10404224882845128286226) (lf 8486529180390187106332) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1414197357364863018) (lf 8707601874500905631764) (lf 1414197357364863018) (lf 1414197357364863018)) (lf 1071984270166999206) (lf 3309873)) (node (node (lf 53328528777241) (lf 9371981909726180720680) (lf 53328528777241) (lf 53328528777241)) (node (lf 119310502125705) (lf 130852622024736) (lf 119310502125705) (lf 119310502125705)) (lf 140203907735783) (lf 3539325))) (node (node (node (lf 2483134469) (lf 131954818023496) (lf 2483134469) (lf 2483134469)) (node (lf 8560118009301034123428) (lf 8707556831907562078216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 53332287234073) (lf 1769560) (lf 53332287234073) (lf 53332287234073)) (lf 1153058410180968632)) (node (node (lf 29139004497941) (lf 6420241642551826022428) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695688749) (lf 114358605185036) (lf 62125695688749) (lf 62125695688749)) (node (lf 106390194929471084095537184) (lf 9445804944504986124382) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 141303419248833)) (node (node (lf 51129505521691) (lf 7895981169550786134046) (lf 51129505521691) (lf 51129505521691)) (node (lf 17114341567) (lf 130851816718356) (lf 17114341567) (lf 17114341567)) (lf 62129454227529) (lf 3244369)) (node (node (lf 1008911880453062808) (lf 9150620983040286703660) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 761869) (lf 96768029491236) (lf 761869) (lf 761869)) (lf 62129722499121) (lf 95667980976156))) (node (node (node (lf 13355786375) (lf 126459138850916) (lf 13355786375) (lf 13355786375)) (node (lf 102266125508770) (lf 127552476479496) (lf 102266125508770) (lf 102266125508770)) (node (lf 136904298930329) (lf 122059079008326) (lf 136904298930329) (lf 136904298930329)) (lf 14020102025499227619420)) (node (node (lf 10671546515) (lf 8855220867485170778140) (lf 10671546515) (lf 10671546515)) (node (lf 1080969475564880044) (lf 84671925010446) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 141302345441441) (lf 3195149)) (node (node (lf 121506840682645) (lf 8412490009113151242280) (lf 121506840682645) (lf 121506840682645)) (node (lf 141300197630113) (lf 8707601877799440515098) (lf 141300197630113) (lf 141300197630113)) (lf 136904835899593) (lf 3342687)) (node (node (lf 99517145063587) (lf 9150593976835685220424) (lf 99517145063587) (lf 99517145063587)) (node (lf 15101206729) (lf 130852890460196) (lf 15101206729) (lf 15101206729)) (lf 132507057856689) (lf 116558836432926))) (node (node (node (lf 110511187370117) (lf 8855211858086892765208) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577771) (lf 8560262102494514708488) (lf 130304007577771) (lf 130304007577771)) (node (lf 123160135106716) (lf 130856380121176) (lf 123160135106716) (lf 123160135106716)) (lf 141304358985967)) (node (node (lf 101715631349909) (lf 9298059818845317169180) (lf 101715631349909) (lf 101715631349909)) (node (lf 1368215) (lf 130851414065166) (lf 1368215) (lf 1368215)) (lf 13134604255219359170596) (lf 3178785)) (node (node (lf 52228882915343) (lf 8486457129393218813992) (lf 52228882915343) (lf 52228882915343)) (node (lf 127008023044231) (lf 129752707727386) (lf 127008023044231) (lf 127008023044231)) (lf 132507057823917) (lf 3342703)) (node (node (lf 3154452519) (lf 8855464093750886432854) (lf 3154452519) (lf 3154452519)) (node (lf 119311307530389) (lf 118758665027626) (lf 119311307530389) (lf 119311307530389)) (lf 2007251) (lf 136350717116456)))) (node (node (node (node (lf 1106053) (lf 116560715481146) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 76974940848136) (lf 92919941079177) (lf 92919941079177)) (node (lf 48934106603545) (lf 130853695766576) (lf 48934106603545) (lf 48934106603545)) (lf 16443547829)) (node (node (lf 1215997190170861574) (lf 9297870667660967264284) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 131403519221931) (lf 90169349013516) (lf 131403519221931) (lf 131403519221931)) (node (lf 70925010329689) (lf 8707854103567829532742) (lf 70925010329689) (lf 70925010329689)) (lf 116061638510494949099438144)) (node (node (lf 87421711769747) (lf 9371972895929856196636) (lf 87421711769747) (lf 87421711769747)) (node (lf 104466155389082) (lf 7674638249566820237332) (lf 104466155389082) (lf 104466155389082)) (lf 1908841) (lf 3522875)) (node (node (lf 88521357631641) (lf 9372062974519473537064) (lf 88521357631641) (lf 88521357631641)) (node (lf 128107132035209) (lf 120957017227296) (lf 128107132035209) (lf 128107132035209)) (lf 62129856946281) (lf 3441023))) (node (node (node (lf 11074084997) (lf 138552693194836) (lf 11074084997) (lf 11074084997)) (node (lf 8560118009301034107016) (lf 90169080578056) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 136903762043093) (lf 1933420) (lf 136903762043093) (lf 136903762043093)) (lf 2056315)) (node (node (lf 99516339658901) (lf 8264916049926136627228) (lf 99516339658901) (lf 99516339658901)) (node (lf 11216124835161333678120) (lf 127552744914956) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 123710025212065) (lf 9482761497348356702400)) (node (node (lf 18143888187405) (lf 8855220868584682405918) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819226783) (lf 8560181044298291658772) (lf 12819226783) (lf 12819226783)) (lf 57731139051561) (lf 3391829)) (node (node (lf 11208532131) (lf 7822320302841473335342) (lf 11208532131) (lf 11208532131)) (node (lf 1958097) (lf 8191147092427720228900) (lf 1958097) (lf 1958097)) (lf 111225898279995991999184944) (lf 117658213859356))) (node (node (node (lf 13356032135) (lf 139653278580836) (lf 13356032135) (lf 13356032135)) (node (lf 26941055131661) (lf 118756383326216) (lf 26941055131661) (lf 26941055131661)) (node (lf 9150593986187843240088) (lf 140750776959046) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 141304224653533)) (node (node (lf 7895918115861830975622) (lf 7822257242551085383708) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702322458773) (lf 90169483231246) (lf 134702322458773) (lf 134702322458773)) (lf 9445746396616225063072) (lf 3244303)) (node (node (lf 990879889489084564) (lf 7822257249148155150376) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1153027620231053472) (lf 96767358402586) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 136904835670185) (lf 3391845)) (node (node (lf 125905692598437) (lf 8855473093253559795784) (lf 125905692598437) (lf 125905692598437)) (node (lf 131956429430984) (lf 8117540260117842952228) (lf 131956429430984) (lf 131956429430984)) (lf 141303419314385) (lf 131951999451166))) (node (node (node (lf 900812293645844612) (lf 9150485864056349065240) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 97318390243469) (lf 8781695088973470040072) (lf 97318390243469) (lf 97318390243469)) (node (lf 1826911) (lf 129757136912476) (lf 1826911) (lf 1826911)) (lf 1153061709118423230)) (node (node (lf 101715631349897) (lf 8855392004271011168284) (lf 101715631349897) (lf 101715631349897)) (node (lf 8120639529) (lf 8707836058382994440206) (lf 8120639529) (lf 8120639529)) (lf 130307766132901) (lf 3457315)) (node (node (lf 88521357582479) (lf 8486466136592473571368) (lf 88521357582479) (lf 88521357582479)) (node (lf 57729796874311) (lf 8707755000186771390490) (lf 57729796874311) (lf 57729796874311)) (lf 131957302001836) (lf 3375481)) (node (node (lf 11745435815) (lf 8855473106447699329120) (lf 11745435815) (lf 11745435815)) (node (lf 134705007206549) (lf 129753781469226) (lf 134705007206549) (lf 134705007206549)) (lf 137455329886418) (lf 123156845821996)))) (node (node (node (node (lf 1335431) (lf 136351925076026) (lf 1335431) (lf 1335431)) (node (lf 97318121808009) (lf 5682236760618164142088) (lf 97318121808009) (lf 97318121808009)) (node (lf 66526426882121) (lf 8560226095687728234544) (lf 66526426882121) (lf 66526426882121)) (lf 13872528070710125199448)) (node (node (lf 1812111379) (lf 7379454319987958022172) (lf 1812111379) (lf 1812111379)) (node (lf 131404458762415) (lf 96766418878476) (lf 131404458762415) (lf 131404458762415)) (node (lf 70925010329633) (lf 8560289163674697580624) (lf 70925010329633) (lf 70925010329633)) (lf 141304358904001)) (node (node (lf 837756402579759250) (lf 9298239962830412316700) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564735) (lf 127553281785876) (lf 1564735) (lf 1564735)) (lf 57731273498665) (lf 3162439)) (node (node (lf 123705863938201) (lf 8855337969871575646252) (lf 123705863938201) (lf 123705863938201)) (node (lf 1044949476249747592) (lf 130852622024736) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 62129856913489) (lf 86871619387416))) (node (node (node (lf 1105927) (lf 136353804124246) (lf 1105927) (lf 1105927)) (node (lf 1342104577746755618) (lf 8781388844198808289288) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 119311441666201) (lf 120960775323736) (lf 119311441666201) (lf 119311441666201)) (lf 17114833147)) (node (node (lf 7822122132367603810436) (lf 9297933718055750565916) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751783081) (lf 8117459182130410602508) (lf 106114751783081) (lf 106114751783081)) (lf 123709890961617) (lf 3318163)) (node (node (lf 10478164982626875818004) (lf 8412724190796216795166) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 70922862469153) (lf 8707836061681529323540) (lf 70922862469153) (lf 70922862469153)) (lf 66527500509225) (lf 3424599)) (node (node (lf 15235113123) (lf 9372026952319524274228) (lf 15235113123) (lf 15235113123)) (node (lf 1630351) (lf 129753378816036) (lf 1630351) (lf 1630351)) (lf 132507192107185) (lf 131951865233436))) (node (node (node (lf 9740205143286557491204) (lf 139653412798566) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926403964941) (lf 129751499767816) (lf 59926403964941) (lf 59926403964941)) (node (lf 68725987057749) (lf 127557308317776) (lf 68725987057749) (lf 68725987057749)) (lf 1153060609606910172)) (node (node (lf 31337759285257) (lf 9150422815860589019164) (lf 31337759285257) (lf 31337759285257)) (node (lf 1098979476296204436) (lf 1163278) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 15504023779) (lf 3195157)) (node (node (lf 1302559) (lf 8486403086197690269736) (lf 1302559) (lf 1302559)) (node (lf 47833655336967) (lf 127553684439066) (lf 47833655336967) (lf 47833655336967)) (lf 9150666052579047833768) (lf 3424615)) (node (node (lf 125906229502117) (lf 9298276015816687157320) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430134419) (lf 8560081977201117233194) (lf 14430134419) (lf 14430134419)) (lf 9445818464107210014928) (lf 95668786282536))) (node (node (node (lf 1155085) (lf 8265105198911463276568) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907596) (lf 81373255860236) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 69825364418591) (lf 129757271130206) (lf 69825364418591) (lf 69825364418591)) (lf 70927023841401)) (node (node (lf 6789122479188201341064) (lf 8265105201110486532124) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622837) (lf 84672327663636) (lf 16711622837) (lf 16711622837)) (lf 1062977070778040484) (lf 3457321)) (node (node (lf 7010483411371519295630) (lf 9150593959243499175976) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 57729259986953) (lf 93469226123296) (lf 57729259986953) (lf 57729259986953)) (lf 1957999) (lf 3473785)) (node (node (lf 15503515811) (lf 9298194966416557129828) (lf 15503515811) (lf 15503515811)) (node (lf 1098999269854716052) (lf 8117459198623085019178) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 8121131093) (lf 138550008840236)))) (node (node (node (node (lf 872488965) (lf 123158187999296) (lf 872488965) (lf 872488965)) (node (lf 101716705222793) (lf 8559955857719852957704) (lf 101716705222793) (lf 101716705222793)) (node (lf 53332287332377) (lf 8560289146082511536176) (lf 53332287332377) (lf 53332287332377)) (lf 13872528070709319761976)) (node (node (lf 10403111059) (lf 8486258964412544385052) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715618958) (lf 118756651761676) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53332555735073) (lf 9445732883612413182040) (lf 53332555735073) (lf 53332555735073)) (lf 141304224686273)) (node (node (lf 102265185853586) (lf 9372080982320913285148) (lf 102265185853586) (lf 102265185853586)) (node (lf 8523341871) (lf 120956211920916) (lf 8523341871) (lf 8523341871)) (lf 66527500755017) (lf 3293511)) (node (node (lf 1008894837821505688) (lf 9150593961442522431532) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 761937) (lf 8560280130087163756576) (lf 761937) (lf 761937)) (lf 62129856716849) (lf 131951596797976))) (node (node (node (lf 4764852231) (lf 131956428636256) (lf 4764852231) (lf 4764852231)) (node (lf 102816082649251) (lf 1114120) (lf 102816082649251) (lf 102816082649251)) (node (lf 136903762026697) (lf 130856648556636) (lf 136903762026697) (lf 136903762026697)) (lf 2072701)) (node (node (lf 7822230220957885309060) (lf 7822203199355556839452) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030833321) (lf 8191345237617185357836) (lf 132503030833321) (lf 132503030833321)) (lf 123709890896033) (lf 3227913)) (node (node (lf 86322065875085) (lf 9298239963929923944478) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197744801) (lf 87971265249306) (lf 141300197744801) (lf 141300197744801)) (lf 132506789404841) (lf 3211615)) (node (node (lf 24741763391493) (lf 9150539933640156676168) (lf 24741763391493) (lf 24741763391493)) (node (lf 1071978771065127054) (lf 120957285662756) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 141303419363537) (lf 92369580261406))) (node (node (node (lf 9740205152083657170948) (lf 139654620758136) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 59926403915789) (lf 7969885227341442498568) (lf 59926403915789) (lf 59926403915789)) (node (lf 68725718556701) (lf 120960775323736) (lf 68725718556701) (lf 68725718556701)) (lf 70927023726687)) (node (node (lf 88520954929289) (lf 8412616103305648078876) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515687) (lf 120955809267726) (lf 1515687) (lf 1515687)) (lf 1876069) (lf 3244315)) (node (node (lf 52229017165847) (lf 9371846801737359360040) (lf 52229017165847) (lf 52229017165847)) (node (lf 15503794375) (lf 114359544709146) (lf 15503794375) (lf 15503794375)) (lf 62129722662957) (lf 3244399)) (node (node (lf 8412490009117514285188) (lf 8486511196778003169364) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12544200349672429731860) (lf 129753781469226) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 958547) (lf 123156577386536))) (node (node (node (lf 10470137988) (lf 6420178592157042720796) (lf 10470137988) (lf 10470137988)) (node (lf 61026184060971) (lf 8117261023746805940236) (lf 61026184060971) (lf 61026184060971)) (node (lf 12913288357932668993566) (lf 130857453863016) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 70927023808609)) (node (node (lf 7969822190145161576584) (lf 8855446047466539712540) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416524441) (lf 8707583860102396117012) (lf 12416524441) (lf 12416524441)) (lf 61029942616135) (lf 3326251)) (node (node (lf 8191210140627843072142) (lf 9150611973642008690728) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57730333745161) (lf 120957017227296) (lf 57730333745161) (lf 57730333745161)) (lf 69826438291503) (lf 3375485)) (node (node (lf 8486285992611741450374) (lf 9298276031209849946212) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 999917878962176198) (lf 1441840) (lf 999917878962176198) (lf 999917878962176198)) (lf 16980582645) (lf 109962840309806))))) (node (node (node (node (node (lf 155655) (lf 136351119769646) (lf 155655) (lf 155655)) (node (lf 57727649128457) (lf 9298276032309361573990) (lf 57727649128457) (lf 57727649128457)) (node (lf 1777753) (lf 122057602613296) (lf 1777753) (lf 1777753)) (lf 16980549845)) (node (node (lf 148436083138566) (lf 8264852999531353325596) (lf 148436083138566) (lf 148436083138566)) (node (lf 97318524510375) (lf 8560009903114404757516) (lf 97318524510375) (lf 97318524510375)) (node (lf 70925010329693) (lf 7969930297422576746566) (lf 70925010329693) (lf 70925010329693)) (lf 70926889590849)) (node (node (lf 1270031589472165906) (lf 8855464061865049227292) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1414197357364863002) (lf 93468420816916) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 1044962122311188646) (lf 3359031)) (node (node (lf 10625756950164884652056) (lf 9150666016837537234984) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 128106595147913) (lf 108862389141536) (lf 128106595147913) (lf 128106595147913)) (lf 16175194343) (lf 3359103))) (node (node (node (lf 2483200005) (lf 136352864600136) (lf 2483200005) (lf 2483200005)) (node (lf 8560081976655523119240) (lf 9445426594857286320136) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 66526963769369) (lf 1802332) (lf 66526963769369) (lf 66526963769369)) (lf 1153058410180837560)) (node (node (lf 83418980732527781374738436) (lf 6862963500321660567580) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62125695688745) (lf 118756651761676) (lf 62125695688745) (lf 62125695688745)) (lf 106390194929469984315408416) (lf 9482770506747171700960)) (node (node (lf 15944730714125) (lf 8264916051025648255006) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325103) (lf 140747421515796) (lf 12819325103) (lf 12819325103)) (lf 62129454227497) (lf 3260753)) (node (node (lf 1335331) (lf 9150666019036560490540) (lf 1335331) (lf 1335331)) (node (lf 892941) (lf 96768029491236) (lf 892941) (lf 892941)) (lf 70926084153425) (lf 102265050841116))) (node (node (node (lf 10134610055) (lf 131956697071716) (lf 10134610055) (lf 10134610055)) (node (lf 102266259726498) (lf 130851011411976) (lf 102266259726498) (lf 102266259726498)) (node (lf 136903761928345) (lf 127556637229126) (lf 136903761928345) (lf 136903761928345)) (lf 14020088513050675347548)) (node (node (lf 14429642899) (lf 9150368772665060474908) (lf 14429642899) (lf 14429642899)) (node (lf 1080969475564880040) (lf 84671925010446) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 141302345375905) (lf 3293453)) (node (node (lf 121506840682637) (lf 7379481348182792060968) (lf 121506840682637) (lf 121506840682637)) (node (lf 869299194036617376) (lf 93468823470106) (lf 869299194036617376) (lf 869299194036617376)) (lf 136904835899561) (lf 3440993)) (node (node (lf 99517413499043) (lf 8486529204579442917448) (lf 99517413499043) (lf 99517413499043)) (node (lf 16174948553) (lf 140748495257636) (lf 16174948553) (lf 16174948553)) (lf 141303419347153) (lf 117658348077086))) (node (node (node (lf 110512261243017) (lf 7896107267041817853976) (lf 110512261243017) (lf 110512261243017)) (node (lf 95119232770189) (lf 8781623031379431981064) (lf 95119232770189) (lf 95119232770189)) (node (lf 138553499295900) (lf 140751984918616) (lf 138553499295900) (lf 138553499295900)) (lf 141304358985951)) (node (node (lf 119307817394325) (lf 7896161312436369653788) (lf 119307817394325) (lf 119307817394325)) (node (lf 104465954029718) (lf 140747018862606) (lf 104465954029718) (lf 104465954029718)) (lf 130307766132963) (lf 3211553)) (node (node (lf 88521357615247) (lf 9150539916047970631720) (lf 88521357615247) (lf 88521357615247)) (node (lf 1035945575462789254) (lf 130852219371546) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 139104396091565) (lf 3457393)) (node (node (lf 6912532515) (lf 9298239994716249522262) (lf 6912532515) (lf 6912532515)) (node (lf 121510330785941) (lf 120957688315946) (lf 121510330785941) (lf 121510330785941)) (lf 2056419) (lf 138549740404776)))) (node (node (node (node (lf 1204357) (lf 123157785346106) (lf 1204357) (lf 1204357)) (node (lf 97318121824393) (lf 76974940848136) (lf 97318121824393) (lf 97318121824393)) (node (lf 53332287348809) (lf 140749300564016) (lf 53332287348809) (lf 53332287348809)) (lf 16443416757)) (node (node (lf 11745353871) (lf 9371657643955939688476) (lf 11745353871) (lf 11745353871)) (node (lf 97318524477583) (lf 6494019602851450667020) (lf 97318524477583) (lf 97318524477583)) (node (lf 53332690018337) (lf 8560262142076933308496) (lf 53332690018337) (lf 53332690018337)) (lf 141304359002305)) (node (node (lf 102815008792731) (lf 8855473069064303984668) (lf 102815008792731) (lf 102815008792731)) (node (lf 137451705688234) (lf 7969786154746709934100) (lf 137451705688234) (lf 137451705688234)) (lf 62129454243941) (lf 3350935)) (node (node (lf 106113677910169) (lf 9372080988917983051816) (lf 106113677910169) (lf 106113677910169)) (node (lf 128107668906121) (lf 122056528871456) (lf 128107668906121) (lf 128107668906121)) (lf 70926084202605) (lf 3473791))) (node (node (node (lf 10000375941) (lf 139652204838996) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 7305649318299359805448) (lf 1400875) (lf 1400875)) (node (lf 119311441764505) (lf 1949806) (lf 119311441764505) (lf 119311441764505)) (lf 8523849851)) (node (node (lf 99516071190661) (lf 8412490002516081475612) (lf 99516071190661) (lf 99516071190661)) (node (lf 11216124835161333661736) (lf 129751768203276) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 123710025179345) (lf 3162371)) (node (node (lf 51129505521685) (lf 8265006123018195828766) (lf 51129505521685) (lf 51129505521685)) (node (lf 17114325167) (lf 7969930269934786052116) (lf 17114325167) (lf 17114325167)) (lf 66528037642313) (lf 3473749)) (node (node (lf 11476967587) (lf 9150485876150976970798) (lf 11476967587) (lf 11476967587)) (node (lf 1712271) (lf 1343524) (lf 1712271) (lf 1712271)) (lf 132507192107241) (lf 123155772080156))) (node (node (node (lf 7305658333200028598407) (lf 131956831289446) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416811) (lf 120955406614536) (lf 59926672416811) (lf 59926672416811)) (node (lf 9150593986187843141784) (lf 118761215164496) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 139104664527069)) (node (node (lf 1253401) (lf 8264979100320919928860) (lf 1253401) (lf 1253401)) (node (lf 101167217803412) (lf 93468018163726) (lf 101167217803412) (lf 101167217803412)) (lf 1859683) (lf 3260687)) (node (node (lf 990879889489084556) (lf 7822320299542938452008) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1153027619828400288) (lf 1261594) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 9150666052579048063144) (lf 3457381)) (node (node (lf 99517145063557) (lf 9150620998433449492552) (lf 99517145063557) (lf 99517145063557)) (node (lf 5839167571) (lf 8707836070477622345764) (lf 5839167571) (lf 5839167571)) (lf 141303419314353) (lf 136350046027806))) (node (node (node (lf 7379454317793297612932) (lf 7896161310237346398232) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304007577765) (lf 78074720927756) (lf 130304007577765) (lf 130304007577765)) (node (lf 69825498701911) (lf 130856648556636) (lf 69825498701911) (lf 69825498701911)) (lf 1153061708313116862)) (node (node (lf 119307817394313) (lf 9150539909450900865052) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953526453) (lf 8707863079980758712334) (lf 12953526453) (lf 12953526453)) (lf 134705812644005) (lf 3195173)) (node (node (lf 105014166282383) (lf 9150548923247225389096) (lf 105014166282383) (lf 105014166282383)) (node (lf 44535120453641) (lf 8560226083593100328986) (lf 44535120453641) (lf 44535120453641)) (lf 138554573168812) (lf 3408249)) (node (node (lf 11342766215) (lf 9150666047623862812768) (lf 11342766215) (lf 11342766215)) (node (lf 990910679573217428) (lf 130853293113386) (lf 990910679573217428) (lf 990910679573217428)) (lf 2007157) (lf 125355869110316)))) (node (node (node (node (lf 1335443) (lf 138550948364346) (lf 1335443) (lf 1335443)) (node (lf 128104984289445) (lf 78074452492296) (lf 128104984289445) (lf 128104984289445)) (node (lf 48934106505241) (lf 8117540266714912718896) (lf 48934106505241) (lf 48934106505241)) (lf 13872528070710125199416)) (node (node (lf 10134659219) (lf 7822176177757792567324) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 96766418878476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332555800657) (lf 8191345279398627213400) (lf 53332555800657) (lf 53332555800657)) (lf 141304224751857)) (node (node (lf 86871888846994) (lf 9372026939125384740892) (lf 86871888846994) (lf 86871888846994)) (node (lf 4362592315) (lf 108861583835156) (lf 4362592315) (lf 4362592315)) (lf 66528037642343) (lf 3211591)) (node (node (lf 123708011454621) (lf 9150485875051465343020) (lf 123708011454621) (lf 123708011454621)) (node (lf 1044953874296258696) (lf 140748226822176) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 62129856913457) (lf 109961363914776))) (node (node (node (lf 1006706695) (lf 139652339056726) (lf 1006706695) (lf 1006706695)) (node (lf 1342104577880973346) (lf 93467615510536) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 136903762043033) (lf 127557845188696) (lf 136903762043033) (lf 136903762043033)) (lf 16980598971)) (node (node (lf 7822230220957885309074) (lf 9371720694350722990108) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132503030849705) (lf 8117540246923703418892) (lf 132503030849705) (lf 132503030849705)) (lf 141302345474265) (lf 3383707)) (node (node (lf 88521223397525) (lf 8486511167091189219358) (lf 88521223397525) (lf 88521223397525)) (node (lf 11806492703664705568800) (lf 8560280123490093989908) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 108807456308923179341512744) (lf 3490135)) (node (node (lf 1017906985415508131) (lf 8486403096093294919738) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1958111) (lf 108862657576996) (lf 1958111) (lf 1958111)) (lf 141303419363561) (lf 136349911810076))) (node (node (node (lf 9740205152082650513412) (lf 136355548954736) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941055082509) (lf 130851011411976) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332555767837) (lf 129756331606096) (lf 53332555767837) (lf 53332555767837)) (lf 1139548161054703836)) (node (node (lf 48929945329673) (lf 9297996768450533867548) (lf 48929945329673) (lf 48929945329673)) (node (lf 516153) (lf 108861181181966) (lf 516153) (lf 516153)) (lf 15369789603) (lf 3227925)) (node (node (lf 18144022454287) (lf 8855337967672552390696) (lf 18144022454287) (lf 18144022454287)) (node (lf 1468229559387750471) (lf 129752707727386) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 9150666052578913616040) (lf 3309929)) (node (node (lf 125906229436549) (lf 9372062992111659581512) (lf 125906229436549) (lf 125906229436549)) (node (lf 117661972979858) (lf 1392682) (lf 117661972979858) (lf 117661972979858)) (lf 9445818464107210014896) (lf 102265856147496))) (node (node (node (lf 3020136461) (lf 9150548914451132366872) (lf 3020136461) (lf 3020136461)) (node (lf 1062946280693858444) (lf 8559955859918876213260) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1576329145255452758) (lf 130856782774366) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 70927023841393)) (node (node (lf 7969714099905612644488) (lf 9150548916650155622428) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953526441) (lf 87970862596116) (lf 12953526441) (lf 12953526441)) (lf 1099005867797004452) (lf 3162411)) (node (node (lf 8191075032088930599054) (lf 9298167911833444024360) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57730333810761) (lf 96767761055776) (lf 57730333810761) (lf 57730333810761)) (lf 69826572574823) (lf 3506553)) (node (node (lf 11745419399) (lf 9371981942711529554020) (lf 11745419399) (lf 11745419399)) (node (lf 1761367) (lf 8560262121186212380714) (lf 1761367) (lf 1761367)) (lf 8389566565) (lf 139649520484396)))) (node (node (node (node (lf 1409359877) (lf 131954281152576) (lf 1409359877) (lf 1409359877)) (node (lf 128105521225897) (lf 6493947543058389352456) (lf 128105521225897) (lf 128105521225897)) (node (lf 66526426865737) (lf 8781695110963702595632) (lf 66526426865737) (lf 66526426865737)) (lf 136905641238713)) (node (node (lf 945840594210685075) (lf 8855193845887406506012) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 8781505959233624260750) (lf 120955675049996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 70925010280529) (lf 8707908156658962727000) (lf 70925010280529) (lf 70925010280529)) (lf 141304224555201)) (node (node (lf 1286173) (lf 7084306415907579953182) (lf 1286173) (lf 1286173)) (node (lf 12953575611) (lf 122055723565076) (lf 12953575611) (lf 12953575611)) (lf 66527500754985) (lf 3342663)) (node (node (lf 8265006124671624773784) (lf 9371954890327439704108) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 893009) (lf 8560289137286418513952) (lf 893009) (lf 893009)) (lf 70926084186217) (lf 86871887822876))) (node (node (node (lf 9597689991) (lf 136354475212896) (lf 9597689991) (lf 9597689991)) (node (lf 837765199746654370) (lf 108860778528776) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 119311307448473) (lf 114362497499206) (lf 119311307448473) (lf 119311307448473)) (lf 70926889492573)) (node (node (lf 5838725143) (lf 7895990175650529263644) (lf 5838725143) (lf 5838725143)) (node (lf 132504104607917) (lf 8560280119092047478796) (lf 132504104607917) (lf 132504104607917)) (lf 141302345474209) (lf 3293449)) (node (node (lf 121506572230805) (lf 9372026940224896368670) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115288670369) (lf 87971265249306) (lf 106115288670369) (lf 106115288670369)) (lf 136904835915977) (lf 3277151)) (node (node (lf 55528357437477) (lf 8265105225299742343240) (lf 55528357437477) (lf 55528357437477)) (node (lf 1712209) (lf 122056797306916) (lf 1712209) (lf 1712209)) (lf 132507191877809) (lf 95668115193886))) (node (node (node (lf 92919001325703) (lf 139654889193596) (lf 92919001325703) (lf 92919001325703)) (node (lf 11068532859376786292748) (lf 8560181037701221892104) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 139103322218653) (lf 122060286967896) (lf 139103322218653) (lf 139103322218653)) (lf 14093889002893577404478)) (node (node (lf 119307817394327) (lf 8486403079600620503068) (lf 119307817394327) (lf 119307817394327)) (node (lf 1515671) (lf 122055320911886) (lf 1515671) (lf 1515671)) (lf 59930430971941) (lf 3277083)) (node (node (lf 52229017165839) (lf 7896161319033439420456) (lf 52229017165839) (lf 52229017165839)) (node (lf 13490512007) (lf 120956614574106) (lf 13490512007) (lf 13490512007)) (lf 68726792429613) (lf 3260783)) (node (node (lf 8412526037914533249156) (lf 9150593983432754987092) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 102762974726248130400632852) (lf 130853293113386) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1007715) (lf 125355600674856))) (node (node (node (lf 11543879812) (lf 6862900449926877265948) (lf 11543879812) (lf 11543879812)) (node (lf 61026184060943) (lf 6493974566855176880140) (lf 61026184060943) (lf 61026184060943)) (node (lf 140202833862815) (lf 140753058660456) (lf 140202833862815) (lf 140202833862815)) (lf 70927023743073)) (node (node (lf 7969822190145161560200) (lf 9150593952646429409308) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16711622825) (lf 6493992585651732906004) (lf 16711622825) (lf 16711622825)) (lf 13208364209916567371814) (lf 3457325)) (node (node (lf 8191210140077751713934) (lf 8855473075661373751336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 119311039013063) (lf 122056528871456) (lf 119311039013063) (lf 119311039013063)) (lf 1648386740367253606) (lf 3391869)) (node (node (lf 1384489) (lf 9372063007504822370404) (lf 1384489) (lf 1384489)) (node (lf 999917878962176150) (lf 108863462883376) (lf 999917878962176150) (lf 999917878962176150)) (lf 16712114405) (lf 116559910174766))))))
set_option maxRecDepth 524288 in
private def p23354 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x363e1318d8e9b730c0c1224db78d721c541ac4db59b4201a26d9c03719c536c61a281a29b4b17a42004d9584420b1a6c5c281046532b60d6801881bb03743a6486f86c600623c9c4fd06b51e061ad85810eff1d8c38e477b805a08540344779867236923b5c0e31b151da601b80868ec3026405a474f82ca34f400380868e9b083c10e82e68e970e3c6ca4713884e21ba387c51119591c36389870c8dc71c4c37146fd8e1e1bf2370c70f0dc11b4e38786d280171dec00546ef8ef61bba39bc74b0e6d06ae3b481aa8e871da43a746ff8ed21bfa39dc7810efd1ce63c0874c8e331d0c3c947098ec21ce2359c76b0d651bb63b587188d5f1de435746b18ef21cea16cc70905b106ae37681aa80171ac400546b38d66002a357c6af001536be09c807c9aaf0c746ab4d238d2a348a693c6971a4d0ffe21783fe8a8f09a432c44f58a8e13d23afc47b0ebe1cfe3b0873e8477005c11d811a9b5b098432c4d1b83b2183468d4dab8cba28220cdc61310ad011e0718d8d043a083c6ae8047033536a614786548ec71d0c3b14da78cba160a023cd5d06720ad41738047012136760718d9c9b4b0cfc6d04da3806607726d0c04100860b9a6cecd9d0169367e00f80d700a9367600980689b37051c6ccc02900f9365e02a86c18e1e1b026cac0ef00e70884038c071001a01ca6c7c28d0481078601c8d8e83b7078400881da9b2705c41734d91871e01aa36dc77b0db52df62ab855509aa142a59ecb3d150229e40928a9e967b2cf4091813116a52cf65be812b16791b163bd86c4903f0cd440f4d8f81b20dcc02a498f984e18fc618498b809e00624bbc98b12ee19f44c74d8d807e362e01580689b130ca41884773835e09123aac7730ea9361e0d0819d05f20d226c2c4a907d611926c1c20719f1357e00a81dc8dab1a9445846bd8182357a02ec77b0da9016e3b586bd00ba000402d475781821d5a36bc76b0dad1d1e3b887468e6b1dcc39a46d98db21de437245b78b6e360631086a69aff00fc014806c8dd71c3c3754d7b86f635ea6bec14508c935ee10380569af300b4076821900e5020e0188267010535de31b830e9aeb06bc0ec4d738686068a6b8c0e300d525be133896e9adf00c40d7826703b11ba63b086e88def1bdc3bc87009adb18843554d6b8c0e19426b4c099022d359e0a3807c8dbf1d8436f4d65950612845534d6398ba12845c64343867a0d0c17346a986661aa2382c7430e09358600780829abf01b403582fd01f135760b6816f05cd1c1e19587069ab718dc3284d5985a60b441868033038e026400c4d578c5e19dc2bd865e9aab02b46a9c2f305a535460438d4f80aa1b2636487790d71353616f82db02fd352e25684669a930c941a44d1f8ed61af23c3cd1f0f0d1d663bd87589a8f0c0466c4691889e112c3488d458c02350e2a58d3e9a83040c18347898f121e1a69fc2ff0c4934f60b28106832f065c1a64d3b807a0d6c0438d398e321dac3664d37810e001c08347118e221c4c3c24d3581d601aa385c7890e1534ce0b28b3e9a630b8c07a4d2f89ce17b2696c3e30bd934ae077806a9a5307b414f4d2785fe17f42a586249a4b152c689417b8c0a05ea691c2f7064a0b041a44d218c6a19a2396c7810e59347e3c4876c8ee31dcc3b84d1d8c0a194a3bac6091a35186e30d86f58dea1da43ba4d1b85de0b4a0bdc5630ca105de0bb82e302f5346630486529a2f12d42324d1589aa13ca689c60305ea189252fc4d50a0d0d4e290835314bd1c1e31c866c8d6f1adc38382d88de71dcc37947518f121d423b3c7690ecd0b5630682d480df03ac0374d11874e2952398c7890e610a6e31a866a85330a64170829a9a1f12e40738d0d828a069232cc1af048119560d681fc89f319642f08654862718dc18943ff81860f441ff44f58bfe21ca1a7c1f509b2141207fc4f50bc613e207bc0ff05be03da1a6c34f05b60d32685c64d0d5a118c17f86010c51342616d82e10451341e30584f29a0b0bf41154d0381fa03ec0a1c1431a0300bc03e475785f2063c07e434186820cec17346b58d6a1d5a4bac27312df00c403f496985c20d22430c02f029201f2315c86112ce25d21fac2ff0c550fbe17b82fd034508b61f785e507e907c60f88508844f089c16e822c90e70bfc314487190e221cc43b840910f1259e180862a92c30c04314495f92be25bc4ba840912cd257e4af8969081625824afc4110836257a438c86f10ea102c438486f8822106c4374cff83f233f626a850499f717fc3114cf986ea337267bc7790ded33d6136807e99e7055c678c03d010d33be1d28c9899db008410280568df71ad437d4ceb85ee088a378c7430de133a665e82328df31dec37c4ce7806e0222672c03d19c709fc0444ce1811232f665e86f899bf098c03f4cdd8072015a66dc27d046533662fe862699af004466ac26b00fd334e00a801119a308840364ccf85fa089238ac7790e29333610a806c999700f40444cc9843601b2663c6c3198b1de43644cc381ba0b9a660c7790db132fe36d8cbd8ef61b2a65dc4550bf219123a4c74b0e9132e61e783fa996f07c41734cb5865618e41884cb385f2064c07c4cb183f2142a657ccaf1406149c4c04caf8a1e14544c34cad8a1e144c4e84cab83e214122a0c1f10a820d842834ca981860ffa10fc21f04220b9a653c4d109fd) (q (ReplayFast.packedGroup 6 0x106c3d74dc786520c3a6a7c0d30f31330604a8d3c974b05943b44ba1828e0202508c4451a8d11fe23f89cf866219ba4acc9cf12b2145c4aa49e184de15ba4cbc0371b8e015a4cac9951322148c4cb49c184ba09545d049bf86f20dcc61f487998820dbc6274877880a0e54224487586e6311a436c0371a9e0222433c7df0a62211a212c425155d1d3e6608cc50e9d1c9e36f87268b63301c0b28ad2885316c42b744219c2e108436580030d8a01e2213c037007a2842212c39f1549108e1d384198742315a20bc25d174910561d08c54882718bc75b86450e761e2a207c40f082a104c434841110d9104e20c84131389105620789bf10ce109c4e0440f881e105443a842310ed1056214842513c1103e2078415082e21e2772cee5073e3b9e1d08aae9dcb315c771c3a715493b8601e808c9dbf0dd461f4edd8fb6273c412471387361c4a643cc5302ca2b624e8cedd13a121c65a68871012a2c22530c25b04b22a2a52ec51f121d296e385877c939f14c428d89ce93bf146429785331301276e62a83a115591c4e3898eb493b300dc02b4871980e108456947138e2621c41b8837514c121c63898c8706fa296a389c36d06f60ddc52e44219c2e107665f8d3c881b21c4210841d082610344ef441d93b610744f0442188421c4c20c89d89dbb3b7476f85330a4a25f276fcedd130e14b44fc4edd8a5e14d4294897a93a33b7476f89c90a56274276fc5270a62272a76ec95712b2148c4a94edb874e31ea76cc02900d53b5e01e835a9dab0324060806a999f01ac03681ed199d3b4e0148e709d53046c75481169da3197423d4ecf801e01f2766c13b022d3b2e1fc8359807a0d62072c0e5067e06926f4c0e300560ce419f8e0f1b42025c6f44dc19b82045a764c03906b13b1e035806d01821d32762c66f0cd20b6c2f086269d8717cc30a4ec1803207cc1734ebf860210dc07e4ebd863a197a75dc14708c93ae618f83109d6f18bc32f43138c1218dc188831305b60c9c2a382d08c33106c30c4eb59d6a25644aa851112a53ad675a852b0a3e271a75ac9cf0a2a272a54fc39d07422a7a29bc5370d6a1c72759c63704893ac619886709d5f12dc7484ead88be0202755c141010133d60188cf49cf339e46b44ea9865235da753c13b08c93a96017814900f5389e00f8e269d4730b4078c1471c3d037e07880df05cd371e6e386b8826f04dc0b58d689d43085c13782c89d3f308c74ec3a1153138463268e109d3706a40054e99868a0b2274bc6d30e553a561ce8c329b8702546e14e938d821caa748c64d08c53a3e0d481c09d1b1bb43924e8b803e347c7134e898552022c743ccc50e013a1608f8d009cfb183473e4d9181d636426dbc3731b6d3a0e0ff82c29d030e3c0384d858292361273fc6d31c6d39f60ea82d09cc703647314e7b84fe022a11ac303046918e61408cca820f0254083432b8c720cac3354e798652046a73bc28119c2362a73ac1550ed139ce0a0807c9ce309c403f4e6f850236fa736c15f0912390a674c2810352094c6748cca9cd700e400f83750f26373c7134e698b02399e3b186d09c73007c01b8e270d72331471c4ded8db637b235ec6bd00d539960ab87689cc700dc7224e618dda1b726e1c03d02ae002c6e14e5f8516024472ec17102e61d34074c2e701d2363272dc0cb080503ce07980e105cd396607583909caf00fc3bd4e55805a00fc66643d587aa1002729c13f1ca3026408d4db783c200e41fc8db69c9f072400c410782b2041a6c9c4b708c51cce0b98d9287f70f3c1fd83df0e5a1cca726c32b0c720c3a36cc6d9030d392e0748da09c6b0f6c71a4e498502380c723ccbd011539160af848f1c8738dc720c1871c7f1ba4367406f805601ba3b0c13f0ec138f6016806a9c7701341734e3982ae021a71bc15f010d38d606980a69c67026401583eb01d602d2718c1af04c20772717c28101150fb632783ed08d106d60da84da9c5b081467c4e2b81b238a601b80549c4f034402a4e25848209140f683270539388e13d80889c4309cc018807a9c3f09c404046d78dae1b7270ec64d19b1386e30182f50c4d386614382409c2f05940454e15838a0062709c0b30c1e02d26c4c6371b11384625f846686af13f41ab4dab8c2636aa707c0b3016a183c1684e0d812a049c69e4e0b836a13da278c1d903ba13c41694e0982aa045a703c5c91c0b19342b74e0384a2362a700c3f906b1362e0d48d8a9bff14a44504dfd8ada15c432685da9bf736cc6fcc6c900a537de11387da9beb005c0ee4da39b460b4a05ecd39199502de05e800f016d37c613282408ea713c42748df089c71d4c39c84e29be713ac2738df188ce11943258d2c9b2f365c38f4def82ca021a6f6c73d08f137ae004835a82db00fc0c6816f02da37a63a680689bcf19342b5400584f6378436586c50df2001403c4de58d8601e2663ccc700f118d631a86709bc70cac31c86709a5f13ac6974de184f6332a6efc28119cd330e2d7856c81db03b46614ddd85120b9a6edc5c51bb313b42b64dd7864e0c426eac4791ba71cfc38d4dd1836a17b26e7c7150d713736018826d00f5001600282329b97025409481069b93031406480189b8f33140434dc5812a041a6e1c6cb010d37060b4811b061e35dc2f485e108ce11a425c83f09b7f33a40464dbd802601aa6ddc1a90465) (ReplayFast.packedGroup 6 0x3c823bdc7790ef5404625e84669aa300dc6a84e0981ce05141f58e091ff136760a28d9ca01f0e247d1500d81c601ca6bec4bd1af9402e0d280c1034140262e99006888318042208960a00f131c1e650058d9a1bb47655003870e3cda686c0e31a19400631085569d8307dc7604d2d87d234b27ffc5cd1ffb13041e64ffb8c4217342ab4337896a0cda786c09707fa17941e882d11e192e0e0918b829ff312e41f5846a9fef05142354ff581ce12e40a2846b033e3dc405b4ff3840e33e27f8c1b100313fbe24a833503153fb63c3865e9b5f03ac1f584509ae70bbc1734d2b89460f0a664c02d1991059e0168d2a8253059c6d740a781ae04a40534167801e059c09c8116898b13146b94feb835e091a7f4c27704813f9e347829a9fcb02c4169860908d53f8e0f682249c133dbc05b409381263822597c0d901a22cba7f0c6a5069919be192866e9fbf09e42c44fdd8b3221aa7edc15908f53f66310854e9ca304f472844e389a2138c27f409d813a006210cc443087e118a106c219041a0b9a11bc303046d033606082e6812f036c04b80cc9f9f0ee400c8247012203160628fce9d1f12841e142cb805a086416541d9802e0762378c6fb0de23a3c1538dba9faf0cd424a818885970b2c0ec4fd582b211e27e9c14102313f4625b84669f9f0ca408981789c9f075c7274fcd83b61dd41644df5801e37d27e5c2130596076a61ec845108e145c4244b5996b204ac61e4af782662bda0b7c29302de02426c6c0e31b193f26132856c95f72e740998afa9cb300fc0158d8d1cb201b22eec5c50bb93f1e6bb811a9f8b12e46f94fc3848a375c1204fc1813204727dfc60d05a13ef62f085e709ed3eee16182c505ee08a27dcc2450ee6382a7dbc2f905913ed627e85930cba28127b0c0db1b193b7e2c98e478cba2162668c2811c8d0bae34382ea937f0e346684879937e21e243ac37d10e9105e12d841693bf0dec76f495993be2562750c5c51d4118662fa861899a709bc6ed4cb9871a334a307c32319711026204860e83d3143c0f44f0d80563c32787c02d1e1d3afe18d8f609423030c75f46998d3228427d9c6091aa91abe35786b900ad368e6d181da9f6301141c18ccc9f5f0a040af8e469c6704fc7194fad8276119a7d5c5910b013ea610d80709f4f1acc3664fa5890e3b427d1c4c307993da60168f689ecf0e3403985d104423d9c1e64fa182d20ce40d04f9f895a1192037c38500dd3e76014807a9f370de46cf4f99827e35a27cbc36f06b503767cb806b01ba01b27cbc043008203b43a68070891f123c1fc84789ae300ac6b84f9581c61dea666c02d19993646015803f1b213e4e31385e30bfe142c2a84d2b807e34aa7c8c0ef07213e3e25080d3030d3e36131807a9f1709ac03d4f89815200627c3c0371c6d041e09081069f0b09cc2b84e8384f23a0a7c1c58b07853dfe100803700423dfc02b4f8184c602027bfc6b9198a388a7bec5d107993dee1e883fc8f270db43c94f7986ea1e4a7bbc25700f1390e0af8e429e9f09fc7a74d53812a3d3a65cc18f05f132b604c8114809b013465646458c621912653c5f70c62156c321460f88e232e2058c60f0162354a0f4c1e90af2329a7bac5f30a563dce17686168c3b0bb4298861c9ebb0cb414f473186363d72388c7310ef90cde1f5846285d70bac2f88631066e1c443214f7185de3dbe30482d09edb1a6c17d8cd89ed702b40a54f69842a07727b3c19905913d96197866e8c5f18bc3304e479c8e362a7b1c2e5053d3d8631986609ebf0e9462e4f5d8c6611cc3304f598c063d627adc32306950bd617a82d29eb30bd43144f5785ea180c1684d498bce13ca379c6f30411001612680048d270bec3498d489eab0dfc1e64d35805634d27a9cce5007a34e43c9496792ce0fd40384f518da61d127a7c1651a7a32fc7704e8781163a1c1554f4d828201ea7a5cd8b17d93d260d48cda996b32d42404f47827a34027a2cdb304fe3cfa767cecf022d3d0e0188d669e8309ec7118f3f9d0e0aa279ec03100f937160908dc49e7714443f242cf85e60b3a79ccf2701113cde022806c9e6b00f43c9418d807e36640c680909e670ec41ca4f31805e01fa797c3db0ffd3cb66b0811685170fe4418415b84c60a2a01dc03b02b6021a795c0eb00e13ca61dc8c749abf055c5b2400d801a357a793c6d10ec6160a38ec71d0ec615fa716c0211c593c961da8c489e4714d43f04f21805a38c23b2c5810dfb1bf43b24f1f875631d278ec4d50a053c6e1d48c489e3300a403f4f179c6e125432e815f0d9e3c5639f847a99f300e41ba8cf91b9e1e4a6aec03f043a083c6ae80909e2705046cc4f11873a31b2787c20d035a0762786c09701b602e2785c21505913c26140886c9e0f0e6c1d483969e0b00a466f4f038b520f0a748c4c301de068a3b9c2690ee5330e276827319850a2e145807f0022090273fcecb007a39fc38f435b80720d6a71dc1af047d1776276857287c312ac74843dd87c217741ee4cb9817e32e2025c04b1c753c060a084649dff0ea41d584049dfb19742bf4efb876e142a77cc5d10aad3bde71f818887bf186c10443cf879e0f7a77acc6314aa0de462b4ef39d260f0a778c5ab07850be617c834a9ddf030c2004eed85c60b6c07e4eeb80723802774c7b70f56102c3d64d3185f234c41a54e178f6e))) (q (ReplayFast.packedGroup 6 0x14ee5bd8c230a761cce1ce8c268a77308c023853b0dc30dbc51e453b9d3e14ec611815b008e0e7c51e8b130dc202041388c2c8dc300e471386bb003e05045d78b4f012a1af600581a917ad14ee67a8e9e8a6f0bcc7f2447b8b9219342b9447780723de2218c15908f6041a1adc4a30b320f0a1abc3a1141d0ad62cc8a5885630fe4775865d0e361cfc23b4235804208d2147c3a518a108d61028cf884672e44107c4fd0b1a0dd410284df0a6e0d6a104c3a3155105b6176820881c30e8c5de404781c205b41dd804719020636769817387422ac2070c16d07760382023c16d008e0eec67a83a7156105be2c0875b0eba1be43768deb046505b60b680471cae0ed401f816f042a00b4076853b075e3e420b6c16d008e083c0b983bf02da011c11a82b1051e06344ba8f24831b011c72a8aa3031a2aba158c047042a396467a8cd3155d0a3e0238cf5046a011c0b68173077e395c557826f1f9a412455684fd209e374a11ac39f02e5083e67a8a8282e705b40238173041e3ec467a8aa282e70d440b680471caa08d4147817285271b6c6e2428f808e00fc812820e846b011c016803f137e083e67a8aa4831b0e14824416d874205b41d786bc82db0e9c1d28047007e05b40c6902518ae3edc628418d8a1a0d440238e5502e70ebc1c8416d808e0ebc62a8cd318ad03a6370810681c30ebc62c40478776011c0708ab11da632041d7839f18b103861d783bb008e0e8462c4097873e3c42023c0e1008e0ebc769886102e2023e62883a318ad011e0708047011e0ed455180e1008e023c1da83a1075e30fa023c3b900560ed401f816f01c635c46c680470e9a08746ae816d056a3c3404b84310345023e1d79059150603841da83bb011e29ec0748d91077239645568aab03e22a9424981590b2a13f43af8ab31dc60e745578aa90b9212dc4f640e9954a2a0c01f8aa701d2063404883b902aa2aac1ab8aad044241142e28171873e30b2047ca8d01c200fc0b88d911cb2083c72f808e82e300fc1dc8aab01322a940158aa701d202440aa817302e2397400c83570e9a069c0d98aad15260a3c1ce848f15521cf472986f904690a3e124825305861714557408f841e0874015803f01321ccc048808f052600640db85e7061d063601f80e90772024401583b51d8e05e41c882211ec103a601583b5007e0a3c14980e904421d341c88c9c81c300fc070816f20aa00a4158818d00d13bf61d08a8c8d7b0ed461f450988be15ba15ec56708cd03861d780e120aa3b4c5e180e1073e2ee2070c3af01c1043663d83a318d5038682a8ed301c20ed4624839f187d038682a8ed3185a417482a8efd09fa0d4435e8ed301fe00a401f83bb0b1a137c7ea8d9901220ee403f810d00d203841708509108904360f882bd13e103860708179021a00641a788449fab00fc1dd828f0526142407989f1056e01a277eced318aa0e7c63d46bd8052414435e4dd3807e02440aa83b90b2a0e745548e0715662aac3afc4930ebd0d5e1b683568dc33f5437087448ecb1d946dd435787f2123c6e983568ebf19743af8efca0cb36ec27e87649dc70e7c77150638bd21942830c3a715310636076828f0319417682a8ed320ba30b282fc4a1092e2e3282ed055007e00a44df839f1845100e061840284bb09745d7505b975e09445eb5055a0aa41661d083af1845415e1da8aa2a0ab0ebc829ce9d154941360128023160136a627e858d0b010ac60148d5d056201fa29dc2151cae395401f8da9051e14ec8265051805200fc1da839100fe0ac403646bd807e0ed404883910d79413e147829301e511ee36d873d08f53ede72a8e57087e110c137821508ca08647578fb303b6158c8228fb6a0933f348248e54a08b00fc149809106460b1a4a2c9a1128a147c4d14e0f8182383a5c1cb8308ca17a42f083f0976741145d9504d807e02440c782c6a0970d1425f81a481d33d840745049876a0e42047c08f023935ae187811c993b036c0354bb5892632725c1c4651ad6119a4e0c9c11769026e1f3809b016901be022806e96af2e0c5ab4d1b806e389a5eec215005a06bc68d8f20976b2f741288bb48427084c10582e6a08f1e8428a87b2a08b09445ed503d88be19743dd502b896a40f277cc2e505ba03e234cc5c50ad61a6477c4cb18b8a0b0c815856f09ce1a6465885549f9b09bc7e6504387120f327e6c5c5042e13b47e685dca0770b7481d5041896a0f3281fc045070635c281ec38b07993ace7598fc2993b128c64e4d479a8e3db40d2503b85b60a7a7cfc1451f3d40e67298f99065240de7e48d770ad537a61fc89e3891a19744f1477b81c61dec6f45035863e0b1a7c9c3cd09760eb47c98b7c9b3b00ac6ce50338b963f22818c321069540be1f58d16a05b036c6da4185830606146a84e839d06339a815c5c50ad940a60b28ed0a04f057c6784e4b805601b472580709fbf0c0422280f89e570b0c164832106820be22ffc4fb1fbd077e70d86270bfe077a14ac38f1e550a461488294a04b0e2c6664e59876a3962811c5d31ff940861c58f2a9e6f0e0c79b4295852a0b9a80fcccb0af23b5a80eccd90c4e18042344fff87123ffa80dc4af079938a63608e289fb3173c7ec50018b9e400280cc0c101e93e460348f9100d9405e1a285d305890f7e17683dea02b0054008806aa02701141b34f21842a) (q (ReplayFast.packedGroup 6 0x2bc0c9818105e60c7c75e804d1ad20c3447a8083047217645068a73156e2ad455e8a7d02ca0fe43e34a0d94f230a45408a6f141a2a6c51fc3731fc523e609b88f91b4a3ae247cc137196923d6120888f83ee341a202c0130326063c18f84051ae52216442888f11ea11d4481488f88e611c447c4885910e2214237888e851702c40cc818f00263b9407180e7015202bc0c9831f0742308c1d58c291866290c5208d73090a0134202828b147d30ce0cc818f00260e8461183ab185202c477280e7015202bc067801d1e92424c61a8c3306e600e46cb8eeaa12742540588199031e004c77282cd03260bcc18f8ebd1ae6341c0fb909310ee115422c87aaa12b0bcc0588199031e004c77282cd03260c7c75e908f1a0e07dc3d7882b08ba21dc849cd770c6e151c32b508f863e35ca7a4c31f1e6f01346b94ee59f323fdc31b8eb8892f125c3ee8801054e20f43d7882b0d3a117443b4d8790ee1ebc22a87aa90ef1ee441684571081004e0c7831f05e60b4c6b985e1061e423c11c8199032609846c381d304d2072c0418eb90c1a180c2f185e50eea02c40098ee48bb3012404840138bb2195400981168bb30eb443b80fb1e92176243bcf372092140a1b0c3610801176643b850307620ea46f185d90d4d21de28083b7075a21da847c31f05e60b4c2f0830f1ae618348478df503da1962848cc2d04b62a62847c18f03260bcc16985e1022e3ae27c4c8ad116a11544554405815e02a402684050bd235a475c4f0d85e60b4c07a860d1ed1031618f8ebd031e05f406283470092011c00c803301e93af60d682e68e9b393c7df41ef85e60b9c3a68f0d03d707bc0f58d07815e3e2254ec1ef1a0d2a0654080e715390c16319870b0f120c1413e8ebc814f007c1ed80a6a11b18842aa499f82ca12144cf508b82e2308a809c3f709f6404a844c3a71859188e3118cfb0bfa15aa6c7c14104e216d47a68d610ade00446c78ea8a10f057c73d428d851a090a842c1cb05e1341e0f580188cc7341c2f583f08c2f15ec33d831d0c2e1e1c331508391d6107c484508184360a5283fc1ed0539407617d901ca0fb0a043bf5035a06a2e0283dc2df05c60d2a070c4df01c141e678383cca0ef0c941d68670a0eb146c4be5073a0e641d44bd851112fd41d6295851f13e141ce29885170a4625e281ac4df16e53a3601788611ce230b41d18c269cb3318443a8a529c470c34193903489b307d426c81b69bdb0eac0bb422385c20b6c1114cbf84f62a56711824b1cb129860b28996933f0fe44cf4a5b9c1a32fc5d2499f9bda372a4cdce8d078503ce2e1900e80db01c4036804301e526661e9811a8c8718c4321896194b60c1a178c2f11edd14f629e81f09253148c761463585e20b9a197c32f0c69249e21b89608c7f30b431f8c34924b24944cc892708ea267a492c99b124a11bc494499b88e211cc4cd49c1985a270454582531521105e6168a61082e2a52357c03906de1aba66ec021040233727facff51ff708041038bc09feb29144f6c20314551b660ac86d88e871d0c4f64f4987123fea18bc3eb1fe90bae18b82ea9cf312b475d454384963d221eac2fb0a850c6e04c8e78860b0c6c182428f87420a3a063c0c707a91c7623b84fd0e3941c66d9827f1cd11ad635a86be9dd70dcc775506f86e23d4a836c0d120491bc612586f09efb0e1469a438187023df236cc1070926048406886d8a0d70e8c6165069875630a2833c04519914176010820100ad41667598570a0ab09640e04d918b2e3642828c3351861413e0d78eb285270a4c3655049871a17348034dbd801e36f23f8c7f10fea156c3f7477f9e6a1dfc6d44fe3890a05946ea45b18b622d324d1c00f002601b220bc4171859268655483db14e9264614c83270489059e077838b098601c40b382df05fe114422785b987a23bfa15bc9a1132214744d141678b7203bc1c5807109860f3415b81ed20923f8c0b3904e8b7303bc1c5807109860f3415b81ed209216e41d7829ca09f0eb414e504986420cb47484f3f9e7e02227f1c2b71fc541162cd8e469cdb04bc736502582be35426e7c37300723bac6e78d9e939f125432e87c9139e210a7fcc3eb096a04fc2324fe586d639fa7eac64d1fa13f1e09c8d98816f343c0a280b71ee23fe27e1c5911d0d3ede0b58ecc9f2301fc0088fc29f1f007403c4f7983ea13642834dd587f237541ac45438d42150c3124b7f82aa0fdc240847116fd030e21a80c306c203f41ea850700c201940fa80189ec32ff4792c257175d3c4648b89130cfa23f2786c2e505ba03ea2d1c5a318612cde550861315392bee2ce8ce31d2e0f0a53bca7715f62a1a53bca77157e04b459b4a77825e04c453b43058c660c12763c64d0851397e59183db18c539760a084b91ace02042338fa1001e098c7e340b7828a039c1f580b69cb332f46dd4e5784de085c27681da9cab3a5c31c4deb86f2007c06b886c9ba7145c29887e099db0dec6764d9199b609f437bc6f70551363633886a69abb04847c74c9d86de389a552c0271b8529ee22180fc8bbb085c13784ed0bba076c2ab864f05e927b6526837714a51d0e1bd837918c114ee0978aa8812f07c478e834f03b9023e74f853b005e39c443080971d3e14ec0178e7110c2023a272c74309c91d7e1ce8aa88e3b197438e475d8bba13b42ab8fcb1c39) (ReplayFast.packedGroup 6 0x3d405482c10a1a109415b81f10776262a212c2f301ea02a41ca83af1315086605681528187126c26e80150a1a030c0e382bf06a60864114cd07022601841b1804f075e0e5210cc22905e6030c07c849b01ea1dd41c5801504de09b410c828f0849030e1148015018600440198f0c8187137400a849b04521434061857d03ba161e0d68f2a8afb110c35283cb09960ec41c840c3802a13740ee81ad1bea126c11480130682183c17c83251e56030c056807f0a1f04740a540c389ba00346fa8ff103ba38c405882f31b9a0454287850d069e030c2da8515153212045ab8c29093e249228ac4810bb1143e2328b3d208d127e12a8bd68937127c24d428d85e603ec07681ad1ed108a626e828d045113662df837f0a05127e29685290fc9126e413852b0fb50f3e44a852b11c50a3600a82bf001a0ce41468d07035a35ca18ec31d1d690a3600a82bf001a0ae41a283390a1a0bcc16987750bc615c46b986550b0e17541d485028453064c0c7833909ba005400982f306a635cc0fc81ad03f60b0c0e9811300320464070c2d30bca027a00ac2f305a2178c16780ad015e3dc47ab8fbf0a1a004c00a8d7306820c94070824904520f3c2838505051a1364683836313a216d403d89c0879f0f3c20289f313ea27dc33a8c30880b101442443cf98620f3c28a8f3a879f214429589830cea261218ec31d0a2614b42948980863b0c7428e852112f90c764bc853513e508a617982d10bc63d5c7df850d058208a418e8067056e0f3c24d89f10a5e27ca24dc51d0a3227e21e7c9cb138e145c4e442b78e1e208c29285291405038617982d10bc63d5c7df850d01c20b0415d822900ce265418e82b70e1e14a44d2431d99560ecc28340e1859e02b40548323022a0bcc16885e3015e3dc47ab8fbf0a1a038411fc507037f0ecc28240e186720d4c15f807b128a03842b88c2c81c3143426f903515162d0409187a2802b0bcc16780ad015202bc7b88f571f7e004c05882e1153a044c1a982bf057201ec0df80151b42012c11f831d138203844a2431d86a614342e485cb05f2039c38940e186a614341e7819901ce3fdc0708c2d0b961c4a0dfc2cf015e02b41798fbf1eae02a40588f7105a22a740898353057e01ec17085e11a0e06cc18e81bf057e0f3c0cc80e71fee0d1461880e1185a172c611850f0936127c61a450f928614ac4ce43cf857e143417c86a50b9211ac61684df206a2ec454581311f1106fe4e085b5037e172417c41bf819e06640738ff7068a30c4335850f037e25dc2958515140d06fe618850d037e15f43098511079e30d22bec62b0cf226320dfc515037e0f3c5d8450f8a1e244428a88a08a1f143459b86131ebd12c646788d50cfa236218ec353057e0c740cc8345128a0d4c61889c10b6a19ac2588405108912c64ff89fd0cf227aa202c51f0fbd0c761a982bf05f217244e087ee822707d4145401385e60c7c00982cf1f7e0b447ab85e11ae63ae41878113063a0a1c0d980a9015e341c54e81fb06a60afc1204353a0e632bc4fc907513e50c7616782f3015a0c72089c31f00260b3c17982d10bc23ae40568113063b0c741a3421185e6012c6834113863e0bcc00982d10bc20c3c75c82cf022635cc0d980ad04220c760c78d6884230bcc07e8da11a0d044e18f82f300260b446b985e1061e0a1c75c82cf015a02bc0738113042205f46b44211836601247e74113863e004c16780e705f20bcc1688d730bc20c3c0d98f571f7e044c10885cf0a9e0a2e0fd8d0682270b3c0568f71016212c42358c6b059e3a34062c3a51559004e18f80b105e63af400982f9068e23d4202828b1aee3934187830d0bc2179c31682e70226084c16981e3015e013447c8a0d1b4207ec0628757076e12c42358353063a143c37a86a70c420eac2be46f588d6173c2e9857d9b9a21dc64983a1157d143e05884b108d6101c15086730372149c28786f50fce1a9c477891b11fe231c2e7857d08aa328a3f3c621075637344ed46f5896211ac37a862118d61f8622e845910551bd623586a70b9e37345c08aa1026230ea287c0b1096211ac28788508a4f05b42f886f48a1f12c43108c6b0f660f3e22e845913b90c761a984b1080e11b417982d3014219cc058850f129222744c1898512e6259418e84570bf219843c5878d0e5a1dc41e7861512da28444c0450f85e606e428782c303aa1f9c3ef87d50fd21f8c271c5f70ab615f4271450f857e173c287435385e614341a982bf0a1f17242798da28827143c29385210a3e238c4d789d7137a27144ea8459063a15f42fc84128a4f208c29a88508a1f1f943f0851d128e254444a895b12ba253c18e857d08ae17c420943538a1a12c43538927088e0eac16181d50a1e0d4c293897f0a26255a293c5150a5a27321a9c50f0a1a27944bd89c913e2277c1a9450f8a1e149c28d8533138d149e28789530a3225e2287c50f0a4e14944aa4a0d85e60c7c145830f0bc20b4c75e8d068deb1bd430a461785da185a47cc2f3063e0a2c18782e70bc20b4c75e888e91eb0bcc6aa80ad0bc2183407a8f21061d1016179831f05160c3c18685e11ad20b4a145d08f05e60c7c00983471d7a098470c40138332063c00980af0152039c202828a8bb322146144405863e3cdc47c428b85e60c7c1738405051602c40cc818f00263b9407180e70152)))) (q (q (ReplayFast.packedGroup 6 0xc9419d8511089103160ea82cf015a340406241d58186180c00a81d5185501b60c98cb301ea0854016806d13463334191800d04da143a061c2f305a2030c16980e7068a386c0ea8d551b9a06641e6801513b5030e17982d101860adc07e836503aa111428d41d5842e155c2aa81d50791146e0588d5508c91466421883108ea1f221b2c01518550ade17982d3018635541688015016230ac17980eb06ca085415b8555079307e416143658c4e3db4351846a856f08540ea8e4b0aae0cec313425595422d540918b8081870bcc16880c305f20c8412a82b707920d92274c4ed0aad0d960098d5505f20bcc16982d11b9a14440758e1b064a112215bc0c304aa0be419082f305a20adc1b2855703aa0b0a224c4f91862104c4c78c2c8827245448c867b1239101678884050d1219dc481440592321a2c48043658026355406182f905e60b4c19283650a2203f43078a11088a14521e4c26f05850d961798d551b9a0b4215bc2f31aaa0b446e680c5802a031461d425585e60b4400a8183842e30aa061c2f305a20cec10982f306760b4c72582f305a602a46aa80c305a202bc1a0804d002a03f40c181d520023ff43d4822994a6311c1b78c54830706b416181dd03ee1d32061c2f305a20b4c0548d55002637341144015802602c4179850d002a030c7ac86031a26111c22282d31aaa0cec1a283410d421a6c23580a9042637340c1822982362cf20c1c18311c2225428d811311bd060e0c1889f0226148448741838a661464089889c82f70adc76e89590a3a14d44bf417582ea05ec44e8517113d05ee2988a5c82eb2284489851b122104ae191817481870054286801301620bcc2cf80c30c1a0b4c6aa8dcd079205ec1b2860f195a119409585cb03060be459e8325045210d428a422985e6183416980a9073601843a6418381ce038c1cd412b8162167c061860d1aaa0f240bd836508ca08a4202860f002a373417982d3002614bc15f8e3b0306104c280812b0c2630c2095c4f9186232b4286812b01ce10d459e8514825730b431f8b3717b22d4461a8255025622d2209c50d05c2195417c8da10096039c1cb44058c1a0bcc169850d080a0ce40898d72880b135422482f886cb030c306859f0a1a172468a8345067605ec00a82f30a5e060c20280fd00c20d92202c015018618342cf817b0ba60cec17982d30a5e060c28680eb072a012c1b2c6551ae505ee1e48015018618346aa82f305a6004c297859f057e38ec114818301620d9432d84e902f61614339869d082505ee2828dcd057e38ec286832306720cec6568405167a11ac3a98d4902f5141628f851d0a6a2272274c0c30c1a167c28684d509d2112617084490a0913a600a850d01861354179860d05a6075c0e4859f057e16d21b2c3c9002a030c30682f305a60724009852f0b3e0afc71d82290306143405884e909aa0d9468345b58422025c224c5b509e50d960fd8d730a0e0ce4022836508923bb2274c4e9064a1a542c2c2f901ce1016202851d1e4510162c284050b7d147e44a851f11bd16fe4db851f129516164a0851f13251016618861317b208c43fe43c9802a030c3068d5505e60b4c05480130b3e02c41e4840489d320a428e853513091096030849a87931a940cc82f9064a0b84286842501fa01141e484010bd217ac0bd8469099a172c27943c9864a14342c286a50bce13a432883c90b4311a4266442581d610cc2c284e9079217541d984248b0b13cc2b183d70c7617b2202c2f30c1a0b4c0548e4f0029030e00a859f057e08a40c180c30a1a101405781dd035a14044268585033215f4286831d1ef20ecc1a74585907219f41a08c308a030c946b944058b3e0afc00a8183001a08a406182f305a61dd42f084d9080a0c7466680f503320ce41a28501186216842c2866a8b4319f43428a008a0325c429a89c289b3183c0c78341035a3c32202c2f305a6178c2f087750b3e0afc00a8183001a14bc11480c30a1a101407a80fb06720d1406f865509b20e542d085010cd51686618884d0cea212a202c2f30b3e0afc00a81831bea030c2868013005a3da40d68d73067203e422183851ef201fc2878115080a14dc59e89048b3f14bc00a81830586030c0ea8867045114be1148183057207e4148853106a7147c42742919ba61f8a114c18304520ae40fc829106a507e619081f91ae50a4611482b90306143417982910fca215c292c51b10a10a461488cfe856f3b744ac8a030a42261a114c013102a08a415b87f282eb046c0ba451186460ce46568b3c856f0adc118880686c7238c450852112210ade15b83630f6d126e0cc8a7a86c7004c00a82b7045238ec6e68077152108a60c180c3002a14340e381d504de0afc4e8835313f208a41b144258776013a1b1c2f3185a167c2d08c3118460d1407a838b01f10ade0618d550c1a21220c1c0c3002a07440c188488417064c05680f48307005410a818303a20b040e2820b039e030c15b884705e603d4286852f1042341c1b18424856f00540e882c1018630f20c1c01503a20b0406182f3067232dc61e40c3802a030c1058183067218d20c1c0c3002a071410581cf042a0b0417980f501fa02a405682b70936110c21a863506460c9428887b7107e20d43e7818316fd1446288852310de213a24dc49b0a52148c412449b904e149442b42b785e6) (q (ReplayFast.packedGroup 6 0x6cc0618115138222ca08acc310d0a19f448e40c3938222b204fc2f305a2178c05480af00c2038c17c82e10032090c0db40498cea240a00ac2f3001a01947df8f5700da005402483450682027c07e806700c230ac2a781f51a0d027e179800d05a2012419d85e100ca3dc47ab806d088603ac353809f018619c41d990770729030e032809f00da03ac1d58f32813f012400682f306820cec7df8065043e044c7ec404980ca00347b88f57029605b4036860f0092110c21a80e705f20c9420281148093183c179800d05a2179403280b11ee23d5c057814b02da01b400a80490186027c0bc83391dda019c63f838d20063bbc2d0811482f305b40a5800d1eae3dc4024806d0186027c30782f305a217940328fbf015202bc17c8d730332038c08a836102562a742a7412ba0f20e6a08ac885090231e2061c2f3001a0b442f083250cd60edc336409f88261a0c33a8916809300347ab809e801b05b40a5800d080e012470d811501861eda08ac14b02da02c43d540c3801a106c061816d02961eba07dc8cd11aa106c46740c3801a101c0248e1b05e602c40b6814b00ca0b34057806d0332126c21280671a0e071c06183cb0afa13348018ddb08d219442f484011dd1030e0e385868093019400682f300da101c1a280fd00c2146c683400d80ca02a40a58115002603ec073800d064604ac1dc8178801b05b40a5806d00ca03ec00684350886341c0d685010a29003600a8183009218440dc814b02da005415080b1018614bc00640c380ca03ec07382f31cfa030c15c81f71e55030e058801502da052c0dc80490c220a8406140fb809218440dc8065015202bc0a5816d00da005415080b105e603ec0e48e7d03a2006403080fd0672030c05480af057207ba07dc0490c2206e403280af029605b40368015054202c417980fb03fa084c146832101850a361788d728427071468341fd80c2003407e8339042503ee30880a9015e0bcc15d82bf038e006403080fd01f60ce46b940fb815202bc02681130a9e0e5a024c065059a02bc03682f30092027c7ac85450a9a189c29f8345068203f40d682f100c20acc0fe409f829605b43db404980ca052c0b6806d088610d40248501013e0c8c28a409f9ae601260b68013029601b422388d5016223bc21a88f7088623fc07380a901420b840d682f91a0e19cc024812b111602fc20484710e6e1e4475f891b0d1e24642fc845507f501960a5816d00da0054150801301620bcc16782d30eea06e42f786030c1a019424d80f501f60ce40c78345080e10d406f821303c6157404f828d1232222c47b88b3121223fc46a855f0c62102422a87110c8d0a361ef88a311321a14618409f91d223bc44b88f10d0a149a032c11505e60b4c2f2809f0c1a01b4167801500ca018426c833901de0a3428fc1c70031136607c838f1855052e08a8193015a13640a54115822a11d405684d999ea0b3a105c2f3041504560098115015202b408d411580da02c417987750a3e03e4221811508c6054a08ac2f30a3e03e403680f500ce101c05882d30c1a180c167816d002a004c2ae84d9022915760dc82a10a5f0acc061451f802614460c78193023107be1798d7303de3b04161416d802a05b461543c9823e14dc12a4115995a04546fa82ce82db05b42e885c521150bc60d681dc82db0bc417983c91f7e072430682d302da0b0c190888f1ae50bc60b6811f00da004c05882f3042e0bc411082cf093602bc235807b0a22087a1e4c16d00da0bcc1e4854f0c063d5c2238da31c36146e0d6834087930f240b6c11f016205b40cc847508ca0bcc73e82bf02da0ce41a282bb04aa039c70d8433002a2a846b981130a9d10ce1d28c2682db047c058816d086611d4287c469167911d66e68d01059d10ce08f80b108d2047c036801505e610cc16780f501f237341c78a768867047c00980a9023505b608f80130eea02a408d811f05e63dbc6e681c702da02c415bc465167905b63ba806d05e6109468340c58f521eac20f87b681871e843d587a50f6e07940b682ed0bea186a036c2f300da030c1688d551b9a00540628c2d1856174477141d59002203c3f6823117ad03162e28c2a80db030c30486030c1a075403680af057e02b403d82cd05820ae400a8013018a14446b983650226154a062c7a3018a17141218bb3155901b615f801500260bcc167806d1b9a09543d887a3056e30b42af87b8856f3f34615425d91b6238c34288e484ab309c54c813382662c4a0eac60d01860b0415f801305e60754167806d0a6e00340cc8ccd01e9075630680b10c12030c15f8015002602b41668e5310c215c4235819903aa09542e88e9e83ab1e8c062cc2d04ba2a62061c015002602c417980c30bde1824301860d03aa0b3c05080ad018a114c729846b0332218415b8433122623844768915083e0f74396876f0c2a19cc33a82f9064a245a219c4330576155c61544338ae630b43f8855d0f610ade235819904aa155c15b82bb04420c541918325067615cc07e8d17095210cc611850f08ea168c61644758ae630b46148c310a3624f423a89e68a3719d44d3855f13f1143e2b9850f141627ec4d4855f1859143e42e87d31032217c42686830206156c32144498e86315215bc21f0aad0316061860d03aa0b3c05780ad0c06182400980c50aae0aec10f857300f6) (ReplayFast.packedGroup 6 0xe8464740fb88d603ec0e581e503a6220c47988ef02ba225a0f2c88711fe22640ae890283a711545ce84a11925072e48e81d311e103e603f80ad01ea02c4062846b009e35cc17980f9067a0acc0e541d3843e24040db8918839733bc55d40fd80fe02b407a80b108d6013c6b982f301fa0cf40e98d871931071e0e38d0701c601140e5834c83a701fc05680f50162013c6b982f301fa0cf415941cb8d4e072c0e380f505e639f419181d303ca120463985c1048e09d20f2ceef080617ac1db8d070a1601842a98c2a83a711b42018884802b031417981831cfa01fc05680f5009e35cc191809f0a02003405886031eae0b4c0e981c703960a941a186a1002a3d6407e900303d2100c44281e483d30c8c2408d071dde01842f58efb0aa1079623581e51916325c6838061079a1ea41b58c9083cb341c03083cd180e314c24b8c5e802b188421b84810029058645e887d1172232c46488c3118217ec31884730cf2115431781b70f161e34463873b0e6a1904204855b117e231421b86a11c3503160c1807f015a03d40278d730646027c280800d002606640fa834d0ce61a8c3d282f301620c5473e8231018a2344444890d11d6241c4848d57021a1e340ae8771113618540e590830446019c46e40c5818a1ed20aec63103ca0bb47b9876d0e161e2435b862f1d6e05740b08b3b04fa0c22062c2f301620c5473e823101621eec2ad85f70af6355c3c5878d0f1e1ce43aa87710ece07a42d682a70f6e1eac761840b09c2133c3d687a10f661504062423191ae247446488f11216245448c86330bf615ec32f878d0ee23b0c7b98407083e228c07e806711c9060e03f80ad01ea013c04f8501001a004c0c18230836f106c33e81b6830713740588bfd059a060c45a88ab116e229c45288b30c6219d461883050efa32ec65382b883072ff40c1857305f20cea0c1cbfd185a105c71d818285f3090c2e082f8867730c43dc87bb0cea1eda166cbfd09ba0bcc3018f5705a638ec3d18183185a15cc35082a5869a039c313423180fe02b407a804f013e1404006801317fa0b343018f571c7608c40e883d50676229444882a7116108c646888c3115e08c415282a317b6241c2a5889a859b2ff405882f30f623efc0e88e3b059a0cee0c18c2d09da0be6550824d17b50b3645a88ab116e229c45288b3112217e433a83050eda3dca15fc4470a8a3d6215cc6d5115904362fa85f9123103d60c98f6a815b003405880f5021a064c7d980ad069a364c659410d81ea218408642b785da186207ac04f1ae60c8c18a809f0a02004c05882f301ea18247d98f6f0372388427c86570ce61a7c34d869d0c5a0afc16682b9056e220c45e88f311de23b444b873103ca0bb415385310de61e32166c903118223a447f88fd113217d42bd8fed0a623dca15bc0f51f660bcc7b78e2109f21a7434d869f1ae6013c191809f0a020ada15fcfb305e63dbc018908500f50ae643f88d901f6235446984730cc21e343b889290c3a23440e88892856f0bcc7b78fb3006201ec73e90850f6e17d4146c7a50f7607bc3da87a10f62148c30b40f5809e140400680b101ea0d340cc8193051a0ace3d584071c36385a146c34d032602c43d5834d0326066414687b91c361ebc22a81fd19310a36073810c83fb1a1433c891a81eb0d0c0fe807f01e909566118a3d06de308207ac0f51a01087e480888d08e6247210cc50506c5084e3d887b70a561e82105c20b0a5a37fa105c9090a6a226a0fec07f068603d4086cf3d059d03d6056814c80ff35cc1918501002602c417980f503263ecc6aa80ad041603e42f186030c1a0b3c016810d08c6086403f821303fa3e1484541fd87520e2c0fe421388c6084c1c5838f086a12040618c95073a3282086c00d01ea082c17980ad032603e41678d550c1a00b4301834d1f661a9422184b70ad60864086807f839601fa086c55713a20432109c9a3023907f62868507063907d60cc8fe083df1ebc3cf84730f75075647f88cf120606de30a87871d7d05b61e788dc81eb004c6b983230231013e6b983230026047c08c80b1001a013c0cc834d0d3e03d46b98125023e12dc6cc8eec81eb047c287404f823e35cc19180130162013c07a8cad02da0ada0c1c25b049e2a42092cc27169e04945bd416d9d0a03d602780f48297047c29b82cf0232019412a851f00f503d616782f301ea00b408f807d0791013e0278115823e14dc1678f3d04a9038608f87e110ed013e0098501013e35cc191833d01c2039c70d80e3023e32b4058814b07721204027811502da05e468c85e9076210020bcc11f102e20b443b885b0206106c5b8416d88b230c45a9868502062052027c481015202bc17983b1009e3bbc00c85e505a2071c7f581d48297039c08f8cad1852030c65485e50bd2194c0a5880f10561f24420810308ba2d4a0a5c11508e6217440c882f0206106c5a841158f8a1f3c3e9841b08ae19f464c40c38a32030c3e9846f0f8d038608f80b108c9030e2388473106d027e1908d7280db0c840fb8d7280cb0bcc05480e0802b2214639400d86ca005415c82bf05e60034032814b02da01b400985cf013e126c061860f086a039c17c83250a29030e0a5800d1ee20bcc036801302da019400a82bf0572173c2e8809f093616ec2e282d10bc23d5c23a80fd07260ce41088d730cd6))) (q (ReplayFast.packedGroup 6 0x189207ac2fb0d4603d2066c32d019901b6180806c81f3180c17a40f58c0210ec31340e19a4215ba062c2212005030e756856e816314342ba86730b26197469089d3140a14742908a091a7e2622056c48d015902be138856c815b0dcc15840a9887a10e4356409f8cba10c2048ce03197a377a03fc03d0f2501b6222862680cb09fc79f4063807a3cfa030c5d12085017e2e5856e809f0a443f2404d86a6215a025cb23155e04b45c940498cea1fda00ac015150614ec53a4015802a2c740968b8c802b04c457b401386460c84048400d802a01240f582cf039e00340328a9c801b004c00682f3002a0b84288834680930bcc0068015002602c4024804d0c123dbc3ba80af01522ff4170834701ce038c0c78193195a06b41a4869d0d361a3c0cc804f0032012c0fd858900be30a424084011a023e7c2f4865707560e4c274817b0452308c55088250b3a2d6202fc46d0806030a027c1f70031013602482f3001a005417083470326063c0cc8349002602c4235804d0c063d5c35082d3195a013c03080e100bd01860d6888e80bf017c5a981030f7e1ef415387cc80bf1f5c40982a70ff1013e0068bfc809b004c026804f102e004c40a804900261f5c179800d002a0b841a381990026203c009800d05e600541708349068e06040c7845d0f8217e4339841b056e1db43b787770ea21cec3a484a7094a11cc5fe82f3001a005417083490ce6078c00988190d2a204c29885a5054e167432087f90bbe07e427f8810809f0134179800d002a0b841a3819900920d24339818f009e11742fc86310c8a1e0c3be87850ee21c2c371805f05a61834031806d00c2248c7ba893480db0034179801505c20d1c0c787ce80c70c646a04061856e186416b830702061ef202fc181014204d408187bd0f920adc3e7404f85e6003400a82e1068e066442082f3001a00541708347031e1f440248013001a0bcc00a82e1068e063c0c98199016211ac0278cad01ce05e2027c00d05e60054170834703320452026c0b1105a0bcc006801505c20d1c0c98199016211ac415804905e6003400a82e1069219cc1a38193031e004c0588459009a24cc4dc8319020618c41838b530e1a32b43c282d30bde1912026c04908b20bcc006801505c20d243398347031e066400980b10be201340278bfd0406081c5d88a431b4200b4071814a809f19cc22c85f11ee61dbc39d864510190136490894d0632040c31889610c890126179800d002a0b841a3819301621eac179800d002a0b841a38193033202c4027863d08d6013402483490ce6063c0c08013021a017c34a87af00c21edc22a841b0c2a1dbc3bb873b0e92129c3d387b50f3e18c41e084710c821ea43d685a5086a305a030c63d021a19cc0c084550f6e106c30a87470949017e3d787b70c7a043405880f8809f0134024800d002a004c17982e1068e063c1a48193033202c43dc868f0f5e05740b0404d80920bcc006801505c20d241a3819303c6180c7ab86930d421a6c16981b9035a02bc07180e71eb201341088d0700da013c15f87b90f6a1e943dd87b109c61eca027c551200e39f4276807b00c221e451c90910f4501360d6828a80930bcc006801505c20d1c28680490c063d6407382d280930124179800d002a0b841a381930425012628682f3001a00541708347032618347df81c903ae0b4c05480e301ce3d6402680491a0e07ec10c83c7073101262868f59022605d200ac5011ae60c8c027807f015a03d400a850d0092180c68989270d461452024c01500fe0194006805f0091018644a88bb11520a8c5fe405f8a1a0bcc1128d0500c6017c70a4049802a01fc05680f5009e084c03f809f002a14340328049018a01841af83c707290316179874c80930bcc30682d31cfa003404f81f500920054286807f015a03d402782191a2a33f4214834d01c6039c07e825d0f6e14d43d0409f802a01fc05680f5009e0bcc04f80fb1f7d027e027807f015a03d400a89d102ea1434179809f05a6178c11f409f809200542868501001a0bcc04f84251a0e0d747bc409f8d4e0d3407180e702550126006801505e63dbc3ba80490a1a0714682805f1a0d012604f8d73009e01fc05680f5002a0bcc7b7800d018a012407d81830646140414687b681f714340e8817514be13540df4049801a03143ba801500fe02b407a804f01621a741a680490ac6119427c404981ce143417980e30456082c0b683c707350056179800d002a18243ba80fb0092060e03f80ad01ea013c058815d8f5617d43db40fb8d360a92048c03f012101260068015018a012403f80ad01ea013c6b983230a02004c05887af01f307bc3d3815d0f5503160cc869f06990126027807f015a03d43db40158162004c2808d730646013c03f80ad01ea0bcc0c18e7d018a005402488d111122434475890911f611cc08681b680930054062807f015a03d40278d730646140400980b1038e03e425881cb03fa012447f40f98162013c03f80ad01ea00540e380fb01f1071e2f985fb11dd03ee05880130a0235cc191804f00fe02b407a80c5002a03ec0b0c7a703de1eac3db815d836e1eea07dc40711d217ec0f781d481f3005405880130a02027c6b983150646013c03f80ad01ea0bcc0c18e7d018a058400680fd01f2071c07182d104ee0d342f786a70b82171c11280fb1572) (q (ReplayFast.packedGroup 6 0x794606905d0d7e347c392835d092631da1aec3c30b16379c26e86f117dd0796326827106b9004e1c78f190d5a35fc00981e481d3102c5bd83bf01d23b4c157808f14310abe1388ea5077e0dbc01c82af011e2b047138d1f0e4a0d6c57342af9d4a02045928c7702821b645b340e988162dec20b80e9054b128c2498c7881d330bc1578c0f147230246038bd3069a0a944308f13071e06a440d8b0901d22d32157c59d083e0f0c1b48c31066a10941ea8cf70df21c043ad82af15be03bc6d342af9afe3c640ff8249055d10965288a3704fa150c37e8da6883f1c8c37c83d58a860f5451b441da0ba1674779441786de00e443083e0882730342098c8506ab0d5482e44138946124c652440b96f6102c2098ed30772285a209c41305ea30aa209c4a9069a0ee414c80ef15ce0a9425189aa8817102c1df808f15a9102e01c836f1b0a2dec1f082f517d6302463e84098b3a04521f0c3e1181e2c2460684059c4e0f8e749835a87c30f842518c3087c3417468f87251de230c217ac4a90c9a0f842e086210d4e0f8c17a8de681d3009c0744401807a32fa1f9c36f07e50fee069886a87e712840f083c307df09dc35c43df84d615b21aace931de103a6083809501d21b741aa86b287ab044c5eb8543185d0f46132856e879700f41e543cf807a3d021e5c2810f0100360068db48793088474043c7850241921e0caf9171e02541ccc41d1bdd0d967e886491a5a11921b1c36b0916266c70043618e461c8437c8cc519b60024671435f99ae057206dc039198a1c5404485ff1f2d003606d800c822b09f4100824b02290d762e4856e86a72b345db8bc50c722e8a11dc5a71a55032660b8e8d156d02ce0a48ea5013200bc7288117063605f40e980c11b92032470980b3047635621a5c46d02be273a1a4c59120e10d0e74b90868683074c707817c867b0cac1db870686770dbc66e433186f63c0a196ca6d040628d218cc3a718150c567fd8c1d040e08145d6430d848219647054309873a31ba183c23519010c161ce8c0485ff0e7462e42fd97220bee2498c7285f30e7c52a42f7873a31aa11cc23905310bd63338d2e85e72e640688b3485db153443942e18c6e0b5a16fcbc117a213f45e442d7863e0c3a168c299064e1dca167c15f1ba908262fe8208859b0c947f342c18b8a1772097c12f1c690afe1308bdc85770bbc18f834a857330b424f8a98856f18ec69742b3873a2ef2158cf1914590a9e1d08c0085372ff451e8201175d07ee198829a81df07ec15380ef05022f4a153cacf04fa2b4a152cbfd066a2dea151c2dd12d10a561d28c0485233d8454c428d98fa2fac1408ae085170e945c64277998a1c5480f4275803a21b212ec1a904021aba11fce0d1cc23b2a118c04500821002115c5e520c508a62568d0c844b09bc02f4223842a01c210fc2dd05a63c3a10cc3a518d1084e1d28c6e84230e94527420d87522a8a105c3a518d5082634d80fa83fb1d0c525837d189d07ee60680ef15c907d627b826f09e507be77583731c521c7a066c2fd019907ae3058662813b010404e410f821e36220f2c2f705760d1a0e8c03901ae01620e6c64d0b9227820b3c3ab075231120a8c25704962a4a077c27b04fe2fba065c151185a03bc1c580710986032c1f783cd03460b040f585c70691054607784c3071601c406583ef079a0ea40f58da100d600b476c81a3058240540b385591fd215641d684c307160f340778071019607ac29e838b01de130c6de83cd0196068c0ce807107de0b046d08d71039a01ac0168ed9202a05446918349061a412434e86a10c76118c07f844f07a20fa426d85ec839b3b346b583490bd2178435083f308a1032e261838b079a03bc80a807102ce0ebc06583a903a2113c0f4854b0d42171c80481a5075607d40f781cd044a0b84021817f1db204ec7f481fd1531073606581ef071603bc03884c303a20f34227854b03d240240fa83ab0d4206941d485bd0a7a1a5c22586010d2240541d7820d03ca05a431d81cd09b617b41f183e5023e07ea0e6c38b01de01c40f781cd1e3241820fac2e504123b520f7c4c307160f340778071019607a42e38c2c8197032c0f785e51dfd07be261838b079a07d42e3908903dd07f608f81fd074630145f3800515b90826016822483df130c1c583cd03ea171c2de900903de10b434b86a10756364c616820b02860822105c0ef0986069410581391531082e08f83af075207ee0fd83a316bd07ee0fd81fd8746310a0fdc3a318d2301458e8c6f15ba07e604a8f4e83df0e2c26180cb01de07ba0fac0cb09860e2c1e680ef00e2350c0f7c5b908a107ae26183cd05c20b8c26281e91dfe17941e88d4308a107a62258d45089d079618f83291d2103360f680cc83c70e340ebc5c30799049e0938b4e83ab17a42f083f108d1074e16f82db02f9074617e82ff089d073e10080210219072e24a902883930c8c0be41c784420a520e2c27100f5029e04a80a6837f174480741b784ca381a0d6c25917f9064e12c818f8402040a0c1ceb30add05ee20e8ba482db07b40b6822a82f30e845c441758d020ab20b7c597040e3d120b6c2db0539058627e827d0ec905761358240829713f413e816e826b1b24044412b8b82381208ac6f70a85044e1358f18821b00dc4ec86c919c5040e2c88f4481fb0ddc1e140fb85f6) (ReplayFast.packedGroup 6 0x347c1ea429399e6055c14943cb89fa0f2a202c7271e050fce51684df14a90f8e0138e9a87ab2c0419d8a1a87330e543ed4393807a0e621b7cde103523e9a1aec4911de10d6e2488354868f38dc2498cc50e423c0a18bc149005e071451c42fb90c21cca17ac3171a9a3822178c01f035208043578095169d0ad61358cd720b10ac61358cd703050abe3ed820713d90aae5d78e2d14790a961db8b60852f073c13bc115159d041636d810484870e7c5714237873e302a0dec59d0b5632120d8c1dd03b60bc40d880f90a16154c2a783691f05069e0d38236831725d463d4189873a31bc2ce8c0481472a64049c73301260edc0518b7b037a30947f28c2881b72fb452a81a910c23c4c5918aa516c9028e1cf8b7b037a21840518b23007a0edc63a90270d961b3436d8d1f020e32745b28f1314a9028e5d78c2b01b600f413b90270d961b3c36d86e90312028c7698d8f1436041c51041898b5e193425b82428147057c2498b13014600a451e40a3804e0f840c4818b023e028c7c586bc84ef0edc61440db876e0dbc01080db18e640940688b2081b700841b780db204a034458940db8b5e0dbc1db803d163e38e40688c9d16c2354435c814102aa036c7ea87071fa5090e6f385b709ce19946968eae837b0eec56a40e995be1b645634093873e004c61640699cee2fb2009c73300262dec0498c2f00d203a41388ed31d4a03dc1df8a53149a0e4c50d85c509420dac7f280d314a221a443584ab056903a601e8c2509420dac57d8bfc80d32dec1df805106de01a41388ea501ee03a4010824300a20e4c0de424386de38ac74983f2837b00f458d8c611c4e03442e286b904ee21aa074c2711d4a0dbc028803d077e2eec074839309423f9406c886909562efa034c36f00a22dec1df886101ee01a40e7839316120bec601406986de01a45bd415b80223d32049c01301262ebc0ad81bb9da628f20adcc2b16f630bc04283bf03ca056c1358ea5147a00a47ce8f4d023e0f840dd8c0f169a128c67981571ded06ee2ce827f19ca1b4438282ab055a2c4c5a781bd0376370a0adcc2f007a021414c80ef19961b443b1815a83cb0bd41de415b82b6128c2cc8da7069a0f844d584a91851056e5f88c0f049639da049c013007a2dec1b7815b00420a5c0f28093054a09c4752836f007a2c4c71380d10d72347c8128d5110da1c5413b872502aa09e41ac835b0786090c1fb8c7909060cf424042a584e23a94010836f007a0a945938b071caa0d6a152ce2701a2347c784872506b62fc2049c2711d4a00845928c7d012638e406885c51f922d9c812814118ee12a46f9409380422c945f78e391c4e03440d48b670d763544005814101250a5e1b78297039e2ff214bc03d010a303482e86b9198a332c13c835f01dd056e1b7803d178a01a413881e51d4a2f1c2028b0080d300f45d38ce510c21b347458b00802730b45bd801300d209ac75282a502b61934095856f0b16172414b82af1e32294a157c36f1de60d1a14bc4a109262bac1dc8c9a82b72dec1df815b052e12841b5826b1d4a044c07b8a1914360e4c1dc80d3099621a214bc1131499056e1358ea516f60efc028836f007203dc0ad84a101b20e4c43482970995056e5bd8c6715b6128c1aa815b18050a967528bc102562f141588bbb06d600e4074406980262dec5d782a50c9a0abc13883d5184a0dac1f1802906ba00fc1dc8c2f18560dac2e0856b18520fe403483fb8b3a2ff2034c82510661524201806887c7295c529827116f6170443080f7077e28e450d83930b3a0fea1eac2a5055e09c41248b7b06de00e401083d5094207846db86bb0d72347c37c87150e4a3e5c1e183e3083a15e46dd8bd287c701445bd886101ee01442048c7687ab09c4632886107c61aec37c8412855f3c641df83d5055e0f5475280f716f60efc1b78021081636dc204808f15bd102e0478ada87ab3a9407b8b7b07aa293452b8a3914a628dc50d859d0b82092c069886487ab2dec1b7840b0042105c6db83d518ed105e75283e30d761be4632841397ca150c601440b9d4a03dc5bd840989560efc1c98c250942036443443e380720dbc19d8e27161d0a965bd83bf054a09c41a6835d0772132c1f0881d09422ed21f0d05117f90d7656d836b15a62b942ce8e8f0e461be42a18ace855f023c7698a18854b0abc5bd82a504e2105a152c03906de2dec1df835d054a023c570435d80a23a9407b803906de2dec1df82a50b8a0e4c0478ac115ca2b9c56d80d31fb90bee0698796854b3a941f040e997762f1c58083e31f35004e5bd801304d603a4152812b05f6044c52942fb84d619342b7858b02560794752836f052e0d1c68f872505f60f0a1a3c03906de0cec7138b10854b0a9413582af9e3228f2152c26b1d4a2dec1b78039052e0abc2098347054a10721a3c03906de303c1ad87251a3e389c584429787722b52074c26b1d4a2f040958b01178a2f1c0898a2d06de00e4202401396f62ebc20580e90c9a12dc1a38297092631cc31085c115be004c528429783ca30bc25b829715c230241ae836917d6294c13e8029007e333c400435d8b3a107c1e1434783ca2dec1b7803906ba0d1c24983d5980e10245f4434783ca0a5c20e8c08852f079425b864d0c42170435686a71bce0c94273834705ba142c14b883d107615e4400435d8042))))) (q (q (q (ReplayFast.packedGroup 6 0x21c01c8cc50e4230946158d9b16f6021401483bf043630b40f2827309da30c425181b0810f02140438c7d18f62c845b18ce50ee6055c04a86cb06060412049ce211859021e0d782670052086c0ee8d6f09de0b4c10f82db053a090202bc01306da1ccc03a8351004e366c0518171198630aa01cccf31bc22d1a013c6e100271ccc0058f1300ae009c399800b02820bec03a835100723884009812916f6028c5848a391cd63032009c013004e2b4a02bc02700260eec5694039846e009e399800b1e261ccc00581411e7a00e4399800b028201d41df8351004e015c051850d044e021c2ed864d08ce120c78187251a3e0aaa043c3bf06a214341ca85a912ae080c7fd8a2c80af1ccc1df83510252021c02b83bc804f002c03a83bf06a2024c0948027014500e61dd803900261ccc00581411c42090a01cc73300163c4c1dd801305f60edc01c8ac115b62b7c6e78a188073002c3998093076e004c0a08fd514322b3401c8ae706b62b7a049c0130485015e0a08e11095a352c73c816b018e192c08c833d05ae1204217819e80272ff4399800b028205c4710855906a2015c04980291b363e747c58013049216a47a98bef079e080c5e2409380ae1ccc005814102e238841df8351012614347a98227072a1f6c28682070659024e399800b028238842ac8085077e0d440098087012610045d7409397de2e8c0e78a36810f05041358d611f6e0ef202bc733007a0edc04380571b362dec1a38c2880af021c0b8800b0e660edc0a08e21007a015c06d8347012638445bd40db807a03a2049c03d012637843668cc51a3e1c8406d84911e05024e51b8ba306b62fc202bc14100ad021e0b8800b0e660504710807506a2028c70880870b5630c2043c733001600f40a08e2106a201d405180931b360edc04380e997d237843668d1f01d1021e399800b028238841a88075014638446cd803d010e37843668cc51a3e1c841e1849101b5021e01e83630e66002c0a08e2106a201d405180931c220edc5f8849107861c846628715010e022476b815504f213ec08b81191ac21c1c2c485670b5e119c25c8bf681d3294482e8bbe81b7296482e8bc6818f3edc256816b0232031c726848081ab06bc2a3877302220c2c05fc01900ff010c14e404781a2007c812400b873e05d467a80bf02ea002c03f873305f6011c61680f101b603545bd40db87762b12023c17500fe1ccc03a8351008e028a05fc00b00fe0bec05f8b7b02c6036c06ac0d515e9036e05f8b7b001601fc17d8af5003e034481282a481ab39ac5b3404781e22d92005c07f00161ccc1df80d502ea036c0748ed3008e2b22074c08f1429036e0ba8cf502ea1ccc005807f01aa2dec0748ed31e0a036c5a240e980fe288206acd9b028e287c70f8a2480ff0e7c61681ab02ea09c4769816301aa060439983bf00fe03a40478ed304e201fc09081e79cd62b92090ced304e201fc50c40e99da60eec1db80e9143101fe090809519e638e41c986cd198a1bb4390807f0476295c1db8ec714d106ae0ba80d503020bec1df81ab011e2b020d5c16302ea09c406a873305f633cc3668cc50dda1c8403f823b164a3b1c618417580162ff20b1c0d502c60d440c0807519ea028a0b1c0d503020d4403a80a3001625d460540d596f602fe00587331d462ff2049c26b1741002e1cf800a804f14341508395044e0aba005c10b004e002c02883bf05420d4404982070a1a089c1cc4027969e002c01380bf01aa042e4ba8c2c81ab0d445bd809301aa2b540858f2902260ee4528410b8926101408340d595aa2f5c1a88093147a3c641dd8249175e16a40b08c2e817f009c00580bf05f625d459140bf85f6286c0148ac1017e335459140bf9e3209241a880930b520bec58383bb16020584592402780162dec67981570d961b6c6e282fb1625002e1cf800b16ca1ccc0a3802700af09ac0404027804e1ccc0a38e210016015c5a182f1168d015e3998057028e38840058d9b05f62bcc1dd840880af009c39981471c42002c5638b471efe2d0a013c7330016366c510400b985a0efc3998d9b001614341a88395028e0a847108227004e002c3998147077e366c2868351072a0a842868e21044e27b43ed4027840e1f6a005c7331e8630b41ea8733028e366c00583b9174209ac1dd8a3d175e00e41788bef17d2384420e849117e1002e1ea8733028e366c0138f8b04d6004412082790306162c0058acd14322b841008039067616bc09586bf15ca2b9c38287630b0605d420e400b8e6609ac0a38f8b00220914181824104f2006c11780951b3600f466586cb0d9a1b6c0058d1f0dda3b5c1ac81e709a6042c05f8163147a0cec43681ab01aa0b62013c3d5012a1ccc6cd8057159e009c566405784ba0f5404a87331b360a8401e82971bc21b2c3668d1f07c628b400f829b00ad0a5e5d18bef146e167414b425d87aa1ccc0a38d9b06ba2b3c56680951b36009e013825d14310d761db836f174637846628bbf0e4238441ae8bc686df00f404a802706de009c5f4840b146d0f56399814705f60f547108b2287ab0bec591873307aa2e846cd82fb04d60eec5808409960e286c19d86bb0df2150c59243d585f62b0420482fb07aa2c8a205c20114c10f5639981471b360bec7c5826b0022090413c83d5199510263998d9b05f62c1c6f083d58d9a) (q (ReplayFast.packedGroup 6 0x124c59386cf0cba3c52047c03702820efc5c98b7304e235847ea8117172e055404787690b8a1b345c88d1f19d9041e034802f0762090c0838ac1158e2b2c36c8ade820f00dc3b486cb0d9a1b3c36d8d1f0dd21cfc0ad8dcd023e07140f280d11a36041c0c3836906f60b0417e41e596462c7c57a81cd03962c9a0e2c3c1167d056e5bd815b177e2d0c36c8b0082b700dc676815b18e62d8c36c8b2082b7056c61486d9169d041e5b2810718e9056e5918b1f15ea171424981cb1fb62c9c32d864d096e3602034c0f117422b5467a824904c600dc0348bc2824b3a741ce839f024a2b5401781c5184a00bc0ad801b003e0d6c57c826d1b9a0bec2508f4d023e2bd40ab81e482b70de4017815b05f63544436815502ae0d741408b671902050407c435d82aa0d740a0811701f2003c7c68bec86bb0ec4121415b86f22e4c57c8b9504e237ac06b8f091aa209e45ba83b102ba056c12141c5877e03c46b38ba11902318c77a8b230036098c06b8f0917d900be0178149038a30b2092cadd18de31b462e8379024a2c7400f8deb01ae3c2413c835f17cd0496138814300f604945c6905f16be03640ab8e411cc90d6e010801f16010d6682d814e86ab40ec31440c195660ec4060435388be3aa2179c1690ed107960f28186854b0bcc06c82a4868f3424694433d877e0c7e0478c30829b09c47388081005e053207cc2711e59021e13c8281010d03562e2821709d203e472b40bf863e0c8c7e040ab84e638840168547035e035412782d1029a02ac05f433b9d96398469e432d87622aaa126c24d17ad09f6568827d15e1096e12d8c2c865310f47574325864a366c74f43258e66308a18dc13b0ea508de0778236861f0dc43bf41338266309a16ac2d51b190c2638f86d31dc10c1e604837718050c0e1ba8ec885f7034417d42ff896e0d9217dc0d91635063e5db8ad7031e312a178c123169d004e7cc8033027e0c6c00942d58d5a0c9435342ab80162a8a152c0d715f9056616e829c8223080c26f9054814f044405341198d92367a061c38720cd023e0478c288183023c629808f055502961fb84fb06cd023e611808f014a0a8408c8673069a16ac40f40a582322dea047c30305e20e8408c867302520bfc32e808f152e2ddc17d834d07c226ec6f1847f12623f4c0ac8b4c811f04641d082f10606029417d808f20ae09c406140a5825204641d082f105fe1974181867315323b4c1388ea501c2029456a8a3d1626057c068893f10f6074c80c40a584e23a94769865d09222b2c5148af9054a2cfc0a08d611b9a245c2b681170236074c19482d502fa26d406080a510f50c0e17883a1023204a42cc82ff95622e546068ed304e2295c7528b250db23aac5b342f1823219cc26482f105f7124441e42f18252166418442e782aa3e641214119984604641da82d780163082169c00b1d290b3e0948c2e8233308c08c8c28846f0a6440241199d3a0464399823715aa366c2cc865d147a0ac613f80371e7108de11b8bfc82333a7414d823702520ac45728129181a2f142d58d9b028e124452b803704020d5408c837b06f22fbc63e8c651f8a0f7a158c12906110abe31b8d1c85570e84555423782523a7c0788e1f1da604e40b582af046e314c56c8c5914962f8c5ae803705020aaa157ce9f0ce604a413880e1185230bc2cc8e46855705948148f5101190a965d28f5120510a6e4ba8e9e852f09a42b7424f85a241fa0ecc24f03b2215c33e8858849f210c41f867b1079009e09c80268297093c0a54161849605820edccfb03b507461b981d0816311b4058414b8b22052a0b0c59702c1099e0948dfc83a3007c0e84195832a01c20bfcdc902fd097641288270a2e208a024c7f300921fd212ac3a51885076e68983f503b5090e1218adf171e055c5b0424382d22b2c0ac8ac6846f31442438c5283b31a2c33f885c815702ac00781d884532a7c611421f84962f5a09ec0d1006e39b203dc02f027a01ea0f3c5a906ee3a3a0f2c6e70dca1b6c6628d3683bb0ddc17f4129876604a20bac17505cd06c60228f7c825304a461041ab89320b3a0cfca5107f229320c5c13b1b8105d6015902c82d709ac15881390101000e1c9874f000637920b4c15f1a65058e01e90051bdd053e011812d198e38da094c00b184504861b88e7e823309ec1258f3e82231b5c6e5404d809a14c429241059fea2ff205dc14f017503a65258ffb182a08145d540cd8342069406682c481b70e3c31084b71b5d031e0968b148147038c6ce807107d60e42049c2690ad9021e2a38a9280af3744759403f801e3aa201cc1450ef608a2009cdc902f9002e1d08a99002633d401f803900260efc047808705f61ccc009803f073e0d4401c8b7b00ea028c1b68d990016015c50c81e71581021e17d8733002600fc1cf835100722dec03a80a306da002c02b83bb1b1e090a02bcd9906a2021402b80870d9a33c40aa8117001e3e340e28353060e2952043cd1f0dda3cd45928d1b14ad015e6c78c2c807f1ccc03a8351028e0504051836d001500e600987331b320bec1df8351004e095400540279ace003c04082631cba045c08d8ea902d20754187401397fa004c1b683690e6601d41a880271b36028c1cf803915aa00fc664818a80730e7c399801306da0d4403a80271b36028c5bd805706d60bec049811f0282) (ReplayFast.packedGroup 6 0x1dec686400780760e840b8803112ea00bc018800701860aaa003c007074201a2003c00700de05440178c09055a16741d8838503ca31ca034c00700de05442ca80c100d20e740378151001600bc6218c0507620e140f28c6880d305c40188e21023e09cc037806902a2002c017802d010a3a947a6807b18420ec4095407b80162ffc1d8887080d300c404283bf02e204a402ec2790a8e03ba003c3a100d20bdc0378151010a0efc094808700ba1c8466280070ebe02ac03d80ef031a022a003c15100ba2a7c055800680bb165407e81dd0785001e042806f077e04a407781510e4233140448001000e1c8c02e8c27162604bc61240fd830212746b140ab82e200c40378151030200bc04283bf025202aa034cc2b010e03f42ca806f02a200bc018802d1e9a30942508377078601a40c6c157169d03f607e859500de05441d881c081fb021c0378151001600bc018802d17fe0aac6208f4d03ce2d6c0ab8068810f16540378151030200c40b8824904e609a454b80fd06c22a4a037c3a102e200c41378ddb005e05c47698151055601140188087042a0604159818d07620e140378aab1c7a124c0af80cf01161b4436787630dd2061c6d38015039a2aca0c6c02f02e23b4c55682b302a20aac0188087030203f43908cc50116057c1964151874205420c4c54716e905461df802f064a00c40b88975150502962e48e9880630efc0948c2f077e02940a88031025206220a8c0a502e200bc1df82e2814b0e8405283fb0061029601781711da6054401885990b2a0ac455680a515650546018859d02e200bc5d38ed3151900c6018803b877e0b3a018c03100760ac40178bfd031a0b5c095c38503ca30a2060c02f05560ec41c281c2806300c401d82b101820c14169839d18d207948438369198a1c847478c5c818300c41d882d280630e8401d82b1030202141df8129005e2ebc16b80c1070e0ec40e1803102560a640778151069a0f8426589aa82a30efc0b8812902a104ae018817103020efc1358eab0256090c0bb834d07c2132c49740318302128401841c3952e079455540c19856063416b80c102e207040e183c30e461be40e2824904d6362c5eb41c583020214755824300d1070e1b48377060e079462f40698e421cac66286eb1cf601a460141c183022a5c07e8343155506361d882d68183060425083b1006100ee01d83bf02e204a40c6802e80770e840b882b1005e3b4c546803b0b8a0aac1df8a9f0182029601781711da60aac1d881b715562a4c0af8cd1049204aa01dc2fd005e05c476982f91566128c55682ab008a0a842ac83b1070a2aac0af865d014a08ec0e2873d0e821d1437787630e321b4c6d3857f007638dc14182850a42144c28e80090002070c0e0868d05d20b6437f8e2f04bd029639487210ec61ac405242fd805e05c476982f9156606041df812905fa132c1a58aaa85fb0ec415542f9805e05c4769875f005e05c476982ab036e2a4c1d882f9155609247d740fd9aca03f455342f99c0e05c2066c345019a3a62171ced304510ace1df81291562165455642b196f600bc1df832482fb05f47cc40a58afe029423e41118dde0442156c00b188d01a601780291d4a3d345848069169909f60a0846684ef312c01e8ae484db0b8c7b142678c9a12fc231424b82ae3a2211bcc1119122fcc0928bc8843f07fc15641e5892600bc843815f04fe1b4436787630e7e16048098478824b080c09241bd869e386467e402f873e0b5c0178a3c82e706bc13485710c9e368a092c1a90496364208ac2070249039e13e827f04f62fea017c0e7021600ba018cc5f09262e2a017cee7077e00bc15083b5006204a414c80ef02e6167411b83b1074229c4555803701123ce41ce86d1198a196c32e8aa90e0a1c84559864d0b822ab41bd820706621ff4156848307360ca435440e7806200bc1da80e702e200bc15083bf025203bc08a8acd178a00dc044859d0d9a347c0de8ffb178201946bd82491e620d6a0dec115077e04a45e2802f0b3a0a841d881e502a3170411b4115805e045415083bf025203bc5728bef006e2a5208ac02f0402167408a8acf043e3d12073c3bf02523bf4100815102e616747a28276806330b474e802f05420efc094826b076a3cc40738031035e151c0acc24f05a2056427840e7837a039c01782a1077e09ac1338fbd1d563e42073c1bd01cd049600f810c81cf00bc1df826b1e6204a40738124837b00bc39983bf02520ec4135812b185e0efc09481bd15aa30a40ad8c3083cb06f45668bbf178a05fe5e3815b8cba0ac2092c35b056608041ce8add021a31ba073c37b05ed02d60a08ece802f12e40a28d0f07d6039c05b8033016a06743b08017064605fa083ce67011103e61318ba080af05147cf83ed1a960f9c3258056807f0504739803f08cd00be0178bfc811f307c1408bd4805f0efc094802f011e0e74527810714a20e7c52a831714360e7c52a827101f23aac51040f994ae0e7c52a827101f228a424984310cba381c52c4107805e002c1d88a4881f303c417c408f805e0d5a034c1571ab900be1df812905ae0ed416b8e9d073a04941cf8c27185e00bc034810715aa05046e683b1011e056c07c86cd1a3e346c1bd8c2b02820ec46168fd50b8a0cf20e2c4931da103e63b48f8702aa03e463a415b96462c7c7ea8f8702be))) (q (ReplayFast.packedGroup 6 0x6041d5817701a60364121879481a7286c069879502be055c511412580b606042ba80c107520e346cc8f191e26062c1d58249024a170c13583cd053212ec0cb83e117fa09fc3fd412597fa09fc0c08177048630b42c88e870f9a1734828405b80b6049456d812515c2049467a81dd12ea25bc1d48ad315c62b3c56b8371029502ce1d580b2824b33d4060897512de0ea46158125184a04d68378c20824b300c0928c0b061e2ffa092c57501dd018e01b81351a35016e56a815900c6016c5e0812514ca306c01b8201032600846d98c9f0d961b3437c8d1f0a86014c5fb80d104d63a945994125981208e4529405b80b6092c5dd8c03040604945268be5006e00846d9826b0d9a3a9468f82fb00a5016e0ea81fd046e41bc02d825f8752292211bca3901b2008411a837d204a2ffc1d88c0683fb2e9c516805b81b23fec6d9837d00b50756113800707361f6c0cdc1fd0891018e0ac80290336030478c8f13075233541248063178230240ea86cb19ca39ec0ab8b6a83ab1be42a18bea80c7075412f8c0304fe165c1018063046d097e5fe827f0b2e41bc10181251d12055c5a441d5842e2eea0cdc15903aa3c6478983a90492066c61b824b9776300c0008c2c833730ac10b8bfd04fe00042cb820320de066a10bcba703bf41bc5db41d581560464061800103cd066e1258b6c82b307547698159033607720acced302b2066e783806882b33b4c1388119038a3a940888021033605046b0811702aa085c0ac419b8042066c10b81570319075656a81df184a02d40c08e8d01ee0a8c12f40b59d1a050473980b50102003c131811b1d520752151c0ff18560a8c52a80d900420df46af8d508547137c51e80d90f35097e746825f0546050473980b5007e003c1a9811b03ab07546e342a3978228b41be8b431c722c0212fcbc104c6337c040801b028228b406c837d1aa2055c5a1421784be0df46a8415982b2112412f8d50833705640f5819b089238e20efcc251e0a03041d481df042e2f045f58c4719d231ea10bcc2d061e30820efc28117ad01b62e88217005a3ec465c838d137e3ea41e6804309662df40ef861f00d90a1e7ac84f51ae9096613f8ce51cce36a211ecfb1042a00b41c685d1137e3ea4021828480132a8c1b88aac8003080c2cb8259001200040324009840609fc2cb8259001105f61d585cb0056099481983d11f7a193c1868fb9051208f4188809d02f90a165be83011f250a0e1b88f3484a7163412983c684fb057c7374239806e36cc06c8021040237e20bac1af04c20b2c6d68289050e05d202dc05b0d9907e61b881d19e6a34e431c419f8076309a02ac38d201900ee01d8055033e06961d480fc83432dcc51481931725067e541819f159607445c581a50341074607e83ab10c23664789811f167e2e1c5bb8af903f22e3a0d0c86116ee2be40518a28833f2a0c07e83ab0aea06840c5819e834b2e1c1b98a2880d309c40348080831717441e68e8d005208844df818b00e106861d5838d033f2e1c5c58e8d15f22e3c6e78a28831f0f340c5c04300823f7c5be4055807601541b48a99028e030425e8143079a17342e18b8280f709fc1408a8e80ab00ec2ba807b1532051c06084bd028601f479e83a907562e8400780550b8603c4708826b0316119480886070ad2351c1f885eb031e068414181a4831f0a8c2858ceb0a9d01565d08249028e0eac1d48f3d02860a1402a8a1915a62b34100818f15862bbc574819f15d9063e100857515822b7c0c78adb033f07447754055974209240a3807d00363cf40a184bd055209fc0cf80371b66073c3668d1f00aa033c0ce81a502aa0ccc7438591179e028c582419f855209fc2ba814707560a145d0807d001e0ea425e82ab016a046c13e8f011cb608e431b86070ca21734616827f0b2226cc0cf8a48855729245268a5114423b2c0b2830885530eac5fe8285828612f40a380271706051c1a2904b03420a0e8058d4d1a0509ce1a2904b0c9206840678eb10856184435541d18e3e1b040e841fb8b36369a074c4bd202207ec16681a0800f001c074425f800e2cba11dc007190d07ae0038b3083cf001c62b41e5800e314a0eec00715b107360038b18838b001c62741c3800e2c320e0c00718b1066e0038b6e831b001c5ae4171800e30520acc00714c504660038bb880f7366c54c40598b26066a01dcc2716f603042ba84bd1532050c6cd81471e7a0164113803b06d20f341d4846508ce01ec72c81eb0c0e175c1f886970bd6140c18e403b828e3cf46cd803b1782046457081cf14a5046602c8c08807700ec6cd8ba1049228f40b78ad4807701646b3801b028e3cf46cd8143097a0ea403d839701fe00ec1e64059828603c41d48058814700dc08c8db2808b011410a80a28223001c525400980ca0aa400481110e0505462c98daa808b01147ca412f85920d1c162412b800e314201dc2270b162c245698c091472300c5d38c2d006e035c26f8205007625c44318411083625ac4b183ab07fd03f60038b888187001c60040c1800e308a055c00718a9022e0038be2805f05140174087805a151c0d7826902b101ee6cd8ba1028e12f41cb806f857a0f32034c5cb0a120f3202ccd9b072e051c25e9009170500ee10284df00b21ad429c4031800e316a005cc3f000f002c00383b51841001e0038ad4805f) (q (ReplayFast.packedGroup 6 0x4d62e5877320660abc14b410d83020214203819f00ea00040e78191026a077c0fe81eb04de07cc66985cb0aea0394635810d18e107f60c88c2883e7334c10b41eb8302021403a8001039e15d402e83a9147a339c36686ed1dd630820efc181010a101c0cf8181010a01d40e7829b000101fe13487730a8e06bc712832700fe1daa09ac407039e0604042819f00ea0004192813503bb41241c685c309da086c6bc84e919b215aa09ac407010a073c0c0819f00ea000419281d5075204d20eac57504de172c10a8f0b05860cfc19c81b30ef23e520d9c21504de00b415f81b309e1073e61683a30302021420383a7033d070e7fd87d4837b073411b8118836707cc14f41a598162f4c5ff907d1811067676983a303cd06563398194833706cc70c41298b6604a20ccc14b196106562ba834a83230eac060417983a22f9a0b1caad15462a4c2cb8162815b131c1a285d3015a405a0b1c3710795033626385d30199029e0b280a682b340cc13281bc828b0ea462141378b8e401a000c00108662a6208bc4c71b6101ce1d485d100aa0e347b39049044201cc4d1822d079a09940ca819903221a642018d95022e15a41eb8f651c460ada086c0e11dbd0396783900881af29541f9858d13d102b6355832f0d59026e69c801d1d0633e202bc3ab155500be1d18aae804309941208e191bb9001e11480018042001c000802f16f500ee2e8802b137e08841c683a900860a14038402f880e114c01d8145005e015c04d8baf075202b412b8201039e3d141b9859b1c223132056c3a917fe38441d58c0f015a301a04dc40708a600ec017805703fa101c229803b0632073c0c983731e35015e51e84bd028a101c01580e3071a3434824806b01364074118840e805f12f40a2840708a600ec2ba85d100aa07ac1d583a91afa03941b483d907ce3dec808802f00ae384470e864b1a4207645e38c4d18f234bc0488163207240cc5a54057803a0e9c63a8c4907f207bc41880cf091a412c641402f8aea2944524803d07f2380438d870904e6296469089e28003001c0108001005e2e445bb906f07522e1a017cb91080e114c01d802f003a0df45b98205132e0eac173402f97220ea42038453007605645b98a29170e0a0c38b86f91c0605f45ba4001800e00842038453007600bc000801d00ae035c0868127875221d206bcc09003a08141be899702aa0eac7cc85b080af00745e0837d021a2e9a000c00100ae035c51c83a9024e294a06bc4bd028a101c2ba802b01c640fc686809b033a3844199815507560ff433780d704fe095c74385970b3631fa06bc1c3181d015e5e08a2d097a051401580e3207e343404d81df1c2212f420385751752303c1d583fd0cde37a45d6400180ae035c51c822b00022952093d06f1491035e25e814501c634340ce833302aa0c6413f82571d0e16442cb8c7a80af077481f81d4805f101c229803b211212f40178216800f101c229803b000e05e201cc1551f3205a2003c021080e114c01d8145000e028c01b8119054e064c12b820103ce0194708859b0061001e0038021080e114c01d80390232024421181450b8a384402b831e807315d4088900d070e00e41de40078042101c229803b01ae01440cd839b000e049c0bc4007800e37da093c40700a2066c08c80910846015c20a801d040a265c0aa823b1f32063202bc08b04ca04dc02b40d7880e114c01d817901470c940884021834a049c11c802114362c0458481cf06e60ea458b40218472049c11f80d7014600841d58c071b9e0ea45ff40a381462e9a11fc1a5147908e609381a50232073408880d70042030a11bc0d70041049e0d28127080e114c01d80c116f641342e884bd03d60e041d58369046e286c58f8b1702c607bc7758af5019e1c7c09d86d31cea067211bca3d1842373c61441eb897a0f320d2c40708a600ec09381a516f60e3425e83cd0b8642220e1cc071bd22ffa0d2c32502f105c61108170830709940c14171871a17441d48071079a0a1425e8ef8824f069409381c3178205c458881eb143a073c1b983a9165905c652280d7004205c41d58c1d1b9e0ea460941c3824e06942038453007608dc50d801d06fa04340e18aff046a0ea4585410d9ff6043211bc127046e0df408a8bfc846f069451e422b874e29aa10bc4bd0b9641e20fec3a7178507761d38a32834b049c0ee8b9116ee41bc0d28b8683bb077409acc2b026a2ff20eec3a90649075610b8bc082b3101c22981970075049e09381d516f6101c060813b097a172c8088ea71f42193c0ac83f083ab101c229803b032e101c2ba8423027612f48088ea70c0e0fc41e9899904563edc6f183450ba6412c22086aa824f101c229803b024e2dea0cbc3a71725049e2038575018212f41d481270756172c1e6836903aa065c6238b2116c608fc63941978b96065c61441d58c9a0d140db82671a16379c35682c70c160d520cbc4070c4630c42c98613091a27ba093cedb024e0e9c5914127824e0e9c5b28c49075602541b8833b18e905662f5899909ee40da0a5c3ad025104960598c2481a73a3460140b3833e2a640c081250182034c05980c1016a052c0ac8a3c829728ac5d38b010147028c1b983a9176d034e09280d31d1a2ebc0a5815981b200845fe414b824a28f2069c0c1030203dc0694021804200dc1008dfa81a7) (ReplayFast.packedGroup 6 0x2ac0f3805909da17147e68ea108f60b0c7e59030809f051409540438002028c02180d9003a022c027902500d9013e045837307522f82021c0310002028c06c804306fa09d413c8dac808730ac05180310002024c04b8043074e013c5b24043812e00c40168093000206bc0518075000e010c1d580850026012e63a804b1cc5025e018809308460002049c4ed0b8a024a036c3ab17d1013e091804e8063000401880a301b2007406083ab075230a40f78c20809f398c78f402d8866000200ac051006200040518007010a15d4203802d01823ec402180a70262005400680b118f601b41c689bf1f5200d40678e4518e9005600a802d042a09846ba81af1f62025c0278c7b0b961dcc11282c906260bbc04e8020814f010c0608fb1000e02142ba8407014e00340588c7b047a31b2006c21504de172c00682c3005e0b22058cc4903f22fb2053c0a7002b002400a40a7805a08541308d751f62025c0278c6b18f6172c3b981b705760b22027c40704c23c840168287042a30b42e5804d009d01661378418806301640538031016200040518bbd07562f9c05d8c688063029c02c80310002010c1088001074a31ac2e88221071a01c41e68c6d04ca0ea40cc40a7817e016600080a30aea101c02c80a7018a00ec05940c5814e01640188bc10002028c1d58beb017631ca053c059014d019e31c8cbd1c05016606080590aea101c01d8a3c80b303040338031148a15d413283ab036e172c07084070c460f4400080a3000e02140be8059018e31fc81e819480cf00040188eda807700ec0b8403180ce0ea401880bf851e0002018c06700620ea405340b3945a28dc0128e491c0609440aa81570df628843638f9900f204b450d40a78002028c019c119011600947248e0304a205540ab86fb031a1b1c7cc8079025a0732018c03300ce0ec41d481b7000e101c26580a303ca06540184067806600040608067014e0dc412a40a7816600042e5850d04ca40cc1e88605061a09e40538254816702c40bc8c4281630e9400040678a1a00cc06083ab00ce172c2ba80b3206605640db83d10c0a02fc1b48371188a02c462640bf8066019c203850d01820eac05985cb0aea06dc31181590a1a028c12e8059078a048405ec195189902ce00080a301660dc405e40b38002028c05980bd988a2f8405dc15f1c9102ce051812103a22fa2033c0c10066028c00380bd00ce02ec2868085075605f40594067817a00cc06085cb0a1a028c2ba8407017640cc0ac83ab036e0f4431180b30c0a13dc026825d0bd60fc41fe83c5081a019c4af40bd86e22eda05dcba303a22eda059ca2f024228c2019c00108460ea401980010756108a019c0a3008631240908c74801b00cc10a82c3059240ec190800c814f02f41414043874e000654c8cf500862a641388001014603640288007080e030474685cb010203dc1ad879d023e398c0b3837307de0782051c00716f5010e0008051000e101c54c8cf51d1a03dc02182a50146114c72f822d0f31028e0428407016631b2021c3a3080e2a6467a80850166309a006c29f001a3c3a017c321057e40ec0d940159f62085401681388003028c0004009842a05d2000c015000e02142ba80a708a604347468001001217445078a8d00560e3411089bf018a0f34038803500862df405d8a93035200bc0cc83ab049209f455540bb9c96268c01582891eae0b1c07a80bf017500260428015021a3a3400080a70752002200ac0a3002904e61c685d1137e063c7d440a399ea2a6200ac007080e029c229810d002a03dc1168a2914360f6c6a74015802a3b4c83540578752028a00ac453080e08b400380850002268400a83a9154600241c68221075601c4555840307f2054c4734009954600240d58056821b029c088819d20a5029e0038085080e2a64059812b149e15d476983a91e0a310c5f38bbd18da094c63580a3871a062a003c10d074a001a02ccc7300b231e203dca5314b205445284007839e029c003807b014625d409c8a971b661b343768eeb041904e60e780a312ea064455540a3800e029c0868453039e06040428575080e00040a181bb053208b4051813917fa09fc3ff845b0f49028e0518085000e06040008143075206f2051c007030202140008143021a114c203822d0aea029c0e781bb05320644603827f1e5e2c7a03fc27f038501ee0e780a312ea283c05181cf000e25d403d8085014e15d420383a903ba01fc0b18a9680f7028c0c88aab141e04342428453080e021411689a1039e001c0538575075207740048087053201ec4d683c51361028e0518a3d010a001c0c0800102860ea47e381bd821a3084589899f169d06ee1358cd702d6020412082450b8604e44c8831101cb3ef415a40a3839e060404280010322028c2ba80a7010a06040008191028604342298407045a0a6458f80ef1e5d028e1358f1914a1001e0e781d50146029c0c08085000e050c0de80c2814f073c0c88575080e06ec02880c10b96029c67a826f19a603940ed80e115562ab40a88ab2814f073c06081bb021a06440c080850002050c70f8139075230a40538b17147e2bd2053c0a7169d07564ba9052826b09bc2e582151e160294161833f067206cc09a829f00863e520ddc1df039e02140dd8cf503aa283a0ddc1cf030202140dd800083bf073c8298ed30221)))) (q (q (ReplayFast.packedGroup 6 0x166060803d000201e40608043a056172c8444023812200f404380c100460844021814f1e2e0e9c1248a591c0e2952011c433012239ac0608023000201641b4906d075631cc1c48c5e80b3024401e80870182000402c80798756317c0a78f17074e09246338e0718c501660488e6b007a021c03c809b1db6030403a85d12036016415c814e8137024473580871db6026c06080870ba20344048803d0296008c7c3814f1e2e1b341d382491906347c0cd862100a607fc5be409b8182174480d805880f339ac01e80c1075601e40db8c311e2e30a203cc03d025a028403c8beb17d203541ac40798046028431c86cb0d8a01e482d82c1185502460a58087018202840008c4b18820e9462184b5017a292406880f517c20a041d38091013609d46248bb7188e0da416040bd800231040a58c4b07160eac81180bd188903d61d28c430296312c04380c1006e0e9c62483ab036e311478b8c4c810f10cc0a58117185e3084096802319ca001407a86cb0d8a01e412b813301822f5c5d78c2b0b86021a099c12d0046339436586c504b601e207ac27f0b2e03d2093c3ab18ed048604c8e3f1c6d045e08b8c0f032230345ff803d1e2e301a08bc0c107562ffc01e80c10632171c326856f0492053c603411581fa421c0f240f78b1e369a07acccb09fa39a204dc0d1006e008c67382750da21b343b18d1f00a614cc2908580809b0a046708e02802b03041d2809b002900be0a58c6e802b0e9400a8049005e013460240ed8296084a017c049002a00bc026c0f5211100be07b80ed029600bc6068c0906320ea45ff8375009903de02480f301da01240df831881db114c04dc04f184e00bc1d382a10092130c0a58085185a026c074824d07561dcc2a38c29064e093c14e8a5b05ba2d3c18d817281d300dc67186d10ec61b2c362827f1f1e047c70883ab186207ec614409b805e00dc67186cb0d8a0e9c6168f251f1e047c5d782011c223d142cd8c3080db0eac62f405d8b1a1c7200ad08900da01241c4837f09860da400a804d0b960eac615802f0136308411a81d100ba09945d1409b805e09bc2b6805d188a1d4c52d813b16b5017604d8f34809b052c0178085185604545ff8f35046a1c7c5d386d300ba339a00ac06d00920e241b4802f002a082c08a8294802b01b4024838906fe130c0a5802f0142172c105804d01d20f44112805f049204cc00a86c3198a1c546ef847717c101361b48023074a172c62181d119f22f9c0ac804c81d30da42238209034605543b483a50d9a310c63586ed1e6901b6024814b005e01b42e583ab18ee296c5b3821309863eb409d8ea70c9a03a421e81d9190901b6024838906fe130c0a58369005e01440118085189631f460682071b06265c35c8cc50e2a0eac665830318ee017403640e182963192043c2691bb101260008c24805f0284000808501ee030451e80cb029604840248369071a0e0c6208c611e6a1c5c38f86f90da63394601807317ca380c5dd802f026901ce1d585cb0002032c620803d029605647e4826507a2066c302830d04f20a24197808d01da049c0aa81168093048407b80c1147a052c0658001075604dc02483a9079a12f404380e100e6259c63081271e3a07c44e84073819601cc601412798be319c6208fb518c10386065866901c234842f085e70ad6300c03981f4810f04dc1d5814b019615640c0827f010e19bc7b28ec51a420cac3fd8809100e0bac3fc4087826e0eac065800118be41146334049818228f407b8137075604840a580cb014200042e585c312ce300c62f8c6718c209fc32e8049010e20a442e85291099021e3378f651a421fec4048687100d012606581370b86259c2e583ab029615942b180491012202c40386870cde1fea024c0cb026e259c1d5814b0002021414c8cff0752021c09382df04ae1fac7b28048824f200c42888531eca19d442a4121818228f40a580cb02230004632410d8296291a07bc3a7083200041d38c63074e032c52a40f58b963e8a06cc0c116f6032c51e40c780022c3c60c8b79008e28ea062c0011ebd02fe0008aa68177032c19240b382d22e7a00ac079074a0052001c25b000502c61c580eb0445029e0af8881030a24ba051c227010a05dc05183e102ae041448f40a3810a05dc5118a1f144e05a424a8335125d01b6238806c813b03440af8f871c7e3fba04cc15f1fad025e1d38c6281270e8c52a407b80022932017c26f0b9607cc7858215005e0b0a013c143004d01b611387dc80b30e9c63a404f829630ba000c14b000230ba025c08501dd00c652b8b251c722d9a016c1971505000600080a2803b0eac58f4001818200041d4906902be421c367873f091e308200ac0251779004e0a48d98800f3e647298099027e0c2c1d5834080032ff40258015003a004c003804f003a1434009802d000e00c400a8575080e00042e5877320660eac0db832b19f601ea000c007002a3444000404f946e074412f404b803a004c003801506e2097a00ec007002a007452940438756294200ec007006200540008cd31a21004e00a8111000f00c400080a3000e00dc00e80d90086377c14083a70d961b3413a86f91a3e0da41b9837d074a014c0ff804f00b2049c03a8407010a17441d5804b002601b4137875c80db31d45b281231cc5012e160804a8027004c0d38e5280b3) (q (ReplayFast.packedGroup 6 0x5c0af801d004a013c01d8fa50e7a1be41d18a551e323c141248f4a803b030401d802504e2017c00e80c1009200ec01285cb075239c40088e1f04e20eac67a8e8d009e052c00b818108a6021401a903302b237c41228fbd04f20cbc0878d1d0982408c1b4805100b2018c03a4059818200ec01283ab1da62942028c04f002e12240af8939127615dc49b40359ce2003c2e5827107563b4c67a812f05c205340288fbb05ca00d2028c3ab04da00d60e4811c803b0304024803b004a172c738800f04e20eac0a580170302114c0428fff003a02bc2b7814d1a3a18dc08e81d31eb60b1416481ed1eb9009601281fc805317348464025802e057c244804f0092052c060803b010a2ff413f8e7b0d9e1cfc7d28025186213047ff8801053205b44b781050fb9009600b8bfd009e057c73d86cf0dd21224024803b01823c641c58d990052092408f8187019e01ac038803503fe01942c58ffd0049011613f85911259005e024804516f6014483580590a1a00ec060814b08a602144ba80170376089c14c8067010a0a6407781c31819019e286807f17f9016601d80c10752052c2298085012625d400b81bb14ae015651c8a49146e0584516405196f6011402883a3018229140798c2c80a32dec022805100aa0e8c0608c7b037e302a02ac03b0182052c229808501e6302400bc0f312ea005c13885cb0ada017c3028fbd0ca602941a3901680a300ec0608b7b008a0a841d18c2d12ea03cc7fd803b0182052c04280f30376089c14c80050fa901365c38a2904662dca00ec5c307be13ac135856f19ae3ffc00e8244808b014406c4041956213f4556403d80062acc0ad8a0e804b09fc0af83e1004a30c2010c0031561005e00b80208077000c54c403380062a0a017c003017d00ae0018ab28043172c1e890330c0a09940df8fb9003b18dc3294017875609940cd85cb07a240cc3029009202e03341a280ad098e029414482ed0a9a037c7dc810f0345005601e81071b510036001905280173c9c04640098006052c558836907120dfc5568aa320fa1dfc1078a9304f209fc5468dad152d001e5b38b63169a2d6c67a820f1685000e06080030756005a001c00d02960704001800d051d000e0048015000e06c407580030792003400e8e330156002c0c680fd084613f467980330246055c36582651a761b6c1b48109202a36e2004c015000e06c407580030792003410a807106d202ac00581d10012022a00ec74b008a02da00ac015039a0036003814b000600540658043001a12d403b83ab164a005458f8af9032a2c9a006c3a5005e00540038003074a00341c583a9165202c40758d3520422f2c80a80350082087402683a717ea0084646400d874a001c0a58003002a003458e84fd0a1a0d44021902103e231c42c983a7109e172c636400d874a31ac0018007002a071c58e4007803200040e28007045e15d40018001010a0e9c63183a9001a31040338bba800f0164003903f000601540008be518c2310400e83691e6a1c7c3698073012d0076071802b1ae2037480a804105b6008404b4007800615d4000800700763d7a003c0590056000c000808517ca00241d38c630b9640cc1e88605018a13dc00384d70305001604280e7011d000e0028003002a007403680eb000a0e2c00190211a6a010403b807907ca0244844838b079a171c77f81e880f301b4002807720420e2c0758dbd0056000c05c8079012312bc10c4079879a114469285c7211101de810838b096a0fac6d783cd1a4e118a002c07700da005419281cd018603f40d8827f001600146654077829607040a58003024d01b600081c50006000403640258b363a1a00cc14b0221000e0248003064a03f40018015039a01dc001832508da0b3c08a80058d961b14002812302620634719812a800b02140a582cf0362002c075802b000a022c0128119210202ac7a9825906d2079c6de8018804b00947bb40778186000e5fe80cb16f611b400b83a700f2052c61783a500060e9484386cf0dd201dc61390870d9e1ba413f8e3307d60bc4757842101322da203bc3a500ee309c04c83eb1d5e30c2001cc6d1c660ea45b28c490246000a03acb03167208d459540178092030400b8b4f00f23fe421940198a8e06bc168801903ee0a7200bcc29074e30b40278049147a030400b8ba50d961b141d28101002a309c5fe807516260244124824d209e0cda048cf8f01d2024203aca3d174a1b2c36280150092005c1d28c27020201d4042829116263e3c17a809182462dea00bd089147a30a45d286cd0dda0e9402480c100f2013c0428017184e2dec5d286cf0e7e1b2c36281231f1e072c1248e071861005e2e584c3002e06fc7aa8c6b08ee310a03cc0151625016600a80011635008e24a809e802b03041d480150046024200ac023002a026c5c8807900b211dc1ba871f0da6339c13c81d1046a008c00a819703122dca04dc02301360054145409b8046030400a8001032e026c5c585c32081026e1c48b8a81230054043c14b172901e6011801500022e2c01180d880b3008c00a8b8680870e2c8114023810e0304000814b0122008c63280ed00b2010c52b4059829603b401e812d018203441d58c77029e390c1d38249092a32047038c848047024401e80870182008c02c80790716408c0c883a518e23c5c6344079818a) (ReplayFast.packedGroup 6 0x2d8c71c8a52801702d425a8020800f0044003800b16f600f45fe401b978e2dcc02c8ba6802300440038071018200240a58cf5003a12d45e38b73032a2f12008c0710182006c008804b0049006e00d8011809e06e40038009000a1564008401b803606e40038071018200240028025096a0ea48158021079a0da40138023032a0132013c14b00622e52012c0710372005c0018085024a006200dc04f0182002403880050296156400d85d70372001c00b8003010a049425a83a9004606545bd4023800a15640288c4d18fe3c141078a58804305047c0803e803706e400380c1001200142ac85d1001600460088d9917fa064c0d0805914b100460048071000e2c4c002811f028206b40088c0f16ee008c5a64011800e05a40608b1304fe00441d4800e8023414400d400f967e354c5c3400b800e0304004814b010a002c6cc83a9023e2e54606827702423212005c0071626052c5ca8c0d14ae02746424007809e0014010800900e23d0c0038591032605fa003c009018202140c080170006067c1d4802100e23d0c002800b037e03e40038bc117462edc1ba907c8017060400480c1010a005c001819f004200dc0388d670022003c0a384bd08da00140a58559181e19742c7846520220fa46ad811b0b62002c13c824701dd001e00480c1010a060400b8003033e0ea4010803700e200140a58559037e009c07c800700a2059432e858f00160a04146820f17c1008603880091b36060406c814b002e000c0008085033e299a004c00d000a15640048025004200ac019802d007b01646184033800629fc607806b00aa00ba015c02f1ffe00240018a9707520094010801584fe0014001802b150a0054543402b800a09fc00190870da21d8c7d58aa109fa2a6a012c14b00062ac400183a900122a5c01780bb00d6009402b800500060964509803306910096002859104fe000c213802f096a0e240448f390da2196c382876300563eac2e68621004a13ec199821f0aa900ce0a58003008100ae002859100790026035802f000600ac02180332012283c0028009005d00ce017802b1626010c811800306d2283c00f906d0065012e25a80608057052c0018ab10006017c01581bf150500ae0258003141e00ac1d48003155a0014001805d1545017e0018ab300ab12d40ca404b896a052c00180cb15622acc0ca8a82804b17346b6401b800a09fc7e1400580e2030403281b9002e000c00080850296001425a8068800b052c02a818100e230b4060803b00ca06e4042806d004a022c025805f00ca06e40608c2d00e2052c036801b00aa06041a680048037009432685c707563ff42b58eaf1f7a10f416a400580da00ec038801b028230b402a81810182021403783e11bda0012037c64d0b8e3ff40548eae800b0304616806d004a01940dc8085029600ec038808b05321fec3e18065037200ec0608c2d00e201b4012808b0296001402582270036050402a81570fb2080c1028a1e809701940dc803b018230b4038806d004a022c0a5805503020214769838b05320f342e383e1069a012c3fd406d80e2052c03281b9002e000c000808500d3049461c401b829601c403281b9002e000c042801b024a044200dc0c1007630b4038808100de0da4135803f00fa006c70f8d9900aa060403281b9010a009411380690c9a0f841a683ab014605dc05383150fb101a6233807080bf12d4012886104e2387c2e58e0700be15b4097864f08c203ec69884f7089a17ac83d8efe80ab2dec034850d00da01e41408065035208bc03880c1002e02140dc8003024a12d401d857500ea30b407883ab17420ea414c8055044e00fc124803700fe16c46df406980f208bc01d80710182005c04280650372000c03681250aea01d4616806901e203cc14c822714a601fc604406980da01e403880c1002e021403281b90006049401d8c2d17220e241d48069170e10045bb407980e2030400b808500ca06e4001806d024a12d401d8c2d004a022c5ba803b00e230b40608017010a01940dc800300da049425a8025011615d403a80f10532089c5e981b900fe28da036c071185a030401d8065037201e4036814b096a00945ef808b84d6335c040815d048a05040728dd680db052c03c8c2d0076030403281b9000202145cd806d17f101e600080e100e2030425a803b029608bc03a8c2d00ca06e40428025170a03c414c822717fa043413d81c280eb01c401d814b1b362e1403880c10076366c1d48f19049230b4789811300ca06e400b8003010a049425a83ab0716078c1e6858b170e2dd46c586fb0da20a041e380b31dc101ce00b8c0480e3005c613406d82d604a42e581ba80d7005c0018aa880b301648434067802e04aa032cbaf021600ea02dc0170006021402d819e80c7052481740598da21d8c2cd827f1b4d00860a5802080af000c54d403586b63fcc5db40258712075a00ec017000600040428bcd024a2f4200bc03b004a3a3467a801d16020e8c00e803b0182009467a8017006a04f41d58bbe806b33d45168ed31785007606083ab074600d400e8c74806b007401d80251d1a005c01a813d07462c8a01ac0170912007401d80c1004a33d40278049006a13042e980431ffe03fc06b8a52806b00d452c8017003a0094027814b0302030401d83a900ae3c14028cc7f17e2320c1298c4c806b))) (q (ReplayFast.packedGroup 4 0x14001827f1cf61b443b180f70752005406d803d1511002e00680098182001c0318007001609fc0028591028600240b48017149e3c64810824903fe3a22005c14b002e31bc0098a5680133d1c003c00900e2003c7898a3d00120304038804f001e002c0a080050ab200441d48bff000e30241078375174e020c0d2400780120304038800f0016001c00880011ffe300a008c04f1b661b3468f8005069213ec589801f006e03040038071001e00240a0800100222dec068906d00a60da461281ff040e00a46154011800a064c00b8003010a06047a1819f075200d47ff8f3d1781003e00480c1003a366408f8b130022006406580071ffe00841d48bfd19821b7c367814b001e021c1498c4a801f421c13f800e80430ea4002814b169a2d8c5b3825916b500765a78a3d1626025400480c100320044003817b009e047c7ff80811e7a09240028bfd020a040a00cc011018201c400384bb001211b4002814b002e000c0428019024a067c02d8f4312de057c2e6817705320f340228369071a031a008c001184a03040388007097600242e983cd06d20ea467a80610086004400e8005009a009a00ec147209610fc75d40118012030403880050ab233d400384bb00c203fc02185d3079a0da4589846d010a06040af81770f96004402383f28023) (q (ReplayFast.packedGroup 3 0x18f43ac804f0b2209fc0c9834902de1584268800d053224ac1ee85fb09ca1cba006c0070076002c0a1800300123fe417986cb0eb20fac0a484b508d618f40028ea50492013c2c8856109ba0d2427d81930542020c0da82ff0035002e003803b10c2019a004c03b0012001c0608063000e3a340394009805e000406980068007001c00b80030002002400580c9005e05247468d991475002e0058009000e3a3400681491b3228e2006c00b000e3a3400480728017005c0018aa9001a000c5078077000d00260038009005e005c000800b1b32052461a400b80f6002600180090016283c0a58003156201ac00380cb0072) (ReplayFast.packedGroup 1 0x3041d78ad5032230a40248071000e00ec00581430006002415080a108da00140a58017000202140a48ea507d63fe425a803904920bcc0bb846b0d96))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23354 : (runProg 6 (evenMask 217) (s23354,get4 s23354 0) p23354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h30 h34 h38 h72 h94 h98 h103
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6493 u30 30) u34 34) u94 94) u98 98)
  have u89 := (R (R (R (R Z6494 u30 30) u34 34) u94 94) u98 98)
  have u59 := (R (R (R (R Z6495 u30 30) u34 34) u94 94) u98 98)
  have u123 := (R (R (R (R Z6496 u30 30) u34 34) u94 94) u98 98)
  have good : Claims4 f s23354 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4819 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1001,Z5862,Z1001,Z1001⟩,⟨(R Z2220 u123 123),(R (R Z7644 u34 34) u98 98),(R Z2220 u123 123),(R Z2220 u123 123)⟩,(R u121 Z2975 121)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5062,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1164,(R (R Z6935 u30 30) u94 94),Z1164,Z1164⟩,⟨(R Z2431 u109 109),(R (R Z7766 u34 34) u98 98),(R Z2431 u109 109),(R Z2431 u109 109)⟩,Z3274⟩,⟨⟨Z618,Z5176,Z618,Z618⟩,⟨(R u91 Z1430 91),(R (R Z7205 u34 34) u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2639,Z3545⟩,⟨⟨Z777,Z5409,Z777,Z777⟩,⟨Z1850,(R (R Z7440 u30 30) u94 94),Z1850,Z1850⟩,(R (R Z2829 u39 39) u53 53),Z3875⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4862 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1034,(R (R Z6769 u34 34) u98 98),Z1034,Z1034⟩,⟨Z2239,(R (R (R (R Z7688 u30 30) u34 34) u94 94) u98 98),Z2239,Z2239⟩,Z3095⟩,⟨⟨Z459,Z5085,Z459,Z459⟩,⟨Z1201,(R (R Z6988 u30 30) u94 94),Z1201,Z1201⟩,⟨Z2453,Z7833,Z2453,Z2453⟩,Z3308⟩,⟨⟨Z672,Z5199,Z672,Z672⟩,⟨(R u91 Z1584 91),(R (R Z7253 u34 34) u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2657,Z3689⟩,⟨⟨(R Z827 u72 72),Z5494,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u38 (R u37 Z1909 37) 38),(R (R Z7490 u30 30) u94 94),(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,Z2871,(R (R Z4752 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4887 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1091 u69 69) u117 117),(R (R Z6832 u30 30) u94 94),(R (R Z1091 u69 69) u117 117),(R (R Z1091 u69 69) u117 117)⟩,⟨Z2265,(R (R Z7734 u34 34) u98 98),Z2265,Z2265⟩,Z3179⟩,⟨⟨(R u91 Z544 91),Z5108,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1245,(R (R Z7043 u34 34) u98 98),Z1245,Z1245⟩,Z2478,Z3359⟩,⟨⟨Z706,Z5317,Z706,Z706⟩,⟨Z1650,(R (R Z7309 u30 30) u94 94),Z1650,Z1650⟩,Z2683,Z3755⟩,⟨⟨Z906,Z5765,Z906,Z906⟩,⟨Z2028,(R (R Z7527 u34 34) u98 98),Z2028,Z2028⟩,Z2896,(R (R Z4772 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,Z4945,Z176,Z176⟩,⟨Z1122,Z6856,Z1122,Z1122⟩,⟨Z2374,(R (R Z7750 u34 34) u98 98),Z2374,Z2374⟩,(R Z3234 u59 59)⟩,⟨⟨Z600,Z5153,Z600,Z600⟩,⟨(R u91 Z1387 91),(R (R Z7133 u34 34) u98 98),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2562 u34 34),Z3449⟩,⟨⟨Z737,Z5383,Z737,Z737⟩,⟨Z1799,(R (R Z7357 u34 34) u98 98),Z1799,Z1799⟩,(R Z2775 u53 53),Z3823⟩,⟨⟨Z935,Z5820,Z935,Z935⟩,⟨(R Z2143 u34 34),(R (R Z7588 u34 34) u98 98),(R Z2143 u34 34),(R Z2143 u34 34)⟩,(R u121 Z2931 121),(R (R Z4794 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4824 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1011,Z5870,Z1011,Z1011⟩,⟨Z2224,(R (R Z7648 u34 34) u98 98),Z2224,Z2224⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z5067,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1176,Z6945,Z1176,Z1176⟩,⟨Z2439,Z7778,Z2439,Z2439⟩,Z3278⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z5180,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R Z1473 u25 25),(R (R Z7228 u34 34) u98 98),(R Z1473 u25 25),(R Z1473 u25 25)⟩,(R Z2645 u123 123),Z3577⟩,⟨⟨(R Z801 u8 8),Z5414,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1861,(R (R Z7445 u34 34) u98 98),Z1861,Z1861⟩,(R Z2854 u117 117),Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4867 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1039,(R (R Z6783 u34 34) u98 98),Z1039,Z1039⟩,⟨Z2243,(R (R (R (R Z7692 u30 30) u34 34) u94 94) u98 98),Z2243,Z2243⟩,(R Z3102 u123 123)⟩,⟨⟨Z488,Z5092,Z488,Z488⟩,⟨(R Z1224 u8 8),(R (R Z6995 u34 34) u98 98),(R Z1224 u8 8),(R Z1224 u8 8)⟩,Z2462,Z3313⟩,⟨⟨Z678,Z5221,Z678,Z678⟩,⟨(R u91 Z1591 91),Z7259,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2661,Z3694⟩,⟨⟨(R u1 Z836 1),Z5505,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u103 (R u101 Z1985 101) 103),Z7503,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,Z2878,(R (R Z4758 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4891 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,(R (R Z6839 u34 34) u98 98),Z1095,Z1095⟩,⟨Z2270,(R (R Z7738 u34 34) u98 98),Z2270,Z2270⟩,Z3187⟩,⟨⟨(R u91 Z555 91),Z5113,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1253 u72 72),Z7065,(R Z1253 u72 72),(R Z1253 u72 72)⟩,Z2485,Z3382⟩,⟨⟨Z715,Z5335,Z715,Z715⟩,⟨(R Z1654 u94 94),Z7323,(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2689,Z3762⟩,⟨⟨Z918,Z5775,Z918,Z918⟩,⟨(R u103 Z2045 103),Z7532,(R u103 Z2045 103),(R u103 Z2045 103)⟩,Z2900,(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5014,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1128,Z6877,Z1128,Z1128⟩,⟨(R (R Z2380 u102 102) u109 109),(R (R Z7754 u34 34) u98 98),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,(R Z3258 u123 123)⟩,⟨⟨Z605,Z5158,Z605,Z605⟩,⟨(R u27 Z1395 27),Z7142,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2574,Z3472⟩,⟨⟨Z753,Z5390,Z753,Z753⟩,⟨Z1818,(R (R Z7361 u34 34) u98 98),Z1818,Z1818⟩,Z2797,Z3830⟩,⟨⟨(R u27 Z954 27),Z5839,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2155,(R (R Z7592 u34 34) u98 98),Z2155,Z2155⟩,(R u121 Z2940 121),(R (R Z4798 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4844 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1022,Z6722,Z1022,Z1022⟩,⟨Z2229,Z7653,Z2229,Z2229⟩,Z3052⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z5073,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1181,(R (R Z6960 u30 30) u94 94),Z1181,Z1181⟩,⟨Z2443,Z7803,Z2443,Z2443⟩,Z3295⟩,⟨⟨Z650,Z5184,Z650,Z650⟩,⟨(R (R Z1496 u89 89) u94 94),Z7234,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,Z2649,Z3619⟩,⟨⟨Z810,Z5467,Z810,Z810⟩,⟨(R Z1865 u98 98),(R (R Z7449 u34 34) u98 98),(R Z1865 u98 98),(R Z1865 u98 98)⟩,Z2863,Z3885⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4876 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,Z6801,Z1044,Z1044⟩,⟨Z2254,(R (R (R (R Z7696 u30 30) u34 34) u94 94) u98 98),Z2254,Z2254⟩,(R u57 Z3112 57)⟩,⟨⟨Z501,Z5098,Z501,Z501⟩,⟨Z1228,(R (R Z6999 u34 34) u98 98),Z1228,Z1228⟩,Z2467,Z3319⟩,⟨⟨Z686,Z5264,Z686,Z686⟩,⟨(R u91 Z1598 91),Z7268,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2665,Z3716⟩,⟨⟨(R u65 Z866 65),Z5552,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u103 (R u101 Z1995 101) 103),(R (R Z7516 u30 30) u94 94),(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,Z2887,(R (R Z4762 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z4895 u8 8) u72 72),Z141,Z141⟩,⟨Z1101,(R (R Z6843 u34 34) u98 98),Z1101,Z1101⟩,⟨Z2275,(R (R Z7742 u34 34) u98 98),Z2275,Z2275⟩,(R Z3206 u94 94)⟩,⟨⟨Z576,Z5132,Z576,Z576⟩,⟨(R (R Z1355 u89 89) u94 94),Z7103,(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,(R u57 Z2490 57),Z3388⟩,⟨⟨(R Z722 u94 94),Z5375,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1765,(R (R Z7346 u30 30) u94 94),Z1765,Z1765⟩,Z2696,Z3784⟩,⟨⟨Z924,Z5783,Z924,Z924⟩,⟨(R u121 Z2093 121),Z7550,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2904,(R (R Z4782 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5022,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1137,(R (R Z6891 u34 34) u98 98),Z1137,Z1137⟩,⟨Z2389,(R (R Z7758 u34 34) u98 98),Z2389,Z2389⟩,(R Z3263 u123 123)⟩,⟨⟨Z610,Z5163,Z610,Z610⟩,⟨(R u91 Z1422 91),Z7168,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2585,Z3495⟩,⟨⟨Z761,Z5397,Z761,Z761⟩,⟨Z1826,Z7377,Z1826,Z1826⟩,(R (R Z2804 u102 102) u117 117),Z3860⟩,⟨⟨(R u91 Z971 91),Z5853,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z2167 u98 98),(R (R Z7596 u34 34) u98 98),(R Z2167 u98 98),(R Z2167 u98 98)⟩,(R u57 Z2947 57),(R (R Z4809 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4848 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1029,(R (R Z6738 u34 34) u98 98),Z1029,Z1029⟩,⟨Z2233,Z7668,Z2233,Z2233⟩,(R Z3075 u59 59)⟩,⟨⟨(R u65 Z437 65),Z5081,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1197,(R (R (R (R Z6982 u30 30) u34 34) u94 94) u98 98),Z1197,Z1197⟩,⟨Z2448,Z7822,Z2448,Z2448⟩,Z3302⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5190,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u27 Z1565 27),(R (R Z7249 u34 34) u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2653,Z3645⟩,⟨⟨Z822,Z5481,Z822,Z822⟩,⟨Z1869,Z7471,Z1869,Z1869⟩,Z2867,(R (R Z4742 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4883 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1070,(R (R Z6819 u34 34) u98 98),Z1070,Z1070⟩,⟨Z2260,(R (R Z7716 u30 30) u94 94),Z2260,Z2260⟩,(R u121 Z3144 121)⟩,⟨⟨Z509,Z5103,Z509,Z509⟩,⟨Z1236,Z7018,Z1236,Z1236⟩,Z2474,Z3351⟩,⟨⟨Z699,Z5294,Z699,Z699⟩,⟨Z1640,Z7283,Z1640,Z1640⟩,Z2673,Z3729⟩,⟨⟨Z883,Z5677,Z883,Z883⟩,⟨(R u103 (R u101 Z1999 101) 103),(R (R Z7523 u34 34) u98 98),(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,Z2891,(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨Z165,(R (R Z4900 u8 8) u72 72),Z165,Z165⟩,⟨Z1108,(R (R Z6847 u34 34) u98 98),Z1108,Z1108⟩,⟨Z2345,(R (R Z7746 u34 34) u98 98),Z2345,Z2345⟩,(R Z3210 u94 94)⟩,⟨⟨Z583,Z5137,Z583,Z583⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7129 u34 34) u98 98),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u121 Z2529 121),Z3441⟩,⟨⟨Z728,Z5379,Z728,Z728⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z7351 u30 30) u94 94),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,Z2753,Z3811⟩,⟨⟨Z930,Z5789,Z930,Z930⟩,⟨Z2117,(R (R Z7581 u30 30) u94 94),Z2117,Z2117⟩,Z2908,(R (R Z4788 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z5039,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1148,(R (R Z6921 u30 30) u94 94),Z1148,Z1148⟩,⟨(R (R Z2404 u39 39) u45 45),(R (R Z7762 u34 34) u98 98),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,Z3267⟩,⟨⟨Z614,Z5171,Z614,Z614⟩,⟨(R u91 Z1426 91),(R (R Z7192 u34 34) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2593 u98 98),Z3519⟩,⟨⟨Z773,Z5403,Z773,Z773⟩,⟨Z1836,Z7427,Z1836,Z1836⟩,Z2813,Z3866⟩,⟨⟨(R u91 Z980 91),Z5857,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2175,Z7616,Z2175,Z2175⟩,(R u57 Z2952 57),(R (R Z4814 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4821 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1002,Z5863,Z1002,Z1002⟩,⟨(R Z2221 u123 123),(R (R Z7645 u34 34) u98 98),(R Z2221 u123 123),(R Z2221 u123 123)⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z5064,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1167,(R (R Z6936 u34 34) u98 98),Z1167,Z1167⟩,⟨Z2435,(R (R Z7767 u34 34) u98 98),Z2435,Z2435⟩,Z3275⟩,⟨⟨Z621,Z5177,Z621,Z621⟩,⟨Z1447,Z7210,Z1447,Z1447⟩,(R Z2641 u123 123),Z3546⟩,⟨⟨Z781,Z5410,Z781,Z781⟩,⟨Z1851,(R (R Z7441 u30 30) u94 94),Z1851,Z1851⟩,(R (R Z2830 u39 39) u53 53),Z3876⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4863 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1036,Z6774,Z1036,Z1036⟩,⟨Z2240,(R (R (R (R Z7689 u30 30) u34 34) u94 94) u98 98),Z2240,Z2240⟩,(R Z3099 u123 123)⟩,⟨⟨Z460,Z5086,Z460,Z460⟩,⟨Z1202,(R (R Z6992 u34 34) u98 98),Z1202,Z1202⟩,⟨Z2455,Z7838,Z2455,Z2455⟩,Z3309⟩,⟨⟨Z673,Z5201,Z673,Z673⟩,⟨(R u91 Z1585 91),(R (R Z7254 u34 34) u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2658,Z3690⟩,⟨⟨(R Z828 u72 72),Z5496,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u38 (R u37 Z1913 37) 38),(R (R Z7491 u34 34) u98 98),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,Z2873,(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4888 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1092 u69 69) u117 117),(R (R Z6833 u30 30) u94 94),(R (R Z1092 u69 69) u117 117),(R (R Z1092 u69 69) u117 117)⟩,⟨Z2267,(R (R Z7735 u34 34) u98 98),Z2267,Z2267⟩,(R Z3180 u30 30)⟩,⟨⟨(R u91 Z548 91),Z5109,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1250 u72 72),Z7050,(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2479,Z3372⟩,⟨⟨Z708,Z5320,Z708,Z708⟩,⟨Z1651,(R (R Z7310 u34 34) u98 98),Z1651,Z1651⟩,Z2684,Z3756⟩,⟨⟨Z907,Z5768,Z907,Z907⟩,⟨(R (R Z2036 u8 8) u39 39),(R (R Z7528 u34 34) u98 98),(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,Z2897,(R (R Z4773 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,Z4946,Z181,Z181⟩,⟨Z1124,Z6859,Z1124,Z1124⟩,⟨(R (R Z2376 u102 102) u109 109),(R (R Z7751 u34 34) u98 98),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,(R Z3236 u59 59)⟩,⟨⟨Z602,Z5154,Z602,Z602⟩,⟨(R u91 Z1388 91),(R (R Z7134 u34 34) u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2563,Z3458⟩,⟨⟨Z738,Z5384,Z738,Z738⟩,⟨Z1801,(R (R Z7358 u34 34) u98 98),Z1801,Z1801⟩,Z2790,Z3824⟩,⟨⟨Z936,Z5822,Z936,Z936⟩,⟨Z2144,(R (R Z7589 u34 34) u98 98),Z2144,Z2144⟩,(R u121 Z2932 121),(R (R Z4795 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R Z4825 u8 8) u72 72),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1016,Z5871,Z1016,Z1016⟩,⟨Z2226,(R (R Z7649 u34 34) u98 98),Z2226,Z2226⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z5070,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1177,(R (R Z6948 u30 30) u94 94),Z1177,Z1177⟩,⟨Z2440,Z7782,Z2440,Z2440⟩,Z3281⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z5181,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨Z1487,Z7229,Z1487,Z1487⟩,(R Z2646 u123 123),Z3589⟩,⟨⟨(R Z802 u8 8),Z5415,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1862,(R (R Z7446 u34 34) u98 98),Z1862,Z1862⟩,Z2859,Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4869 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1040,(R (R Z6795 u30 30) u94 94),Z1040,Z1040⟩,⟨Z2247,(R (R (R (R Z7693 u30 30) u34 34) u94 94) u98 98),Z2247,Z2247⟩,(R Z3103 u123 123)⟩,⟨⟨Z491,Z5093,Z491,Z491⟩,⟨(R Z1225 u8 8),(R (R Z6996 u34 34) u98 98),(R Z1225 u8 8),(R Z1225 u8 8)⟩,Z2464,Z3315⟩,⟨⟨Z680,Z5226,Z680,Z680⟩,⟨(R u91 Z1592 91),Z7260,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2662,Z3696⟩,⟨⟨(R Z852 u25 25),Z5535,(R Z852 u25 25),(R Z852 u25 25)⟩,⟨(R u103 (R u101 Z1986 101) 103),Z7504,(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,Z2879,(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4892 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1096,(R (R Z6840 u34 34) u98 98),Z1096,Z1096⟩,⟨Z2271,(R (R Z7739 u34 34) u98 98),Z2271,Z2271⟩,Z3192⟩,⟨⟨(R u91 Z557 91),Z5114,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1347,(R (R Z7072 u34 34) u98 98),Z1347,Z1347⟩,Z2486,Z3384⟩,⟨⟨(R Z718 u94 94),Z5353,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1655 u94 94),Z7331,(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2691,Z3763⟩,⟨⟨Z920,Z5776,Z920,Z920⟩,⟨Z2054,Z7533,Z2054,Z2054⟩,Z2901,(R (R Z4778 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5017,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1131,Z6878,Z1131,Z1131⟩,⟨(R Z2381 u102 102),(R (R Z7755 u34 34) u98 98),(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R Z3259 u123 123)⟩,⟨⟨Z606,Z5159,Z606,Z606⟩,⟨(R u27 Z1401 27),Z7154,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2578,Z3475⟩,⟨⟨Z754,Z5391,Z754,Z754⟩,⟨Z1823,Z7366,Z1823,Z1823⟩,(R (R Z2800 u102 102) u117 117),Z3854⟩,⟨⟨(R u91 Z964 91),Z5840,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z2156,(R (R Z7593 u34 34) u98 98),Z2156,Z2156⟩,(R u121 Z2942 121),(R (R Z4799 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4845 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1026,Z6727,Z1026,Z1026⟩,⟨Z2230,Z7656,Z2230,Z2230⟩,Z3069⟩,⟨⟨Z406,Z5076,Z406,Z406⟩,⟨Z1182,(R (R Z6961 u34 34) u98 98),Z1182,Z1182⟩,⟨Z2444,Z7804,Z2444,Z2444⟩,Z3297⟩,⟨⟨Z656,Z5187,Z656,Z656⟩,⟨(R (R Z1498 u89 89) u94 94),(R (R (R (R Z7238 u30 30) u34 34) u94 94) u98 98),(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,Z2650,Z3620⟩,⟨⟨Z815,Z5468,Z815,Z815⟩,⟨(R Z1866 u98 98),(R (R Z7450 u34 34) u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z2864,Z3891⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4879 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1065 u5 5) u53 53),Z6803,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z2256,(R (R Z7699 u30 30) u94 94),Z2256,Z2256⟩,(R u57 Z3118 57)⟩,⟨⟨Z506,Z5099,Z506,Z506⟩,⟨Z1229,(R (R Z7000 u34 34) u98 98),Z1229,Z1229⟩,Z2469,Z3321⟩,⟨⟨Z689,Z5282,Z689,Z689⟩,⟨Z1606,Z7274,Z1606,Z1606⟩,Z2666,Z3718⟩,⟨⟨(R u65 Z868 65),Z5562,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u103 (R u101 Z1996 101) 103),(R (R Z7518 u30 30) u94 94),(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,Z2888,(R (R Z4763 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4896 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1102,(R (R Z6844 u34 34) u98 98),Z1102,Z1102⟩,⟨Z2329,(R (R Z7743 u34 34) u98 98),Z2329,Z2329⟩,(R Z3207 u94 94)⟩,⟨⟨Z578,Z5134,Z578,Z578⟩,⟨(R (R Z1356 u89 89) u94 94),(R (R Z7108 u34 34) u98 98),(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,(R u57 Z2503 57),Z3390⟩,⟨⟨(R Z723 u94 94),Z5376,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1773,(R (R Z7347 u30 30) u94 94),Z1773,Z1773⟩,Z2697,Z3786⟩,⟨⟨Z926,Z5785,Z926,Z926⟩,⟨(R u121 Z2100 121),(R (R Z7568 u34 34) u98 98),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2905,(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5026,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1140,Z6895,Z1140,Z1140⟩,⟨Z2392,(R (R Z7759 u34 34) u98 98),Z2392,Z2392⟩,Z3264⟩,⟨⟨Z611,Z5164,Z611,Z611⟩,⟨(R u91 Z1423 91),Z7174,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2588 u98 98),Z3510⟩,⟨⟨Z764,Z5398,Z764,Z764⟩,⟨Z1827,(R (R Z7401 u34 34) u98 98),Z1827,Z1827⟩,(R Z2805 u102 102),Z3861⟩,⟨⟨(R u91 Z973 91),Z5854,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z2168 u98 98),Z7598,(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u57 Z2948 57),(R (R Z4810 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4849 u8 8) u72 72),Z35,Z35⟩,⟨Z1031,(R (R Z6754 u34 34) u98 98),Z1031,Z1031⟩,⟨Z2235,Z7669,Z2235,Z2235⟩,(R Z3076 u59 59)⟩,⟨⟨(R u65 Z441 65),Z5082,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1198,(R (R Z6983 u30 30) u94 94),Z1198,Z1198⟩,⟨Z2449,Z7823,Z2449,Z2449⟩,Z3303⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5191,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u27 Z1566 27),(R (R Z7250 u34 34) u98 98),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2654,Z3647⟩,⟨⟨(R Z824 u72 72),Z5487,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1870 u98 98),Z7472,(R Z1870 u98 98),(R Z1870 u98 98)⟩,Z2868,(R (R Z4745 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4884 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1073,Z6822,Z1073,Z1073⟩,⟨Z2261,(R (R Z7719 u30 30) u94 94),Z2261,Z2261⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨Z510,Z5105,Z510,Z510⟩,⟨Z1238,Z7021,Z1238,Z1238⟩,Z2475,Z3352⟩,⟨⟨Z701,Z5297,Z701,Z701⟩,⟨Z1641,Z7295,Z1641,Z1641⟩,Z2679,Z3750⟩,⟨⟨Z884,Z5749,Z884,Z884⟩,⟨(R u103 (R u101 Z2000 101) 103),(R (R Z7524 u34 34) u98 98),(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,Z2892,(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4901 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1111,Z6848,Z1111,Z1111⟩,⟨(R u38 Z2347 38),(R (R Z7747 u34 34) u98 98),(R u38 Z2347 38),(R u38 Z2347 38)⟩,Z3211⟩,⟨⟨Z593,Z5150,Z593,Z593⟩,⟨(R u91 Z1379 91),(R (R Z7130 u34 34) u98 98),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R Z2537 u97 97) u117 117),Z3443⟩,⟨⟨Z729,Z5380,Z729,Z729⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z7353 u34 34) u98 98),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,Z2764,Z3820⟩,⟨⟨Z931,Z5793,Z931,Z931⟩,⟨Z2130,(R (R Z7584 u30 30) u94 94),Z2130,Z2130⟩,Z2910,(R (R Z4789 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5053,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1151,(R (R Z6922 u34 34) u98 98),Z1151,Z1151⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z7763 u34 34) u98 98),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,Z3269⟩,⟨⟨Z615,Z5172,Z615,Z615⟩,⟨(R u91 Z1427 91),Z7198,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2594,Z3524⟩,⟨⟨Z774,Z5404,Z774,Z774⟩,⟨Z1837,(R (R (R (R Z7434 u30 30) u34 34) u94 94) u98 98),Z1837,Z1837⟩,Z2815,Z3868⟩,⟨⟨(R u91 Z982 91),Z5859,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z2193 u59 59),Z7628,(R Z2193 u59 59),(R Z2193 u59 59)⟩,(R u57 Z2954 57),(R (R Z4815 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4822 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1005,Z5865,Z1005,Z1005⟩,⟨(R Z2222 u123 123),(R (R Z7646 u34 34) u98 98),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u121 Z2977 121)⟩,⟨⟨Z300,Z5065,Z300,Z300⟩,⟨Z1168,Z6937,Z1168,Z1168⟩,⟨Z2436,(R (R Z7768 u34 34) u98 98),Z2436,Z2436⟩,Z3276⟩,⟨⟨(R Z639 u5 5),Z5178,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R (R Z1469 u25 25) u30 30),Z7212,(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,(R Z2642 u123 123),Z3550⟩,⟨⟨Z790,Z5411,Z790,Z790⟩,⟨Z1853,(R (R Z7442 u30 30) u94 94),Z1853,Z1853⟩,Z2837,Z3879⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4864 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1037,Z6776,Z1037,Z1037⟩,⟨Z2241,(R (R (R (R Z7690 u30 30) u34 34) u94 94) u98 98),Z2241,Z2241⟩,(R Z3100 u123 123)⟩,⟨⟨Z471,Z5088,Z471,Z471⟩,⟨Z1205,(R (R Z6993 u34 34) u98 98),Z1205,Z1205⟩,⟨Z2458,Z7848,Z2458,Z2458⟩,Z3310⟩,⟨⟨Z675,Z5214,Z675,Z675⟩,⟨(R u91 Z1586 91),(R (R Z7255 u34 34) u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2659,Z3691⟩,⟨⟨(R Z829 u72 72),Z5500,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u38 (R u37 Z1914 37) 38),(R (R Z7501 u30 30) u94 94),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,Z2875,(R (R Z4754 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4889 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1093 u69 69) u117 117),(R (R Z6835 u30 30) u94 94),(R (R Z1093 u69 69) u117 117),(R (R Z1093 u69 69) u117 117)⟩,⟨Z2268,(R (R Z7736 u34 34) u98 98),Z2268,Z2268⟩,(R Z3181 u30 30)⟩,⟨⟨(R u91 Z550 91),Z5111,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1251 u72 72),(R (R Z7057 u30 30) u94 94),(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2480,Z3373⟩,⟨⟨Z710,Z5321,Z710,Z710⟩,⟨Z1652,Z7317,Z1652,Z1652⟩,Z2687,Z3757⟩,⟨⟨Z911,Z5771,Z911,Z911⟩,⟨(R u103 Z2042 103),(R (R Z7529 u34 34) u98 98),(R u103 Z2042 103),(R u103 Z2042 103)⟩,Z2898,(R (R Z4775 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,Z4962,Z182,Z182⟩,⟨Z1125,Z6865,Z1125,Z1125⟩,⟨(R (R Z2377 u102 102) u109 109),(R (R Z7752 u34 34) u98 98),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,Z3239⟩,⟨⟨Z603,Z5155,Z603,Z603⟩,⟨(R u91 Z1390 91),(R (R Z7135 u34 34) u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2565 u34 34),Z3469⟩,⟨⟨Z739,Z5385,Z739,Z739⟩,⟨Z1811,(R (R Z7359 u34 34) u98 98),Z1811,Z1811⟩,Z2792,Z3825⟩,⟨⟨(R u27 Z941 27),Z5824,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2147,(R (R Z7590 u34 34) u98 98),Z2147,Z2147⟩,(R u121 Z2933 121),(R (R Z4796 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4840 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1018,(R (R Z6720 u30 30) u94 94),Z1018,Z1018⟩,⟨Z2227,(R (R Z7650 u34 34) u98 98),Z2227,Z2227⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z5071,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1178,(R (R Z6949 u34 34) u98 98),Z1178,Z1178⟩,⟨Z2441,Z7784,Z2441,Z2441⟩,Z3289⟩,⟨⟨Z645,Z5182,Z645,Z645⟩,⟨(R (R Z1494 u89 89) u94 94),Z7230,(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩,Z2647,Z3596⟩,⟨⟨Z804,Z5416,Z804,Z804⟩,⟨Z1863,(R (R Z7447 u34 34) u98 98),Z1863,Z1863⟩,Z2860,Z3883⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4874 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1041,(R (R Z6796 u34 34) u98 98),Z1041,Z1041⟩,⟨Z2252,(R (R (R (R Z7694 u30 30) u34 34) u94 94) u98 98),Z2252,Z2252⟩,Z3105⟩,⟨⟨Z497,Z5095,Z497,Z497⟩,⟨(R Z1226 u8 8),(R (R Z6997 u34 34) u98 98),(R Z1226 u8 8),(R Z1226 u8 8)⟩,Z2465,Z3316⟩,⟨⟨Z682,Z5231,Z682,Z682⟩,⟨(R u91 Z1596 91),Z7261,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2663,Z3708⟩,⟨⟨(R u65 Z859 65),Z5542,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u103 (R u101 Z1987 101) 103),Z7507,(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,Z2881,(R (R Z4760 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4893 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1098,(R (R Z6841 u34 34) u98 98),Z1098,Z1098⟩,⟨Z2272,(R (R Z7740 u34 34) u98 98),Z2272,Z2272⟩,Z3198⟩,⟨⟨Z560,Z5129,Z560,Z560⟩,⟨Z1353,(R (R Z7085 u34 34) u98 98),Z1353,Z1353⟩,Z2487,Z3385⟩,⟨⟨(R Z720 u94 94),Z5354,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1656 u94 94),(R (R Z7333 u34 34) u98 98),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2693,Z3776⟩,⟨⟨Z922,Z5779,Z922,Z922⟩,⟨(R (R Z2063 u72 72) u102 102),Z7546,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,Z2902,(R (R Z4780 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5018,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1133,Z6879,Z1133,Z1133⟩,⟨Z2382,(R (R Z7756 u34 34) u98 98),Z2382,Z2382⟩,(R Z3260 u123 123)⟩,⟨⟨Z608,Z5161,Z608,Z608⟩,⟨(R u27 Z1403 27),Z7155,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2580,Z3483⟩,⟨⟨Z755,Z5392,Z755,Z755⟩,⟨Z1824,Z7367,Z1824,Z1824⟩,(R (R Z2802 u102 102) u117 117),Z3858⟩,⟨⟨(R u91 Z967 91),Z5843,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2162,(R (R Z7594 u34 34) u98 98),Z2162,Z2162⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z4806 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4846 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1027,Z6732,Z1027,Z1027⟩,⟨Z2231,Z7663,Z2231,Z2231⟩,(R Z3073 u59 59)⟩,⟨⟨(R u1 Z411 1),Z5078,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1183,(R (R Z6971 u30 30) u94 94),Z1183,Z1183⟩,⟨Z2445,Z7808,Z2445,Z2445⟩,Z3299⟩,⟨⟨(R Z665 u69 69),Z5188,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1553,(R (R Z7244 u30 30) u94 94),Z1553,Z1553⟩,Z2651,Z3642⟩,⟨⟨Z816,Z5469,Z816,Z816⟩,⟨(R Z1867 u98 98),(R (R Z7451 u34 34) u98 98),(R Z1867 u98 98),(R Z1867 u98 98)⟩,Z2865,(R (R Z4734 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z4880 u8 8) u72 72),Z88,Z88⟩,⟨(R (R Z1067 u5 5) u53 53),Z6804,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z2258,(R (R Z7712 u30 30) u94 94),Z2258,Z2258⟩,(R u121 Z3132 121)⟩,⟨⟨Z507,Z5100,Z507,Z507⟩,⟨Z1232,Z7003,Z1232,Z1232⟩,Z2472,Z3326⟩,⟨⟨(R Z694 u30 30),Z5292,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1626,Z7275,Z1626,Z1626⟩,Z2667,Z3719⟩,⟨⟨(R u65 Z875 65),Z5649,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u103 (R u101 Z1997 101) 103),(R (R Z7519 u30 30) u94 94),(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,Z2889,(R (R Z4764 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4897 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1105,(R (R Z6845 u34 34) u98 98),Z1105,Z1105⟩,⟨Z2341,(R (R Z7744 u34 34) u98 98),Z2341,Z2341⟩,(R Z3208 u94 94)⟩,⟨⟨Z579,Z5135,Z579,Z579⟩,⟨(R Z1357 u89 89),(R (R (R (R Z7118 u30 30) u34 34) u94 94) u98 98),(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u121 Z2516 121),Z3413⟩,⟨⟨Z724,Z5377,Z724,Z724⟩,⟨Z1774,(R (R Z7349 u30 30) u94 94),Z1774,Z1774⟩,Z2698,Z3787⟩,⟨⟨Z927,Z5786,Z927,Z927⟩,⟨(R u121 Z2106 121),Z7574,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2906,(R (R Z4785 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,Z5029,Z247,Z247⟩,⟨(R Z1145 u94 94),(R (R Z6907 u34 34) u98 98),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2401,(R (R Z7760 u34 34) u98 98),Z2401,Z2401⟩,Z3265⟩,⟨⟨Z612,Z5165,Z612,Z612⟩,⟨(R u91 Z1424 91),(R (R Z7178 u34 34) u98 98),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2590 u98 98),Z3512⟩,⟨⟨Z771,Z5400,Z771,Z771⟩,⟨Z1828,(R (R Z7413 u34 34) u98 98),Z1828,Z1828⟩,Z2806,Z3862⟩,⟨⟨(R u91 Z977 91),Z5855,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z2169 u98 98),Z7599,(R Z2169 u98 98),(R Z2169 u98 98)⟩,(R u57 Z2949 57),(R (R Z4811 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4852 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,Z6760,Z1032,Z1032⟩,⟨Z2236,Z7678,Z2236,Z2236⟩,(R Z3077 u59 59)⟩,⟨⟨(R u65 Z443 65),Z5083,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1199,(R (R Z6985 u30 30) u94 94),Z1199,Z1199⟩,⟨Z2450,Z7826,Z2450,Z2450⟩,Z3305⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5192,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u27 Z1571 27),(R (R Z7251 u34 34) u98 98),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2655,Z3649⟩,⟨⟨(R Z825 u72 72),Z5491,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u38 (R u37 Z1907 37) 38),Z7475,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,Z2869,(R (R Z4747 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4885 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1079,(R (R (R (R Z6829 u30 30) u34 34) u94 94) u98 98),Z1079,Z1079⟩,⟨Z2263,(R (R Z7721 u30 30) u94 94),Z2263,Z2263⟩,Z3158⟩,⟨⟨Z511,Z5106,Z511,Z511⟩,⟨Z1240,Z7022,Z1240,Z1240⟩,Z2476,Z3353⟩,⟨⟨Z702,Z5308,Z702,Z702⟩,⟨Z1642,(R (R Z7296 u30 30) u94 94),Z1642,Z1642⟩,Z2680,Z3752⟩,⟨⟨Z895,Z5758,Z895,Z895⟩,⟨(R u103 Z2009 103),(R (R Z7525 u34 34) u98 98),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2893,(R (R Z4768 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4902 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1114,Z6849,Z1114,Z1114⟩,⟨Z2348,(R (R Z7748 u34 34) u98 98),Z2348,Z2348⟩,Z3219⟩,⟨⟨Z596,Z5151,Z596,Z596⟩,⟨(R u91 Z1380 91),(R (R Z7131 u34 34) u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2541,Z3445⟩,⟨⟨Z731,Z5381,Z731,Z731⟩,⟨(R u103 Z1797 103),(R (R Z7354 u34 34) u98 98),(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2766,Z3821⟩,⟨⟨Z932,Z5797,Z932,Z932⟩,⟨(R Z2139 u34 34),(R (R Z7585 u30 30) u94 94),(R Z2139 u34 34),(R Z2139 u34 34)⟩,(R u57 Z2917 57),(R (R Z4792 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5059,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1152,Z6926,Z1152,Z1152⟩,⟨(R Z2407 u39 39),(R (R Z7764 u34 34) u98 98),(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z3270⟩,⟨⟨Z616,Z5174,Z616,Z616⟩,⟨(R u91 Z1428 91),Z7199,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2600,Z3525⟩,⟨⟨Z775,Z5405,Z775,Z775⟩,⟨Z1838,(R (R Z7438 u30 30) u94 94),Z1838,Z1838⟩,Z2824,Z3873⟩,⟨⟨Z985,Z5860,Z985,Z985⟩,⟨(R Z2217 u123 123),(R (R (R (R Z7633 u30 30) u34 34) u94 94) u98 98),(R Z2217 u123 123),(R Z2217 u123 123)⟩,(R u121 Z2973 121),(R (R Z4816 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4823 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1008,Z5866,Z1008,Z1008⟩,⟨Z2223,(R (R Z7647 u34 34) u98 98),Z2223,Z2223⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z5066,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1175,Z6942,Z1175,Z1175⟩,⟨Z2438,Z7769,Z2438,Z2438⟩,Z3277⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z5179,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R (R Z1470 u25 25) u30 30),(R (R Z7217 u34 34) u98 98),(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,(R Z2644 u123 123),Z3572⟩,⟨⟨(R Z799 u8 8),Z5412,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1854,(R (R Z7444 u34 34) u98 98),Z1854,Z1854⟩,(R u103 Z2838 103),Z3880⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4865 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1038,Z6778,Z1038,Z1038⟩,⟨Z2242,(R (R (R (R Z7691 u30 30) u34 34) u94 94) u98 98),Z2242,Z2242⟩,(R Z3101 u123 123)⟩,⟨⟨Z481,Z5090,Z481,Z481⟩,⟨Z1208,(R (R Z6994 u34 34) u98 98),Z1208,Z1208⟩,Z2461,Z3311⟩,⟨⟨Z676,Z5215,Z676,Z676⟩,⟨(R u91 Z1590 91),(R (R Z7256 u34 34) u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2660,Z3692⟩,⟨⟨Z830,Z5503,Z830,Z830⟩,⟨(R u38 (R u37 Z1915 37) 38),(R (R Z7502 u34 34) u98 98),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,Z2876,(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4890 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1094 u69 69) u117 117),(R (R Z6837 u30 30) u94 94),(R (R Z1094 u69 69) u117 117),(R (R Z1094 u69 69) u117 117)⟩,⟨Z2269,(R (R Z7737 u34 34) u98 98),Z2269,Z2269⟩,(R Z3183 u30 30)⟩,⟨⟨(R u91 Z554 91),Z5112,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1252 u72 72),(R (R Z7058 u34 34) u98 98),(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2481,Z3378⟩,⟨⟨Z712,Z5330,Z712,Z712⟩,⟨(R Z1653 u94 94),(R (R Z7322 u34 34) u98 98),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2688,Z3760⟩,⟨⟨Z914,Z5774,Z914,Z914⟩,⟨(R u103 Z2043 103),(R (R Z7530 u34 34) u98 98),(R u103 Z2043 103),(R u103 Z2043 103)⟩,Z2899,(R (R Z4776 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z5013,Z187,Z187⟩,⟨Z1127,Z6867,Z1127,Z1127⟩,⟨(R (R Z2379 u102 102) u109 109),(R (R Z7753 u34 34) u98 98),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,Z3240⟩,⟨⟨Z604,Z5157,Z604,Z604⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7136 u34 34) u98 98),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2568,Z3470⟩,⟨⟨Z752,Z5387,Z752,Z752⟩,⟨(R Z1815 u97 97),(R (R Z7360 u34 34) u98 98),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2794,Z3829⟩,⟨⟨(R u27 Z951 27),Z5833,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z2150,(R (R Z7591 u34 34) u98 98),Z2150,Z2150⟩,(R u121 Z2939 121),(R (R Z4797 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4842 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1021,(R (R Z6721 u34 34) u98 98),Z1021,Z1021⟩,⟨Z2228,(R (R Z7651 u34 34) u98 98),Z2228,Z2228⟩,(R u121 Z2982 121)⟩,⟨⟨(R u103 Z346 103),Z5072,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1180,Z6959,Z1180,Z1180⟩,⟨Z2442,Z7799,Z2442,Z2442⟩,Z3294⟩,⟨⟨Z647,Z5183,Z647,Z647⟩,⟨(R (R Z1495 u89 89) u94 94),Z7231,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,Z2648,Z3613⟩,⟨⟨Z809,Z5417,Z809,Z809⟩,⟨Z1864,(R (R Z7448 u34 34) u98 98),Z1864,Z1864⟩,Z2861,Z3884⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4875 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1042,Z6797,Z1042,Z1042⟩,⟨Z2253,(R (R (R (R Z7695 u30 30) u34 34) u94 94) u98 98),Z2253,Z2253⟩,(R u57 Z3106 57)⟩,⟨⟨Z499,Z5096,Z499,Z499⟩,⟨(R Z1227 u8 8),(R (R Z6998 u34 34) u98 98),(R Z1227 u8 8),(R Z1227 u8 8)⟩,Z2466,Z3317⟩,⟨⟨Z684,Z5261,Z684,Z684⟩,⟨(R u91 Z1597 91),Z7265,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2664,Z3712⟩,⟨⟨(R u65 Z862 65),Z5548,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u103 (R u101 Z1988 101) 103),(R (R (R (R Z7512 u30 30) u34 34) u94 94) u98 98),(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,Z2886,(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,(R (R Z4894 u8 8) u72 72),Z139,Z139⟩,⟨Z1099,(R (R Z6842 u34 34) u98 98),Z1099,Z1099⟩,⟨Z2274,(R (R Z7741 u34 34) u98 98),Z2274,Z2274⟩,Z3201⟩,⟨⟨Z565,Z5131,Z565,Z565⟩,⟨(R (R Z1354 u89 89) u94 94),(R (R Z7097 u34 34) u98 98),(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,Z2488,Z3386⟩,⟨⟨(R Z721 u94 94),Z5373,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1658 u94 94),(R (R (R (R Z7343 u30 30) u34 34) u94 94) u98 98),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2695,Z3780⟩,⟨⟨Z923,Z5780,Z923,Z923⟩,⟨(R u57 Z2067 57),Z7549,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2903,(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,Z5021,Z191,Z191⟩,⟨Z1134,(R (R Z6890 u30 30) u94 94),Z1134,Z1134⟩,⟨Z2388,(R (R Z7757 u34 34) u98 98),Z2388,Z2388⟩,(R Z3262 u123 123)⟩,⟨⟨Z609,Z5162,Z609,Z609⟩,⟨(R u91 Z1421 91),Z7164,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2582,Z3489⟩,⟨⟨Z758,Z5394,Z758,Z758⟩,⟨Z1825,Z7373,Z1825,Z1825⟩,(R (R Z2803 u102 102) u117 117),Z3859⟩,⟨⟨(R u91 Z970 91),Z5847,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z2165 u98 98),(R (R Z7595 u34 34) u98 98),(R Z2165 u98 98),(R Z2165 u98 98)⟩,Z2946,(R (R Z4807 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4847 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1028,(R (R Z6737 u30 30) u94 94),Z1028,Z1028⟩,⟨Z2232,Z7667,Z2232,Z2232⟩,(R Z3074 u59 59)⟩,⟨⟨(R u65 Z434 65),Z5079,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1196,(R (R Z6972 u34 34) u98 98),Z1196,Z1196⟩,⟨Z2446,Z7818,Z2446,Z2446⟩,Z3301⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5189,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u27 Z1554 27),(R (R Z7248 u34 34) u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2652,Z3644⟩,⟨⟨Z819,Z5470,Z819,Z819⟩,⟨(R Z1868 u98 98),(R (R Z7452 u34 34) u98 98),(R Z1868 u98 98),(R Z1868 u98 98)⟩,Z2866,(R (R Z4741 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4882 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1068 u5 5) u53 53),(R (R Z6808 u34 34) u98 98),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z2259,(R (R Z7714 u30 30) u94 94),Z2259,Z2259⟩,(R u121 Z3138 121)⟩,⟨⟨Z508,Z5101,Z508,Z508⟩,⟨Z1234,Z7016,Z1234,Z1234⟩,Z2473,Z3341⟩,⟨⟨Z698,Z5293,Z698,Z698⟩,⟨(R Z1629 u30 30),Z7279,(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z2670,Z3722⟩,⟨⟨(R Z878 u89 89),Z5667,(R Z878 u89 89),(R Z878 u89 89)⟩,⟨(R u103 (R u101 Z1998 101) 103),(R (R Z7522 u34 34) u98 98),(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,Z2890,(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4898 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1107,(R (R Z6846 u34 34) u98 98),Z1107,Z1107⟩,⟨Z2342,(R (R Z7745 u34 34) u98 98),Z2342,Z2342⟩,(R Z3209 u94 94)⟩,⟨⟨Z580,Z5136,Z580,Z580⟩,⟨(R u27 Z1363 27),(R (R Z7128 u34 34) u98 98),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u121 Z2523 121),Z3415⟩,⟨⟨Z726,Z5378,Z726,Z726⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z7350 u30 30) u94 94),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,Z2699,Z3799⟩,⟨⟨Z929,Z5787,Z929,Z929⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R (R (R Z7578 u30 30) u34 34) u94 94) u98 98),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z2907,(R (R Z4787 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u38 Z267 38),Z5033,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1147 u94 94),Z6913,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R (R Z2403 u39 39) u45 45),(R (R Z7761 u34 34) u98 98),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,Z3266⟩,⟨⟨Z613,Z5169,Z613,Z613⟩,⟨(R u91 Z1425 91),(R (R Z7191 u30 30) u94 94),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R Z2591 u98 98),Z3517⟩,⟨⟨Z772,Z5401,Z772,Z772⟩,⟨Z1835,(R (R Z7424 u34 34) u98 98),Z1835,Z1835⟩,Z2811,Z3863⟩,⟨⟨(R u91 Z979 91),Z5856,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2170,Z7614,Z2170,Z2170⟩,(R u57 Z2951 57),(R (R Z4812 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4855 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1033,Z6767,Z1033,Z1033⟩,⟨Z2237,Z7683,Z2237,Z2237⟩,Z3093⟩,⟨⟨(R Z455 u89 89),Z5084,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1200,(R (R Z6986 u30 30) u94 94),Z1200,Z1200⟩,⟨Z2452,Z7827,Z2452,Z2452⟩,Z3306⟩,⟨⟨Z671,Z5197,Z671,Z671⟩,⟨(R u91 Z1580 91),(R (R Z7252 u34 34) u98 98),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2656,Z3651⟩,⟨⟨Z826,Z5493,Z826,Z826⟩,⟨(R u38 (R u37 Z1908 37) 38),Z7479,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,Z2870,(R (R Z4751 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4886 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1089 u69 69),(R (R Z6830 u30 30) u94 94),(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨Z2264,(R (R Z7733 u34 34) u98 98),Z2264,Z2264⟩,Z3172⟩,⟨⟨(R u27 Z531 27),Z5107,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1242,Z7023,Z1242,Z1242⟩,Z2477,Z3357⟩,⟨⟨Z704,Z5309,Z704,Z704⟩,⟨Z1649,(R (R Z7297 u34 34) u98 98),Z1649,Z1649⟩,Z2681,Z3754⟩,⟨⟨Z896,Z5761,Z896,Z896⟩,⟨Z2011,(R (R Z7526 u34 34) u98 98),Z2011,Z2011⟩,Z2895,(R (R Z4770 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,(R (R Z4903 u8 8) u72 72),Z175,Z175⟩,⟨(R Z1119 u30 30),Z6852,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2371,(R (R Z7749 u34 34) u98 98),Z2371,Z2371⟩,(R Z3233 u59 59)⟩,⟨⟨Z598,Z5152,Z598,Z598⟩,⟨(R u91 Z1381 91),(R (R Z7132 u34 34) u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2554,Z3446⟩,⟨⟨Z733,Z5382,Z733,Z733⟩,⟨(R u103 Z1798 103),(R (R Z7356 u34 34) u98 98),(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2771,Z3822⟩,⟨⟨Z933,Z5799,Z933,Z933⟩,⟨Z2140,(R (R Z7586 u30 30) u94 94),Z2140,Z2140⟩,(R u57 Z2923 57),(R (R Z4793 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5061,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1158,Z6934,Z1158,Z1158⟩,⟨Z2418,(R (R Z7765 u34 34) u98 98),Z2418,Z2418⟩,Z3272⟩,⟨⟨Z617,Z5175,Z617,Z617⟩,⟨(R u91 Z1429 91),Z7203,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2616 u59 59),Z3531⟩,⟨⟨Z776,Z5408,Z776,Z776⟩,⟨Z1849,(R (R Z7439 u30 30) u94 94),Z1849,Z1849⟩,(R (R Z2827 u39 39) u53 53),Z3874⟩,⟨⟨Z989,Z5861,Z989,Z989⟩,⟨(R Z2219 u123 123),(R (R Z7643 u34 34) u98 98),(R Z2219 u123 123),(R Z2219 u123 123)⟩,(R u121 Z2974 121),(R (R Z4817 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23354 ok23354)
