import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s24361 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211631) (lf 57349) (lf 57349)) (node (lf 125906229502117) (lf 9298276029010826690656) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738221944865) (lf 129751499767816) (lf 35738221944865) (lf 35738221944865)) (node (lf 140753663525096) (lf 1044923081460269088) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 11543879812) (lf 7084306414808068325404) (lf 11543879812) (lf 11543879812)) (node (lf 33538393350181) (lf 1062947928283119636) (lf 33538393350181) (lf 33538393350181)) (node (lf 5839167571) (lf 792710506539778060) (lf 5839167571) (lf 5839167571)) (node (lf 16980598971) (lf 127550328717354) (lf 16980598971) (lf 16980598971))) (node (node (lf 88520954929301) (lf 9371756729744811786280) (lf 88520954929301) (lf 88520954929301)) (node (lf 1532083) (lf 1112510066856788028) (lf 1532083) (lf 1532083)) (node (lf 53332690051105) (lf 9932767252) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224686305) (lf 8560280145480326545468) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 103914386137229) (lf 8265006135112823734324) (lf 103914386137229) (lf 103914386137229)) (node (lf 855787295844221082) (lf 693629114774667272) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 108807456308923179341512744) (lf 8707854079378573721626) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211569))) (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 8486285992611741450374) (lf 806225706286743560) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115288670369) (lf 6936642381429482881036) (lf 106115288670369) (lf 106115288670369)) (node (lf 2056419) (lf 96768029491236) (lf 2056419) (lf 2056419))) (node (node (lf 1225023082331373576) (lf 9371756723147742019612) (lf 1225023082331373576) (lf 1225023082331373576)) (node (lf 103915460010125) (lf 98417028448288) (lf 103915460010125) (lf 103915460010125)) (node (lf 16443482325) (lf 76973196574732) (lf 16443482325) (lf 16443482325)) (node (lf 139104664527069) (lf 120953661784106) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85231410240267290920763402) (lf 9371954888128416448552) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9002857884217955877012) (lf 12013387856) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 126459139874978) (lf 81371243200532) (lf 126459139874978) (lf 126459139874978)) (node (lf 3318163) (lf 901190) (lf 3318163) (lf 3318163))) (node (node (lf 10805829783) (lf 8855337977568157040698) (lf 10805829783) (lf 10805829783)) (node (lf 35738221977645) (lf 738665111048454152) (lf 35738221977645) (lf 35738221977645)) (node (lf 7449960491) (lf 792721498568998944) (lf 7449960491) (lf 7449960491)) (lf 3375425))) (node (node (node (lf 1105927) (lf 1080962874132037643) (lf 1105927) (lf 1105927)) (node (lf 128104447402121) (lf 98415418392584) (lf 128104447402121) (lf 128104447402121)) (node (lf 15302557828) (lf 720652909012058124) (lf 15302557828) (lf 15302557828)) (node (lf 16712114389) (lf 990882084149657636) (lf 16712114389) (lf 16712114389))) (node (node (lf 46732801187861) (lf 9150620974244193681436) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702695) (lf 90165322604580) (lf 11879702695) (lf 11879702695)) (node (lf 8255135771) (lf 1152998479011627020) (lf 8255135771) (lf 8255135771)) (node (lf 140754603163894) (lf 990888681219424304) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 33537051025429) (lf 7084387488397454164012) (lf 33537051025429) (lf 33537051025429)) (node (lf 2023575) (lf 5682227753418909384712) (lf 2023575) (lf 2023575)) (node (lf 15638241445) (lf 84669777657882) (lf 15638241445) (lf 15638241445)) (node (lf 3227925) (lf 1062970465587003472) (lf 3227925) (lf 3227925))) (node (node (lf 106113677893785) (lf 9298239982621621616704) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472885) (lf 74774173007880) (lf 139101174472885) (lf 139101174472885)) (node (lf 1135039063399366828) (lf 8707655924293503942688) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3211601))) (node (node (node (lf 110511187370117) (lf 8486276976612030644248) (lf 110511187370117) (lf 110511187370117)) (node (lf 90067113590792198824411146) (lf 990890333708189708) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 745539) (lf 8707601870102859120652) (lf 745539) (lf 745539)) (node (lf 113643749955258445950943288) (lf 96761721258026) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 2080579607) (lf 9372026940224896368670) (lf 2080579607) (lf 2080579607)) (node (lf 132504104607919) (lf 12013387818) (lf 132504104607919) (lf 132504104607919)) (node (lf 123160135106716) (lf 81369229508628) (lf 123160135106716) (lf 123160135106716)) (node (lf 70926889590881) (lf 96764405989424) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 88521223397525) (lf 8855473077860397006892) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526425) (lf 6493920521460625080328) (lf 12953526425) (lf 12953526425)) (node (lf 66528037642343) (lf 1044919782925189146) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195173) (lf 901214) (lf 3195173) (lf 3195173))) (node (node (lf 1351717) (lf 9298239987019668127816) (lf 1351717) (lf 1351717)) (node (lf 4228341807) (lf 74772159971336) (lf 4228341807) (lf 4228341807)) (node (lf 62129856913457) (lf 10738073632) (lf 62129856913457) (lf 62129856913457)) (lf 3318163)))) (node (node (node (node (lf 155659) (lf 3342703) (lf 155659) (lf 155659)) (node (lf 8412490009117514285188) (lf 9150621013826612281444) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 96716463925156082222497824) (lf 8707854069482969071624) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 958563) (lf 1044923081863004192) (lf 958563) (lf 958563))) (node (node (lf 11678236806) (lf 9297915703657241051164) (lf 11678236806) (lf 11678236806)) (node (lf 59927477755949) (lf 806241100657721370) (lf 59927477755949) (lf 59927477755949)) (node (lf 14430134419) (lf 103363488743436) (lf 14430134419) (lf 14430134419)) (node (lf 70926889492573) (lf 120952453726250) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 101715631349909) (lf 9297996775047603634216) (lf 101715631349909) (lf 101715631349909)) (node (lf 31339638464533) (lf 2023494) (lf 31339638464533) (lf 31339638464533)) (node (lf 70925010313297) (lf 1062930883168305172) (lf 70925010313297) (lf 70925010313297)) (node (lf 141303419248833) (lf 103361475756092) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 6936696433977169445004) (lf 8855337974269622157364) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1126004372998078618) (lf 8559982879317617229832) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 132506789404841) (lf 84669778083866) (lf 132506789404841) (lf 132506789404841)) (lf 3408183))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241161) (lf 98415417835528) (lf 57727112241161) (lf 57727112241161)) (node (lf 7121298999747529801888) (lf 8559955859918876213260) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1859763) (lf 846766894597242916) (lf 1859763) (lf 1859763))) (node (node (lf 5570207763) (lf 8265006121918684200988) (lf 5570207763) (lf 5570207763)) (node (lf 846773498580074636) (lf 87966299349024) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1098999269653364884) (lf 129751768203276) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9445872513900345131228) (lf 1062977062656868394) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 87421711769747) (lf 8855473075661373751336) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564857) (lf 16577790056) (lf 1564857) (lf 1564857)) (node (lf 59930430971941) (lf 87971265249306) (lf 59930430971941) (lf 59930430971941)) (node (lf 3178761) (lf 127550328913990) (lf 3178761) (lf 3178761))) (node (node (lf 855771900802187414) (lf 9372026955618059157562) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 68723839311917) (lf 8707601867903835865096) (lf 68723839311917) (lf 68723839311917)) (node (lf 110016382146554406048989228) (lf 10737762336) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3547567))) (node (node (node (lf 1122439) (lf 1080987063388209219) (lf 1122439) (lf 1122439)) (node (lf 101716168319113) (lf 806229005090111500) (lf 101716168319113) (lf 101716168319113)) (node (lf 12027664485213765386246) (lf 87970325725196) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443547861) (lf 90167336108068) (lf 16443547861) (lf 16443547861))) (node (node (lf 83418980840616371656237060) (lf 9298275991627431346204) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35737416622121) (lf 990890335318802468) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332555816989) (lf 8559982885914686996500) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105473) (lf 120958090969136) (lf 2105473) (lf 2105473))) (node (node (lf 51131384569883) (lf 8855301941074556616748) (lf 51131384569883) (lf 51131384569883)) (node (lf 3825639449) (lf 6936606350433440595976) (lf 3825639449) (lf 3825639449)) (node (lf 16443547813) (lf 8117360110635189665818) (lf 16443547813) (lf 16443547813)) (node (lf 3424537) (lf 7382745168) (lf 3424537) (lf 3424537))) (node (node (lf 864779649745649816) (lf 9372081002112122585152) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139100905971885) (lf 96766150443016) (lf 139100905971885) (lf 139100905971885)) (node (lf 13503584177088541573222) (lf 8117414157129253093408) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3342673))) (node (node (node (lf 900812293645844612) (lf 8855247886883911794712) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 90068884532267569981440010) (lf 98415686828044) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6241787981) (lf 76970511908876) (lf 6241787981) (lf 6241787981)) (node (lf 1153058410315284712) (lf 96763331870762) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10268893319) (lf 7084324435803647606824) (lf 10268893319) (lf 10268893319)) (node (lf 132504104607913) (lf 98418102501424) (lf 132504104607913) (lf 132504104607913)) (node (lf 53332690034775) (lf 792714903646765076) (lf 53332690034775) (lf 53332690034775)) (node (lf 70926889394241) (lf 12617039932) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 86322065875085) (lf 9298276000423524368428) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622809) (lf 81372987424776) (lf 16711622809) (lf 16711622809)) (node (lf 66527500754985) (lf 990876586591518746) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326245) (lf 15838593132) (lf 3326245) (lf 3326245))) (node (node (lf 88255274378863047984037892) (lf 9372026969911710318676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341855) (lf 1062924286098456584) (lf 8523341855) (lf 8523341855)) (node (lf 62129722695761) (lf 1062937480238071840) (lf 62129722695761) (lf 62129722695761)) (lf 3391845)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 9298240003512342544486) (lf 1368103) (lf 1368103)) (node (lf 96718788228420168508112928) (lf 74774173433864) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 2056437) (lf 90165322530852) (lf 2056437) (lf 2056437))) (node (node (lf 3288604685) (lf 8855211860285916020764) (lf 3288604685) (lf 3288604685)) (node (lf 59926403915789) (lf 98416626106394) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327672045589) (lf 990868890010042380) (lf 64327672045589) (lf 64327672045589)) (node (lf 114852675792889672658288700) (lf 7382630442) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 720660063086346376) (lf 9298023796645367906344) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 93091568025198314593337364) (lf 1466448) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 141302345474209) (lf 127553281785876) (lf 141302345474209) (lf 141302345474209)) (node (lf 9482770506746634698944) (lf 127550328799302) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 34636831121435) (lf 9371954894725486215220) (lf 34636831121435) (lf 34636831121435)) (node (lf 35738222026781) (lf 6493974564656153624584) (lf 35738222026781) (lf 35738222026781)) (node (lf 132506789159081) (lf 6936714450018637217824) (lf 132506789159081) (lf 132506789159081)) (lf 3440955))) (node (node (node (lf 11074084997) (lf 864783491928686632) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999397) (lf 98415418146824) (lf 57728185999397) (lf 57728185999397)) (node (lf 581699) (lf 693631313126834188) (lf 581699) (lf 581699)) (node (lf 8121131109) (lf 846766897281597476) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403111059) (lf 8855392004271011168284) (lf 10403111059) (lf 10403111059)) (node (lf 1062952877763625100) (lf 16577200160) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16510542034) (lf 8707854071681992327180) (lf 16510542034) (lf 16510542034)) (node (lf 9335178535360133824700) (lf 96762392526896) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 102265051635858) (lf 9298275998224501112872) (lf 102265051635858) (lf 102265051635858)) (node (lf 1564851) (lf 120958292443228) (lf 1564851) (lf 1564851)) (node (lf 13134604257418583777316) (lf 738675006653104154) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3260685) (lf 14764703824) (lf 3260685) (lf 3260685))) (node (node (lf 6509830173) (lf 8855392024062220468288) (lf 6509830173) (lf 6509830173)) (node (lf 68723570810909) (lf 846751500763217928) (lf 68723570810909) (lf 68723570810909)) (node (lf 132507057823917) (lf 87968312541216) (lf 132507057823917) (lf 132507057823917)) (lf 3293511))) (node (node (node (lf 1368199) (lf 6346382606463792283672) (lf 1368199) (lf 1368199)) (node (lf 128104984289417) (lf 98415686270988) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535120453641) (lf 8707583855704349605900) (lf 44535120453641) (lf 44535120453641)) (node (lf 1040503) (lf 11006754852) (lf 1040503) (lf 1040503))) (node (node (lf 117110136316053) (lf 9297915704756752678942) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362477613) (lf 98418102239274) (lf 4362477613) (lf 4362477613)) (node (lf 105181121531399715726917660) (lf 87970862596116) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 70927023841345) (lf 11812061232) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 33537319477261) (lf 8265042159511796252716) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120705081) (lf 8117197971152999383048) (lf 8120705081) (lf 8120705081)) (node (lf 1108013067185963174) (lf 103364428267546) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3244315) (lf 129749754937424) (lf 3244315) (lf 3244315))) (node (node (lf 1008911880453062808) (lf 9371954905720602493000) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9298023808194401697948) (lf 792708308590264328) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13503584176538450182190) (lf 846764698258341920) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3539291))) (node (node (node (lf 106507) (lf 8855446045267516456984) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 806232304161914900) (lf 26941055131661) (lf 26941055131661)) (node (lf 6241755149) (lf 1044912086343565324) (lf 6241755149) (lf 6241755149)) (node (lf 1153058410315186360) (lf 12616957994) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429642887) (lf 7084333443002902364200) (lf 14429642887) (lf 14429642887)) (node (lf 1080969475564880040) (lf 98418102616112) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 69825498701855) (lf 792714905660030996) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926084087873) (lf 103361475559484) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 121506572230797) (lf 8486403089496225153070) (lf 121506572230797) (lf 121506572230797)) (node (lf 67624059232283) (lf 8707529810309797806088) (lf 67624059232283) (lf 67624059232283)) (node (lf 62129454227497) (lf 84669777969178) (lf 62129454227497) (lf 62129454227497)) (node (lf 3195179) (lf 8707908158857985982556) (lf 3195179) (lf 3195179))) (node (node (lf 125905424130211) (lf 9372026971011221946454) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114341567) (lf 990866690986868744) (lf 17114341567) (lf 17114341567)) (node (lf 62129722499121) (lf 10738188320) (lf 62129722499121) (lf 62129722499121)) (lf 3309929)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 11342766215) (lf 9372081028500401651824) (lf 11342766215) (lf 11342766215)) (node (lf 106115557171377) (lf 1062924286232985608) (lf 106115557171377) (lf 106115557171377)) (node (lf 2056439) (lf 1062939679261016100) (lf 2056439) (lf 2056439))) (node (node (lf 5436088329) (lf 8264952078723155656732) (lf 5436088329) (lf 5436088329)) (node (lf 130304007577765) (lf 1062947928685772826) (lf 130304007577765) (lf 130304007577765)) (node (lf 1531287651155091476) (lf 76973196492812) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 139105067049149) (lf 15838576682) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1269787) (lf 9150485872852442087464) (lf 1269787) (lf 1269787)) (node (lf 6936804533563976614036) (lf 12013256784) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 106993846205060452603936802) (lf 8560280123490093989908) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3195139) (lf 14764703814) (lf 3195139) (lf 3195139))) (node (node (lf 10551960982613844549654) (lf 8265006138411358617658) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 68723570860085) (lf 720650714552205320) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449976939) (lf 8117306070738196004896) (lf 7449976939) (lf 7449976939)) (lf 3195197))) (node (node (node (lf 1155205) (lf 1134999473396146216) (lf 1155205) (lf 1155205)) (node (lf 97318121824421) (lf 135798813605896) (lf 97318121824421) (lf 97318121824421)) (node (lf 15302557896) (lf 8559982881516640485388) (lf 15302557896) (lf 15302557896)) (node (lf 8389566517) (lf 90166262284324) (lf 8389566517) (lf 8389566517))) (node (node (lf 1220629) (lf 8486529180390187106332) (lf 1220629) (lf 1220629)) (node (lf 61026049810471) (lf 98417296883748) (lf 61026049810471) (lf 61026049810471)) (node (lf 6376104027) (lf 8707908114877520871436) (lf 6376104027) (lf 6376104027)) (node (lf 70927023595583) (lf 1044931877553094704) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 18143888236557) (lf 7084360466799689891884) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564823) (lf 127555362209896) (lf 1564823) (lf 1564823)) (node (lf 15369789605) (lf 84667093303322) (lf 15369789605) (lf 15369789605)) (node (lf 3440913) (lf 901200) (lf 3440913) (lf 3440913))) (node (node (lf 106113677910173) (lf 9298167925027583557696) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557187765) (lf 990866690986557448) (lf 106115557187765) (lf 106115557187765)) (node (lf 1135039063399366828) (lf 96767761055776) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3260747))) (node (node (node (lf 4899282953) (lf 7084306412609045069848) (lf 4899282953) (lf 4899282953)) (node (lf 8560081976655523119240) (lf 98415686500364) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15570903176) (lf 738667309400621068) (lf 15570903176) (lf 15570903176)) (node (lf 2089207) (lf 1062939679261442084) (lf 2089207) (lf 2089207))) (node (node (lf 7822230218758660702340) (lf 8855337962174994251806) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751783085) (lf 2023466) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709890928797) (lf 738671708118220820) (lf 123709890928797) (lf 123709890928797)) (node (lf 70927023743073) (lf 8707854091473201627184) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 51129237020685) (lf 8855401020266358947884) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416622761) (lf 630578722004631560) (lf 12416622761) (lf 12416622761)) (node (lf 62129454243941) (lf 84667764621338) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490077) (lf 14764851292) (lf 3490077) (lf 3490077))) (node (node (lf 6644129827) (lf 8855473093253559795784) (lf 6644129827) (lf 6644129827)) (node (lf 4362592315) (lf 846751503045066760) (lf 4362592315) (lf 4362592315)) (node (lf 62129856946257) (lf 87967239028768) (lf 62129856946257) (lf 62129856946257)) (lf 3277149))) (node (node (node (lf 3020136461) (lf 8855148809891132719132) (lf 3020136461) (lf 3020136461)) (node (lf 59926403964965) (lf 98416223371284) (lf 59926403964965) (lf 59926403964965)) (node (lf 6510223433) (lf 792710504929165324) (lf 6510223433) (lf 6510223433)) (node (lf 8523833435) (lf 5369282602) (lf 8523833435) (lf 8523833435))) (node (node (lf 84626873552489231146975240) (lf 7084360464600666636328) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 483379) (lf 103366106071100) (lf 483379) (lf 483379)) (node (lf 12913288357932669026334) (lf 9932685332) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 141304358904001) (lf 127555966140476) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 121506840682645) (lf 7084387492795500675124) (lf 121506840682645) (lf 121506840682645)) (node (lf 94905178124558541550665754) (lf 693629112224530440) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66528037642281) (lf 129752707727386) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326251) (lf 1062977062791118952) (lf 3326251) (lf 3326251))) (node (node (lf 95119098552453) (lf 9371981940512506298464) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819226783) (lf 74774173319176) (lf 12819226783) (lf 12819226783)) (node (lf 70926083956785) (lf 990879885260718112) (lf 70926083956785) (lf 70926083956785)) (lf 3260781))))) (node (node (node (node (node (lf 548869) (lf 3244399) (lf 548869) (lf 548869)) (node (lf 125906229436549) (lf 9372063005305799114848) (lf 125906229436549) (lf 125906229436549)) (node (lf 70922862567473) (lf 9127706632) (lf 70922862567473) (lf 70922862567473)) (node (lf 132506990739632) (lf 1062937480238186528) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 11544002701) (lf 8412471988117571960860) (lf 11544002701) (lf 11544002701)) (node (lf 26941055082509) (lf 1153019920830693396) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 8560081960708442816524) (lf 6107619411) (lf 6107619411)) (node (lf 17114816699) (lf 129749620408362) (lf 17114816699) (lf 17114816699))) (node (node (lf 84122774184073) (lf 7084387486198430908456) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466531) (lf 1062952878165819452) (lf 1466531) (lf 1466531)) (node (lf 70925010329681) (lf 990873288056635412) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224686273) (lf 8707854098070271393852) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 121506572181645) (lf 8855301945472603127860) (lf 121506572181645) (lf 121506572181645)) (node (lf 1126004373065261234) (lf 84671522357256) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 108807751488355205487591464) (lf 990876587799576602) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3391797))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 806229004821676040) (lf 1384489) (lf 1384489)) (node (lf 141300197695665) (lf 666609715362562060) (lf 141300197695665) (lf 141300197695665)) (node (lf 2056403) (lf 8117360116132747804708) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 7084387479601361141788) (lf 1204243) (lf 1204243)) (node (lf 130304812884133) (lf 806241101060374560) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832803989) (lf 120955675049996) (lf 14832803989) (lf 14832803989)) (node (lf 139104664527037) (lf 127550328913962) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85232590831888008332066826) (lf 8486529186987256873000) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 516153) (lf 140749501890640) (lf 516153) (lf 516153)) (node (lf 1876069) (lf 1062930883302752276) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 120952588042310) (lf 3326211) (lf 3326211))) (node (node (lf 12819112095) (lf 9298167921729048674362) (lf 12819112095) (lf 12819112095)) (node (lf 35738221977629) (lf 90169080578056) (lf 35738221977629) (lf 35738221977629)) (node (lf 1941613) (lf 846764694902751264) (lf 1941613) (lf 1941613)) (lf 3408193))) (node (node (node (lf 4764803079) (lf 1080962874132160564) (lf 4764803079) (lf 4764803079)) (node (lf 101716705222821) (lf 135798813736968) (lf 101716705222821) (lf 101716705222821)) (node (lf 56630687899719) (lf 6493974566855176880140) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712114357) (lf 90166262366244) (lf 16712114357) (lf 16712114357))) (node (node (lf 83417800140907063963435012) (lf 9150666010240467468316) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819243183) (lf 98417297195044) (lf 12819243183) (lf 12819243183)) (node (lf 104576584825608357357961242) (lf 693635711173345300) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153061709118619838) (lf 96763332132912) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 51129237069845) (lf 8855274919476792344620) (lf 51129237069845) (lf 51129237069845)) (node (lf 9076653869361316282518) (lf 5903588682303826657288) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16443613413) (lf 792718201510559770) (lf 16443613413) (lf 16443613413)) (node (lf 3277077) (lf 120953661784144) (lf 3277077) (lf 3277077))) (node (node (lf 123705863938201) (lf 9372026958916594040896) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557073053) (lf 1152996279987814408) (lf 106115557073053) (lf 106115557073053)) (node (lf 62129856897071) (lf 792721502729797664) (lf 62129856897071) (lf 62129856897071)) (lf 3244369))) (node (node (node (lf 110512261243017) (lf 8855211858086892765208) (lf 110512261243017) (lf 110512261243017)) (node (lf 90068884478223274941366282) (lf 98415686696972) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 876611) (lf 738667312084975628) (lf 876611) (lf 876611)) (node (lf 13872528070710259515448) (lf 96762392346666) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5838675991) (lf 6420241649148895789096) (lf 5838675991) (lf 5838675991)) (node (lf 106114751766697) (lf 140749501890602) (lf 106114751766697) (lf 106114751766697)) (node (lf 1135030266232471708) (lf 9932455956) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70926889590849) (lf 8707908134668730171440) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 88521223397517) (lf 9150666019036560490540) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711688377) (lf 6936642379230459625480) (lf 16711688377) (lf 16711688377)) (node (lf 62129454243913) (lf 1062934181703106586) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227941) (lf 17180917854) (lf 3227941) (lf 3227941))) (node (node (lf 29140078370853) (lf 9372026963314640552008) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228341791) (lf 9127378952) (lf 4228341791) (lf 4228341791)) (node (lf 70926084202577) (lf 990879885126402080) (lf 70926084202577) (lf 70926084202577)) (lf 3375457)))) (node (node (node (node (lf 286739) (lf 3359091) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 9150666049822886068324) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788228421268288241696) (lf 990866692194926600) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 958547) (lf 1062937480372518944) (lf 958547) (lf 958547))) (node (node (lf 2214699017) (lf 6641602571436743295004) (lf 2214699017) (lf 2214699017)) (node (lf 59926672416781) (lf 1112485875318915098) (lf 59926672416781) (lf 59926672416781)) (node (lf 117661972979858) (lf 846753703142064140) (lf 117661972979858) (lf 117661972979858)) (node (lf 70926889492541) (lf 6308888618) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 101715094446217) (lf 9371783751342576058408) (lf 101715094446217) (lf 101715094446217)) (node (lf 33538661720085) (lf 120958292295750) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332555735073) (lf 81371243085844) (lf 53332555735073) (lf 53332555735073)) (node (lf 9482770506747171700960) (lf 655430) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 8117414155484147122316) (lf 8486511179185817124916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548349) (lf 8707556831907562078216) (lf 1548349) (lf 1548349)) (node (lf 132506789388489) (lf 1062934181837635610) (lf 132506789388489) (lf 132506789388489)) (lf 3424567))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 806241099449761800) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602264933595545776) (lf 666609718046916620) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1728691) (lf 103365099356196) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 8855301932278463594524) (lf 10134659219) (lf 10134659219)) (node (lf 1062952877965025444) (lf 98417028759584) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1761367) (lf 9396142092) (lf 1761367) (lf 1761367)) (node (lf 9445872513900345131196) (lf 129749754937386) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 837756402579759250) (lf 9150620980841263448104) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515687) (lf 16577822828) (lf 1515687) (lf 1515687)) (node (lf 64328477483045) (lf 8707583863400931000346) (lf 64328477483045) (lf 64328477483045)) (node (lf 3178765) (lf 129749620604998) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 8265042170506912530496) (lf 1318945) (lf 1318945)) (node (lf 68723839311901) (lf 738665113061720072) (lf 68723839311901) (lf 68723839311901)) (node (lf 110016824881924623630434348) (lf 990879885126090784) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3162439))) (node (node (node (lf 10134560903) (lf 1135030259721961539) (lf 10134560903) (lf 10134560903)) (node (lf 128104447385737) (lf 1112473779751305228) (lf 128104447385737) (lf 128104447385737)) (node (lf 12027736542807803314182) (lf 8117288045344570212364) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547829) (lf 120957285662756) (lf 16443547829) (lf 16443547829))) (node (node (lf 117108525670547) (lf 9372062967922403770396) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719401) (lf 1062947929356861476) (lf 3288719401) (lf 3288719401)) (node (lf 68725987057693) (lf 6493974571253223391252) (lf 68725987057693) (lf 68725987057693)) (node (lf 70927023841401) (lf 11811930160) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 18143888187405) (lf 9150449846254446313516) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120639541) (lf 630578719320277000) (lf 8120639541) (lf 8120639541)) (node (lf 9003074085041039229092) (lf 792718203121172506) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3490073) (lf 1062977062656868432) (lf 3490073) (lf 3490073))) (node (node (lf 1008894837821505688) (lf 8486466154184659615816) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 139100905906333) (lf 8117360100739585015816) (lf 139100905906333) (lf 139100905906333)) (node (lf 13503521126143666995246) (lf 846764697184600096) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3391829))) (node (node (node (lf 7379454317793297612932) (lf 8855301930079440338968) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1417261) (lf 135799082172428) (lf 1417261) (lf 1417261)) (node (lf 7315529805) (lf 76971182997516) (lf 7315529805) (lf 7315529805)) (node (lf 9445854497302812360888) (lf 1044931877552914474) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429659287) (lf 8855211866882985787432) (lf 14429659287) (lf 14429659287)) (node (lf 864788446912544936) (lf 11811577904) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 69825498701915) (lf 96766955749396) (lf 69825498701915) (lf 69825498701915)) (node (lf 70926621089889) (lf 990895278289109052) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 103914386186389) (lf 9372062976718496792620) (lf 103914386186389) (lf 103914386186389)) (node (lf 1531963) (lf 8117233999950018412552) (lf 1531963) (lf 1531963)) (node (lf 57731273269289) (lf 84668704227354) (lf 57731273269289) (lf 57731273269289)) (node (lf 3375401) (lf 1044956066809102428) (lf 3375401) (lf 3375401))) (node (node (lf 88255274414894044026257412) (lf 8855446079352376918102) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575611) (lf 74774173237256) (lf 12953575611) (lf 12953575611)) (node (lf 62129722695729) (lf 87968312852512) (lf 62129722695729) (lf 62129722695729)) (lf 3178857)))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (node (lf 3154452519) (lf 9372026979807314968678) (lf 3154452519) (lf 3154452519)) (node (lf 106115691421857) (lf 1152996279988240392) (lf 106115691421857) (lf 106115691421857)) (node (lf 2007267) (lf 11006197796) (lf 2007267) (lf 2007267))) (node (node (lf 5436088333) (lf 9297933718055750565916) (lf 5436088333) (lf 5436088333)) (node (lf 59927477723149) (lf 16577151002) (lf 59927477723149) (lf 59927477723149)) (node (lf 1531287651155091538) (lf 76972122750988) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 141304224768237) (lf 14764703786) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 828750302635278484) (lf 9371810772940340330536) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 93091568007182266614972436) (lf 974928) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 17181712604) (lf 129752305074196) (lf 17181712604) (lf 17181712604)) (node (lf 9482770504547611443392) (lf 129749620490310) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 52229017165851) (lf 8855473082258443518004) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723839311931) (lf 720650712538939400) (lf 68723839311931) (lf 68723839311931)) (node (lf 136904835670185) (lf 738678304516898848) (lf 136904835670185) (lf 136904835670185)) (lf 3506491))) (node (node (node (lf 1122437) (lf 1116985074618007563) (lf 1122437) (lf 1122437)) (node (lf 57727112224777) (lf 12013600776) (lf 57727112224777) (lf 57727112224777)) (node (lf 680003) (lf 693631313797922828) (lf 680003) (lf 680003)) (node (lf 8121131093) (lf 90165322760228) (lf 8121131093) (lf 8121131093))) (node (node (lf 14161207443) (lf 8855446047466539712540) (lf 14161207443) (lf 14161207443)) (node (lf 8707709976289488437388) (lf 990890335050367008) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 135254360342678) (lf 1044912086343991308) (lf 135254360342678) (lf 135254360342678)) (node (lf 9445872510601273245884) (lf 11811733552) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 102265185853586) (lf 9372062974519473537064) (lf 102265185853586) (lf 102265185853586)) (node (lf 1466535) (lf 127550328913971) (lf 1466535) (lf 1466535)) (node (lf 15638241507) (lf 90170288537626) (lf 15638241507) (lf 15638241507)) (node (lf 3293453) (lf 770128) (lf 3293453) (lf 3293453))) (node (node (lf 4362346521) (lf 8486511185782886891584) (lf 4362346521) (lf 4362346521)) (node (lf 68723570745373) (lf 74771488653320) (lf 68723570745373) (lf 68723570745373)) (node (lf 139104396091565) (lf 6936768493214165762080) (lf 139104396091565) (lf 139104396091565)) (lf 3162443))) (node (node (node (lf 1122313) (lf 6641530511643681980440) (lf 1122313) (lf 1122313)) (node (lf 128105521160329) (lf 135799081615372) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259986953) (lf 720652913575460876) (lf 57729259986953) (lf 57729259986953)) (node (lf 974951) (lf 990882084283973668) (lf 974951) (lf 974951))) (node (node (lf 6641530511650192507012) (lf 8486276979910565527582) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362477609) (lf 103366105989162) (lf 4362477609) (lf 4362477609)) (node (lf 105181121517887267174711324) (lf 8560009907512451268628) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 70927023808625) (lf 140749300564016) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 51129505521677) (lf 8486403088396713525292) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120639529) (lf 630578720930889736) (lf 8120639529) (lf 8120639529)) (node (lf 135255501365414) (lf 8117414153830718210074) (lf 135255501365414) (lf 135255501365414)) (node (lf 3277083) (lf 14764720220) (lf 3277083) (lf 3277083))) (node (node (lf 1335331) (lf 8486529204579442917448) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401632412) (lf 846751501434454024) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1974385) (lf 87966299504672) (lf 1974385) (lf 1974385)) (lf 3178845))) (node (node (node (lf 221195) (lf 8855473066865280729112) (lf 221195) (lf 221195)) (node (lf 59926672416811) (lf 98416223141908) (lf 59926672416811) (lf 59926672416811)) (node (lf 7315496973) (lf 1062926485121482764) (lf 7315496973) (lf 7315496973)) (node (lf 8523849851) (lf 990895278289027114) (lf 8523849851) (lf 8523849851))) (node (node (lf 7895918115861830975622) (lf 9297942731852075089960) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1080969475564863656) (lf 1044933531652653104) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 69825364451415) (lf 103364025614356) (lf 69825364451415) (lf 69825364451415)) (node (lf 116061638501487749844697152) (lf 12617121852) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 121508719730843) (lf 8855446057362144362542) (lf 121508719730843) (lf 121508719730843)) (node (lf 34638576050203) (lf 666607519023661064) (lf 34638576050203) (lf 34638576050203)) (node (lf 66527500738633) (lf 120956614574106) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244331) (lf 1062970465721352284) (lf 3244331) (lf 3244331))) (node (node (lf 125905692565667) (lf 8855464099248444571744) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819325103) (lf 74773099577352) (lf 12819325103) (lf 12819325103)) (node (lf 70926084153425) (lf 127554087092256) (lf 70926084153425) (lf 70926084153425)) (lf 3178861)))) (node (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (node (lf 15503532199) (lf 9372081032898448162936) (lf 15503532199) (lf 15503532199)) (node (lf 106115557105825) (lf 1152996279988371464) (lf 106115557105825) (lf 106115557105825)) (node (lf 2023651) (lf 90167335796772) (lf 2023651) (lf 2023651))) (node (node (lf 5436219401) (lf 8412526031313100505116) (lf 5436219401) (lf 5436219401)) (node (lf 103915728511117) (lf 98416626352154) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832804051) (lf 9395896332) (lf 14832804051) (lf 14832804051)) (node (lf 141304224653533) (lf 901162) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 32437673631771) (lf 8855446054063609479208) (lf 32437673631771) (lf 32437673631771)) (node (lf 9002857885867424759972) (lf 127555362160720) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15504023779) (lf 8707854076080038838292) (lf 15504023779) (lf 15504023779)) (node (lf 3227907) (lf 770118) (lf 3227907) (lf 3227907))) (node (node (lf 88521357615255) (lf 8855301948771138011194) (lf 88521357615255) (lf 88521357615255)) (node (lf 33539064438813) (lf 738665108498317320) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315742763) (lf 738678306127511584) (lf 7315742763) (lf 7315742763)) (lf 3244349))) (node (node (node (lf 11074183301) (lf 1080958476085649452) (lf 11074183301) (lf 11074183301)) (node (lf 92919941079177) (lf 1044933528968298504) (lf 92919941079177) (lf 92919941079177)) (node (lf 14228717700) (lf 693631315811188748) (lf 14228717700) (lf 14228717700)) (node (lf 7852433461) (lf 1044925280483328036) (lf 7852433461) (lf 7852433461))) (node (node (lf 29139004497941) (lf 9150611967044938924060) (lf 29139004497941) (lf 29139004497941)) (node (lf 61027123585067) (lf 806241101328810020) (lf 61027123585067) (lf 61027123585067)) (node (lf 6241869851) (lf 1044912086746726412) (lf 6241869851) (lf 6241869851)) (node (lf 115457138711704186634747966) (lf 1062946276331012144) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 33537319477275) (lf 8855247897879028072492) (lf 33537319477275) (lf 33537319477275)) (node (lf 2023615) (lf 135805256188008) (lf 2023615) (lf 2023615)) (node (lf 15906709733) (lf 84667764391962) (lf 15906709733) (lf 15906709733)) (node (lf 3490065) (lf 17180917840) (lf 3490065) (lf 3490065))) (node (node (lf 106113677910169) (lf 9371954901322555981888) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557187757) (lf 74773099266056) (lf 106115557187757) (lf 106115557187757)) (node (lf 131957302001836) (lf 8117360113933724549152) (lf 131957302001836) (lf 131957302001836)) (lf 3293515))) (node (node (node (lf 79791760605869319544422404) (lf 8486258962213521129496) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8560118005452542083208) (lf 98415686582284) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 745549) (lf 738667310071709708) (lf 745549) (lf 745549)) (node (lf 2023655) (lf 1044925280886259748) (lf 2023655) (lf 2023655))) (node (node (lf 7822230220957683957892) (lf 8855446048566051340318) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030849709) (lf 120958292295722) (lf 132503030849709) (lf 132503030849709)) (node (lf 139103322218653) (lf 90169885884436) (lf 139103322218653) (lf 139103322218653)) (node (lf 70927023743041) (lf 990888682427482160) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 51131384569877) (lf 8855446056262632734764) (lf 51131384569877) (lf 51131384569877)) (node (lf 12416622745) (lf 5682263782215928414216) (lf 12416622745) (lf 12416622745)) (node (lf 66527500755045) (lf 10335338522) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359007) (lf 140752253354076) (lf 3359007) (lf 3359007))) (node (node (lf 11208532131) (lf 9150620998433449492552) (lf 11208532131) (lf 11208532131)) (node (lf 4362592303) (lf 8560136001704948105224) (lf 4362592303) (lf 4362592303)) (node (lf 62129856946225) (lf 1044923081460072480) (lf 62129856946225) (lf 62129856946225)) (lf 3293533))) (node (node (node (lf 81000834017453136196747268) (lf 6346436651858344083484) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 33538124898317) (lf 98416223453204) (lf 33538124898317) (lf 33538124898317)) (node (lf 7583965257) (lf 792710505600253964) (lf 7583965257) (lf 7583965257)) (node (lf 8523833403) (lf 573482) (lf 8523833403) (lf 8523833403))) (node (node (lf 10330428900450345598996) (lf 8264952085320225423400) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 417827) (lf 12617932860) (lf 417827) (lf 417827)) (node (lf 1843297) (lf 990873288056553492) (lf 1843297) (lf 1843297)) (node (lf 141304224751857) (lf 129754989428796) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 103914654638221) (lf 8264979113515059462196) (lf 103914654638221) (lf 103914654638221)) (node (lf 94905178115550791936065562) (lf 6493947543058389352456) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 62129453998121) (lf 10335666202) (lf 62129453998121) (lf 62129453998121)) (lf 3359023)) (node (node (lf 125905692598437) (lf 9150666047623862812768) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 120955406614536) (lf 17114325167) (lf 17114325167)) (node (lf 132507057856689) (lf 8560280130087163756576) (lf 132507057856689) (lf 132507057856689)) (lf 3309933))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 6641602578041397330052) (lf 9372081019704308629600) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 70922862567457) (lf 140746616209416) (lf 70922862567457) (lf 70922862567457)) (node (lf 140753663525040) (lf 87968312967200) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 94568470126724) (lf 8486258964412544385052) (lf 94568470126724) (lf 94568470126724)) (node (lf 59926672416805) (lf 806232304564568090) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430150867) (lf 8707655913298387664908) (lf 14430150867) (lf 14430150867)) (node (lf 139654890217658) (lf 7382548522) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 88520954929289) (lf 8264979106917989695528) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466515) (lf 103366106398780) (lf 1466515) (lf 1466515)) (node (lf 53332689952801) (lf 81370169344020) (lf 53332689952801) (lf 53332689952801)) (node (lf 141303956250849) (lf 990895279497248828) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 121508719730837) (lf 9298023803242437673012) (lf 121508719730837) (lf 121508719730837)) (node (lf 9224227824150620029082) (lf 8117261021547782684680) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 128108608659657) (lf 1044919782925385754) (lf 128108608659657) (lf 128108608659657)) (lf 3424565))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 806232303356608520) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197695649) (lf 81373255860236) (lf 141300197695649) (lf 141300197695649)) (node (lf 2056371) (lf 792723700679311396) (lf 2056371) (lf 2056371))) (node (node (lf 1543675923) (lf 8412553052910864777244) (lf 1543675923) (lf 1543675923)) (node (lf 130303739076749) (lf 846775146974248992) (lf 130303739076749) (lf 130303739076749)) (node (lf 134705007206549) (lf 9396011020) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664395965) (lf 129749620604970) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85232590957989897477251082) (lf 8855464068462118993960) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 93696104730989123072213014) (lf 140754065293392) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 59930162520101) (lf 720660607472500762) (lf 59930162520101) (lf 59930162520101)) (node (lf 3514795) (lf 1044956066809086022) (lf 3514795) (lf 3514795))) (node (node (lf 10671579287) (lf 9371954898024021098554) (lf 10671579287) (lf 10671579287)) (node (lf 68723839311925) (lf 8117306057544056471560) (lf 68723839311925) (lf 68723839311925)) (node (lf 110016824881924623630630988) (lf 87965628186656) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3440961))) (node (node (node (lf 4764917767) (lf 1144013269854871604) (lf 4764917767) (lf 4764917767)) (node (lf 97318121808009) (lf 1153019920025387016) (lf 97318121808009) (lf 97318121808009)) (node (lf 56630687883271) (lf 720652910891106316) (lf 56630687883271) (lf 56630687883271)) (node (lf 16980549845) (lf 1044925280483409956) (lf 16980549845) (lf 16980549845))) (node (node (lf 83418980732527781374738436) (lf 9298239962830412316700) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 104465417232550) (lf 90167940087844) (lf 104465417232550) (lf 104465417232550)) (node (lf 1810525) (lf 693635711844433940) (lf 1810525) (lf 1810525)) (node (lf 140754603131070) (lf 1044931877553176624) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 33537051025421) (lf 9297996777246626889772) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543157) (lf 6051162634893771505672) (lf 4362543157) (lf 4362543157)) (node (lf 134706081079461) (lf 792718202181648410) (lf 134706081079461) (lf 134706081079461)) (node (lf 3293461) (lf 127550328914000) (lf 3293461) (lf 3293461))) (node (node (lf 123708011454621) (lf 9298276011418640646208) (lf 123708011454621) (lf 123708011454621)) (node (lf 139101174472877) (lf 792708305905909768) (lf 139101174472877) (lf 139101174472877)) (node (lf 69826572574767) (lf 846764695573987360) (lf 69826572574767) (lf 69826572574767)) (lf 3260753))) (node (node (node (lf 756688309476966532) (lf 8264952076524132401176) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 90068884532267570048622602) (lf 1044933529236733964) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 876635) (lf 9445471633052583362572) (lf 876635) (lf 876635)) (node (lf 13872496543863466164280) (lf 11811553322) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10268893331) (lf 6641602578033813061672) (lf 10268893331) (lf 10268893331)) (node (lf 132503030833321) (lf 846775148047990832) (lf 132503030833321) (lf 132503030833321)) (node (lf 138553499295900) (lf 990873288056324116) (lf 138553499295900) (lf 138553499295900)) (node (lf 70926889525345) (lf 1044931877956026416) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 103914654638235) (lf 9298239971626505338924) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416524441) (lf 666607516339306504) (lf 12416524441) (lf 12416524441)) (node (lf 62129454243881) (lf 84669777887258) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260709) (lf 129757942218856) (lf 3260709) (lf 3260709))) (node (node (lf 55528894308389) (lf 8855401042256591503444) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341883) (lf 990866690986786824) (lf 8523341883) (lf 8523341883)) (node (lf 70926084202545) (lf 87967239110688) (lf 70926084202545) (lf 70926084202545)) (lf 3514795)))) (node (node (node (node (lf 548883) (lf 3391859) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 9372026978707803340900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96718788228421268288176160) (lf 1044909887320735752) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 111830139851395718072385586) (lf 792723697592254500) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288440841) (lf 6862963500321660567580) (lf 3288440841) (lf 3288440841)) (node (lf 33538124849165) (lf 846775146571595802) (lf 33538124849165) (lf 33538124849165)) (node (lf 1744981) (lf 76971183226892) (lf 1744981) (lf 1744981)) (node (lf 70926889361469) (lf 127550328799274) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 101715631349897) (lf 8855301938875533361192) (lf 101715631349897) (lf 101715631349897)) (node (lf 64324987297813) (lf 129754385449030) (lf 64324987297813) (lf 64324987297813)) (node (lf 70925010214945) (lf 120956211920916) (lf 70925010214945) (lf 70925010214945)) (node (lf 9482770506747171700928) (lf 120952453726278) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 1302559) (lf 8855446060660679245876) (lf 1302559) (lf 1302559)) (node (lf 35738222026805) (lf 693629116787933192) (lf 35738222026805) (lf 35738222026805)) (node (lf 132506789388457) (lf 738678302637850656) (lf 132506789388457) (lf 132506789388457)) (lf 3522871))) (node (node (node (lf 9463472261) (lf 3277185) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128485) (lf 846775145363636232) (lf 57727649128485) (lf 57727649128485)) (node (lf 9445602264933595480224) (lf 9445399575458545303564) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9224480056518695862450) (lf 8117414159328276348964) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403094675) (lf 9371810766343270563868) (lf 10403094675) (lf 10403094675)) (node (lf 1062946280693858444) (lf 87968916832288) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232641372183) (lf 140746884644876) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445872513900345000124) (lf 103365904662576) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86871888846994) (lf 9150666016837537234984) (lf 86871888846994) (lf 86871888846994)) (node (lf 1515671) (lf 2023534) (lf 1515671) (lf 1515671)) (node (lf 64328745918501) (lf 6493992588950267789338) (lf 64328745918501) (lf 64328745918501)) (node (lf 3195149) (lf 1062977062656868422) (lf 3195149) (lf 3195149))) (node (node (lf 35736342749209) (lf 8486403099391829803072) (lf 35736342749209) (lf 35736342749209)) (node (lf 33538661785629) (lf 9445471630853560107016) (lf 33538661785629) (lf 33538661785629)) (node (lf 110016824868412175078228012) (lf 87967238799392) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3211591))) (node (node (node (lf 11208302727) (lf 1144037459110920259) (lf 11208302727) (lf 11208302727)) (node (lf 101716705222793) (lf 806232303625043980) (lf 101716705222793) (lf 101716705222793)) (node (lf 1646665) (lf 720652912501719052) (lf 1646665) (lf 1646665)) (node (lf 16443416757) (lf 127554355527716) (lf 16443416757) (lf 16443416757))) (node (node (lf 99516339658901) (lf 9372080982320913285148) (lf 99516339658901) (lf 99516339658901)) (node (lf 62125695688745) (lf 98417297440804) (lf 62125695688745) (lf 62125695688745)) (node (lf 105181121531399715726983244) (lf 720657308937617428) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 70927023841393) (lf 127555160834096) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 33537319477269) (lf 9298023798844391161900) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362543145) (lf 630578719991365640) (lf 4362543145) (lf 4362543145)) (node (lf 61029942616135) (lf 8560081968405024210970) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162395) (lf 127550731649104) (lf 3162395) (lf 3162395))) (node (node (lf 1008911880453079196) (lf 8855401035659521736776) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7084401006900703232156) (lf 792708307516522504) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13503584177088541573166) (lf 8560136014899087638560) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3424597))) (node (node (node (lf 900812294652502150) (lf 8855337958876459368472) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 26941055131685) (lf 1153019920293822476) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448781) (lf 9395585036) (lf 5436448781) (lf 5436448781)) (node (lf 1153058410315284664) (lf 1062946276330831914) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429642899) (lf 9371720700947792756776) (lf 14429642899) (lf 14429642899)) (node (lf 8855301943827497320616) (lf 12013928496) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 69825498701911) (lf 8117360107336654782484) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926621089857) (lf 103360401817660) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 121506572230805) (lf 9372080991117006307372) (lf 121506572230805) (lf 121506572230805)) (node (lf 33539064422427) (lf 666607517949919240) (lf 33539064422427) (lf 33539064422427)) (node (lf 66528037642341) (lf 1044919782925271066) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408169) (lf 1062970465587019868) (lf 3408169) (lf 3408169))) (node (node (lf 88255274414894044227608580) (lf 8855473100950141190230) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575599) (lf 1152996279988043784) (lf 12953575599) (lf 12953575599)) (node (lf 70926084186193) (lf 1153009474127659040) (lf 70926084186193) (lf 70926084186193)) (lf 3211625)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 11342766243) (lf 9298276037806919712880) (lf 11342766243) (lf 11342766243)) (node (lf 106115691323553) (lf 8707908112678497615880) (lf 106115691323553) (lf 106115691323553)) (node (lf 2007251) (lf 90166262054948) (lf 2007251) (lf 2007251))) (node (node (lf 5436219405) (lf 6862999529118679597084) (lf 5436219405) (lf 5436219405)) (node (lf 103915728511141) (lf 990890334647713818) (lf 103915728511141) (lf 103915728511141)) (node (lf 1531274456545771540) (lf 1044912086343794700) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 139105067180253) (lf 770090) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 828746454143238280) (lf 8486403086197690269736) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103916265447589) (lf 2023504) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101296800) (lf 9933013012) (lf 15101296800) (lf 15101296800)) (node (lf 9482761497348356702400) (lf 7382630470) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 52231030431771) (lf 9298239976024551850036) (lf 52231030431771) (lf 52231030431771)) (node (lf 33539064504365) (lf 87970057289736) (lf 33539064504365) (lf 33539064504365)) (node (lf 9150666052579048063144) (lf 738678305187987488) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3522875))) (node (node (node (lf 10000375941) (lf 1116985074618228776) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128457) (lf 990890333439754248) (lf 57727649128457) (lf 57727649128457)) (node (lf 811075) (lf 84671790792716) (lf 811075) (lf 811075)) (node (lf 8121131061) (lf 11006427172) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161240211) (lf 9298167905236374257692) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 98417028874272) (lf 1433647) (lf 1433647)) (node (lf 135254360342678) (lf 1062926485121908748) (lf 135254360342678) (lf 135254360342678)) (node (lf 2089087) (lf 990888681219342384) (lf 2089087) (lf 2089087))) (node (node (lf 1286173) (lf 9372080988917983051816) (lf 1286173) (lf 1286173)) (node (lf 1466519) (lf 127551335628894) (lf 1466519) (lf 1466519)) (node (lf 15906676963) (lf 738675007592628250) (lf 15906676963) (lf 15906676963)) (node (lf 3326221) (lf 15570108496) (lf 3326221) (lf 3326221))) (node (node (lf 6509830169) (lf 8855446067257749012544) (lf 6509830169) (lf 6509830169)) (node (lf 95507501207548606221221916) (lf 74772159741960) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 139104127590573) (lf 792721500045443104) (lf 139104127590573) (lf 139104127590573)) (lf 3195211))) (node (node (node (lf 22541666164743) (lf 8855139800492854706200) (lf 22541666164743) (lf 22541666164743)) (node (lf 6789194545579406164104) (lf 806241099718197260) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729796874249) (lf 738667307521572876) (lf 57729796874249) (lf 57729796874249)) (node (lf 974935) (lf 8707854084876131860516) (lf 974935) (lf 974935))) (node (node (lf 7822122132367603810436) (lf 8855211861385427648542) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 91882494649641645491191848) (lf 12013060138) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 105181121531399715324264476) (lf 8707583860102396117012) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 70927023808609) (lf 990888681353740336) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 51131384602653) (lf 8855337969871575646252) (lf 51131384602653) (lf 51131384602653)) (node (lf 8120639513) (lf 8559919828922833928200) (lf 8120639513) (lf 8120639513)) (node (lf 135255434215590) (lf 8560136011600552755226) (lf 135255434215590) (lf 135255434215590)) (node (lf 3293467) (lf 127558113624156) (lf 3293467) (lf 3293467))) (node (node (lf 2885984291) (lf 8855464086054305038408) (lf 2885984291) (lf 2885984291)) (node (lf 9298010295745849426076) (lf 103363220307976) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 62129856946281) (lf 10737991712) (lf 62129856946281) (lf 62129856946281)) (lf 3195229))) (node (node (node (lf 352267) (lf 9298239960631389061144) (lf 352267) (lf 352267)) (node (lf 33538124898341) (lf 806241100255068180) (lf 33538124898341) (lf 33538124898341)) (node (lf 6510223437) (lf 76973196263436) (lf 6510223437) (lf 6510223437)) (node (lf 8389615707) (lf 1044938474622779434) (lf 8389615707) (lf 8389615707))) (node (node (lf 1253401) (lf 9371729708147047514152) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 1062947930162167856) (lf 1466419) (lf 1466419)) (node (lf 69825364418591) (lf 846758101188575252) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304359002353) (lf 120958896275516) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 88521223348365) (lf 9371954891426951331886) (lf 88521223348365) (lf 88521223348365)) (node (lf 67623924883483) (lf 9445399573259522048008) (lf 67623924883483) (lf 67623924883483)) (node (lf 66527500738601) (lf 10335535130) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260715) (lf 1062977062656868446) (lf 3260715) (lf 3260715))) (node (node (lf 125906229436579) (lf 9371972933313251541088) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325087) (lf 1044909887320621064) (lf 12819325087) (lf 12819325087)) (node (lf 70926084153393) (lf 129753110380576) (lf 70926084153393) (lf 70926084153393)) (lf 3195245)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 98418102820912) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728433) (lf 666609713483513868) (lf 141300197728433) (lf 141300197728433)) (node (lf 2023635) (lf 792723699068698660) (lf 2023635) (lf 2023635))) (node (node (lf 5436219425) (lf 8855247889082935050268) (lf 5436219425) (lf 5436219425)) (node (lf 130304812916909) (lf 1153019921233346586) (lf 130304812916909) (lf 130304812916909)) (node (lf 121510330785941) (lf 990868890010124300) (lf 121510330785941) (lf 121510330785941)) (node (lf 141304224653501) (lf 1044956066809085994) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 32437539397651) (lf 9150593959243499175976) (lf 32437539397651) (lf 32437539397651)) (node (lf 9002857885867424759956) (lf 135805256138832) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15369789603) (lf 990873289264693268) (lf 15369789603) (lf 15369789603)) (node (lf 3260675) (lf 15570108486) (lf 3260675) (lf 3260675))) (node (node (lf 10805829787) (lf 9298023806540972556346) (lf 10805829787) (lf 10805829787)) (node (lf 68723570860077) (lf 6936714436824497684488) (lf 68723570860077) (lf 68723570860077)) (node (lf 7449960547) (lf 8707601881097975398432) (lf 7449960547) (lf 7449960547)) (lf 3277117))) (node (node (node (lf 1220741) (lf 837768491234181172) (lf 1220741) (lf 1220741)) (node (lf 97318121824393) (lf 1112516660436992008) (lf 97318121824393) (lf 97318121824393)) (node (lf 15302459524) (lf 9445426597056309575692) (lf 15302459524) (lf 15302459524)) (node (lf 16980582645) (lf 1062939679261245476) (lf 16980582645) (lf 16980582645))) (node (node (lf 46731190542357) (lf 9298185919634883772444) (lf 46731190542357) (lf 46731190542357)) (node (lf 11142112670088899674150) (lf 846775147242684452) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 6376087579) (lf 9445777877827245113356) (lf 6376087579) (lf 6376087579)) (node (lf 115457138711704186634616894) (lf 96764405792816) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 51129505521691) (lf 9297969755648862617644) (lf 51129505521691) (lf 51129505521691)) (node (lf 1368215) (lf 140749501890670) (lf 1368215) (lf 1368215)) (node (lf 130307766132901) (lf 10335109146) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178773) (lf 120952588042320) (lf 3178773) (lf 3178773))) (node (node (lf 123705863954585) (lf 8855473088855513284672) (lf 123705863954585) (lf 123705863954585)) (node (lf 139101174472891) (lf 1044909887320309768) (lf 139101174472891) (lf 139101174472891)) (node (lf 138554573168812) (lf 792721501656055840) (lf 138554573168812) (lf 138554573168812)) (lf 3342667))) (node (node (node (lf 92919001325703) (lf 9150341748868272947224) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118009301034123400) (lf 12013633548) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 876621) (lf 90169349013516) (lf 876621) (lf 876621)) (node (lf 2023639) (lf 1062939679395774500) (lf 2023639) (lf 2023639))) (node (node (lf 7822230220957885309060) (lf 8855473070163815612446) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751783081) (lf 127555362160682) (lf 106114751783081) (lf 106114751783081)) (node (lf 139103053717661) (lf 8117306064141126238228) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023611969) (lf 1044931877553291312) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 51131384569869) (lf 9150593961442522431532) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711622837) (lf 6051198663690790535176) (lf 16711622837) (lf 16711622837)) (node (lf 57731273498697) (lf 990876586591436826) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490079) (lf 15570108510) (lf 3490079) (lf 3490079))) (node (node (lf 15235063971) (lf 9371981927318366765128) (lf 15235063971) (lf 15235063971)) (node (lf 4362592287) (lf 8707709954294892953608) (lf 4362592287) (lf 4362592287)) (node (lf 70926084202601) (lf 1062937480237989920) (lf 70926084202601) (lf 70926084202601)) (lf 3162463))) (node (node (node (lf 94568470126724) (lf 6641584557038233780252) (lf 94568470126724) (lf 94568470126724)) (node (lf 59927477723179) (lf 990890334245060628) (lf 59927477723179) (lf 59927477723179)) (node (lf 7584096337) (lf 96766418878476) (lf 7584096337) (lf 7584096337)) (node (lf 8255135803) (lf 120952453644330) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330428896601853558792) (lf 9150395800859894513704) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 417811) (lf 16577429564) (lf 417811) (lf 417811)) (node (lf 53332690051153) (lf 81370169262100) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224751841) (lf 12617367612) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 121506840682637) (lf 8855274923874838855732) (lf 121506840682637) (lf 121506840682637)) (node (lf 105016045559963) (lf 6936669400828223897608) (lf 105016045559963) (lf 105016045559963)) (node (lf 66527500509225) (lf 140747824168986) (lf 66527500509225) (lf 66527500509225)) (lf 3408175)) (node (node (lf 125906229469349) (lf 9298240000213807661152) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325151) (lf 9127575560) (lf 17114325151) (lf 17114325151)) (node (lf 141303419347121) (lf 8707854082677108604960) (lf 141303419347121) (lf 141303419347121)) (lf 3342701))))) (node (node (node (node (node (lf 286727) (lf 3309935) (lf 286727) (lf 286727)) (node (lf 8412526040113757855906) (lf 8855473108646722584676) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862469153) (lf 990866691121184776) (lf 70922862469153) (lf 70922862469153)) (node (lf 140753663492272) (lf 8707908125872637149216) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 1433759) (lf 9150341751067296202780) (lf 1433759) (lf 1433759)) (node (lf 33538393350157) (lf 806234503587856410) (lf 33538393350157) (lf 33538393350157)) (node (lf 14295916691) (lf 792710507613519884) (lf 14295916691) (lf 14295916691)) (node (lf 2072701) (lf 655402) (lf 2072701) (lf 2072701))) (node (node (lf 88520954912905) (lf 9150422822457658785832) (lf 88520954912905) (lf 88520954912905)) (node (lf 33538930286613) (lf 12013142086) (lf 33538930286613) (lf 33538930286613)) (node (lf 70925010329633) (lf 1044916484390387732) (lf 70925010329633) (lf 70925010329633)) (node (lf 141303956250817) (lf 1062952873400975420) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 121508719730829) (lf 8486403092794760036404) (lf 121508719730829) (lf 121508719730829)) (node (lf 1126003273486450842) (lf 693629115714191368) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 128108608659625) (lf 1062934181703303194) (lf 128108608659625) (lf 128108608659625)) (lf 3359031))) (node (node (node (lf 1409392645) (lf 3539325) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241189) (lf 806234502379896840) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197630113) (lf 666609716973174796) (lf 141300197630113) (lf 141300197630113)) (node (lf 1859795) (lf 8707655926492527198244) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 8855274910680699322396) (lf 1812111379) (lf 1812111379)) (node (lf 130304812884109) (lf 98417028677664) (lf 130304812884109) (lf 130304812884109)) (node (lf 16443416725) (lf 127552744914956) (lf 16443416725) (lf 16443416725)) (node (lf 139104127525053) (lf 7382745130) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85232590957988797898440714) (lf 9150611973642008690728) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1515699) (lf 2023518) (lf 1515699) (lf 1515699)) (node (lf 64328745951333) (lf 720660608143589402) (lf 64328745951333) (lf 64328745951333)) (node (lf 3383707) (lf 1062970465587003462) (lf 3383707) (lf 3383707))) (node (node (lf 12819095707) (lf 9298239979323086733370) (lf 12819095707) (lf 12819095707)) (node (lf 35738221912093) (lf 738665111987978248) (lf 35738221912093) (lf 35738221912093)) (node (lf 110016824881924623630630956) (lf 87966299275296) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3506497))) (node (node (node (lf 4765048839) (lf 1080987063388209163) (lf 4765048839) (lf 4765048839)) (node (lf 128104984289445) (lf 806225706555179020) (lf 128104984289445) (lf 128104984289445)) (node (lf 12027736550504451858498) (lf 720652911562194956) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16980549813) (lf 1062939679261327396) (lf 16980549813) (lf 16980549813))) (node (node (lf 83418980840616371454885892) (lf 9372026939125384740892) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1450033) (lf 16577232932) (lf 1450033) (lf 1450033)) (node (lf 53332555817045) (lf 84672327663636) (lf 53332555817045) (lf 53332555817045)) (node (lf 140204511772862) (lf 96764405874736) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 51129237069837) (lf 8486367059599694495788) (lf 51129237069837) (lf 51129237069837)) (node (lf 3825639465) (lf 630578717441228808) (lf 3825639465) (lf 3825639465)) (node (lf 15906676901) (lf 96767358402586) (lf 15906676901) (lf 15906676901)) (node (lf 3408153) (lf 129749620605008) (lf 3408153) (lf 3408153))) (node (node (lf 123708011454617) (lf 9372062987713613070400) (lf 123708011454617) (lf 123708011454617)) (node (lf 139101174472861) (lf 792708306576998408) (lf 139101174472861) (lf 139101174472861)) (node (lf 69826438291503) (lf 103364830920736) (lf 69826438291503) (lf 69826438291503)) (lf 3293521))) (node (node (node (lf 900803497552822404) (lf 8486313005409049673752) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 90068884532266470469812234) (lf 1062947927746248716) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12175328519691929403402) (lf 792710503452721164) (lf 12175328519691929403402) (lf 12175328519691929403402)) (node (lf 13872528070710259417144) (lf 990888681219162154) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10671562903) (lf 6862963506918730334248) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607917) (lf 98418102419504) (lf 132504104607917) (lf 132504104607917)) (node (lf 138553297895580) (lf 1044916484390076436) (lf 138553297895580) (lf 138553297895580)) (node (lf 70926889525313) (lf 1062946276465541168) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 121506840682651) (lf 9372026947921477763116) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622825) (lf 666607517010395144) (lf 16711622825) (lf 16711622825)) (node (lf 66527500755017) (lf 10335420442) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309861) (lf 15570157672) (lf 3309861) (lf 3309861))) (node (node (lf 88253503491431971867082756) (lf 8855446078252865290324) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341871) (lf 1044909887320539144) (lf 8523341871) (lf 8523341871)) (node (lf 62129856716849) (lf 1044923081460154400) (lf 62129856716849) (lf 62129856716849)) (lf 3162467)))) (node (node (node (node (lf 548899) (lf 3539315) (lf 548899) (lf 548899)) (node (lf 8412526040113757855876) (lf 9150666050922397696102) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 96718788228421268019740704) (lf 1062924286098653192) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 2023669) (lf 90164651442212) (lf 2023669) (lf 2023669))) (node (node (lf 5435924489) (lf 7084324429206577840156) (lf 5435924489) (lf 5435924489)) (node (lf 59927477723173) (lf 98416626024474) (lf 59927477723173) (lf 59927477723173)) (node (lf 51132995624981) (lf 9395814412) (lf 51132995624981) (lf 51132995624981)) (node (lf 68726792364093) (lf 129749620490282) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6789122479188201341064) (lf 9150449844055423057960) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 93091568025198314593337380) (lf 655411) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12987084341976450695200) (lf 9932881940) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9482770506747171569856) (lf 6308888646) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 18144022454295) (lf 9298167918430513791028) (lf 18144022454295) (lf 18144022454295)) (node (lf 35738222026797) (lf 9445426594857286320136) (lf 35738222026797) (lf 35738222026797)) (node (lf 136904835899561) (lf 6493992592248802672672) (lf 136904835899561) (lf 136904835899561)) (lf 3359035))) (node (node (node (lf 10000343173) (lf 864783491727163403) (lf 10000343173) (lf 10000343173)) (node (lf 31338833158153) (lf 98415418064904) (lf 31338833158153) (lf 31338833158153)) (node (lf 9445602263833815416992) (lf 6493947545257412608012) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8389599349) (lf 8560136017098110894116) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161191059) (lf 8486403079600620503068) (lf 14161191059) (lf 14161191059)) (node (lf 1062952877965025420) (lf 135800424103968) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 12618104422856248672278) (lf 8560280119092047478796) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445872513899808129212) (lf 8117414165925346115632) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 102265185861787) (lf 9372026945722454507560) (lf 102265185861787) (lf 102265185861787)) (node (lf 2023609) (lf 1062970470351863900) (lf 2023609) (lf 2023609)) (node (lf 13134568226422340206628) (lf 738675005982015514) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3244301) (lf 129749754937414) (lf 3244301) (lf 3244301))) (node (node (lf 4362346527) (lf 8855337980866691924032) (lf 4362346527) (lf 4362346527)) (node (lf 68723570810925) (lf 792708304429465608) (lf 68723570810925) (lf 68723570810925)) (node (lf 110016824881924623227781164) (lf 1062937480237760544) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3227975))) (node (node (node (lf 1237127) (lf 1080990361923141643) (lf 1237127) (lf 1237127)) (node (lf 128105521225897) (lf 806234502648332300) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729796874311) (lf 8560009903114404757516) (lf 57729796874311) (lf 57729796874311)) (node (lf 991351) (lf 129753378816036) (lf 991351) (lf 991351))) (node (node (lf 117108525703317) (lf 6641584558137745408030) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362477615) (lf 1153019921904435236) (lf 4362477615) (lf 4362477615)) (node (lf 105180088500219139439820828) (lf 720657309608706068) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 70927023841377) (lf 129754184122416) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 51129505521685) (lf 9371810775139363586092) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362543129) (lf 76974940848136) (lf 4362543129) (lf 4362543129)) (node (lf 135255501365474) (lf 8707655920994969059354) (lf 135255501365474) (lf 135255501365474)) (node (lf 3195163) (lf 1153049056546455632) (lf 3195163) (lf 3195163))) (node (node (lf 1008911880453079192) (lf 8855446071655795523656) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9298023808194401697964) (lf 8560081958509419560968) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13503584177088541540398) (lf 8707709967489032486944) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3539287))) (node (node (node (lf 900812294652502148) (lf 8486511163792654336024) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 33538393350187) (lf 806229005626982420) (lf 33538393350187) (lf 33538393350187)) (node (lf 7315628109) (lf 76972122521612) (lf 7315628109) (lf 7315628109)) (node (lf 1121531563521933496) (lf 103358791122986) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14429708439) (lf 6641611585233067819048) (lf 14429708439) (lf 14429708439)) (node (lf 1080969475564880044) (lf 990890336124108848) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53332690001951) (lf 792714904586289172) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926620958785) (lf 1062952873400778812) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 103914386186381) (lf 8855301942174068244526) (lf 103914386186381) (lf 103914386186381)) (node (lf 67624059232299) (lf 8559955857719852957704) (lf 67624059232299) (lf 67624059232299)) (node (lf 62129454227529) (lf 1062934181703188506) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162411) (lf 120953661800540) (lf 3162411) (lf 3162411))) (node (node (lf 95119098552483) (lf 9298239994716249522262) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953575583) (lf 9127460872) (lf 12953575583) (lf 12953575583)) (node (lf 70926084186161) (lf 120957017227296) (lf 70926084186161) (lf 70926084186161)) (lf 3228009)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 11745435815) (lf 9372063014101892137072) (lf 11745435815) (lf 11745435815)) (node (lf 141300197744801) (lf 1044909887723470856) (lf 141300197744801) (lf 141300197744801)) (node (lf 2007219) (lf 1044925280483098660) (lf 2007219) (lf 2007219))) (node (node (lf 3288604681) (lf 7084360458003596869660) (lf 3288604681) (lf 3288604681)) (node (lf 97318390243469) (lf 135800021565466) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308438262509879316) (lf 1062926485121712140) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139105067180221) (lf 15570108458) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 828750302635262088) (lf 8855337967672552390696) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 103915996881045) (lf 120958292295760) (lf 103915996881045) (lf 103915996881045)) (node (lf 17181712544) (lf 140747421515796) (lf 17181712544) (lf 17181712544)) (node (lf 3162371) (lf 140746078945350) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614550798358) (lf 9372026952319524274228) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 33539064504349) (lf 8707583853505326350344) (lf 33539064504349) (lf 33539064504349)) (node (lf 9150666052578913616040) (lf 90170691190816) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178813))) (node (node (node (lf 11074117765) (lf 1134999473395925003) (lf 11074117765) (lf 11074117765)) (node (lf 89464347826477860678582308) (lf 98415418261512) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 15369674953) (lf 693631314737446924) (lf 15369674953) (lf 15369674953)) (node (lf 8389566565) (lf 990882084149575716) (lf 8389566565) (lf 8389566565))) (node (node (lf 7748434236364146507923) (lf 9371954881531346681884) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 61026184060971) (lf 1062947929088426016) (lf 61026184060971) (lf 61026184060971)) (node (lf 16510541974) (lf 76973196689420) (lf 16510541974) (lf 16510541974)) (node (lf 70927023726687) (lf 96763332050992) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 18143888236565) (lf 6862999537914772619308) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564839) (lf 1062977067421630568) (lf 1564839) (lf 1564839)) (node (lf 130307497681061) (lf 738675008666370074) (lf 130307497681061) (lf 130307497681061)) (node (lf 3375377) (lf 15838576720) (lf 3375377) (lf 3375377))) (node (node (lf 88521357631641) (lf 9150593972437638709312) (lf 88521357631641) (lf 88521357631641)) (node (lf 95509714830349899516968988) (lf 9127149576) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 138554573168868) (lf 792721500716531744) (lf 138554573168868) (lf 138554573168868)) (lf 3244363))) (node (node (node (lf 2751668233) (lf 6420223625954293252120) (lf 2751668233) (lf 2751668233)) (node (lf 8560118009301034123428) (lf 846775145632071692) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638012041) (lf 6493992581253686394892) (lf 15638012041) (lf 15638012041)) (node (lf 2040055) (lf 990882085357715492) (lf 2040055) (lf 2040055))) (node (node (lf 7822230220957885309074) (lf 8855247890182446678046) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 97318524526761) (lf 12013142058) (lf 97318524526761) (lf 97318524526761)) (node (lf 139103322218709) (lf 720657311621971988) (lf 139103322218709) (lf 139103322218709)) (node (lf 70927023808577) (lf 8560280138883256778800) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 33537050976269) (lf 8855392013067104190508) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953526453) (lf 8707493781512778776584) (lf 12953526453) (lf 12953526453)) (node (lf 1908841) (lf 846761399723458586) (lf 1908841) (lf 1908841)) (node (lf 3326235) (lf 129757136912476) (lf 3326235) (lf 3326235))) (node (node (lf 2886000675) (lf 9150611991234194735176) (lf 2886000675) (lf 2886000675)) (node (lf 9298023808193998979228) (lf 8117414143935113560072) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 70926084202605) (lf 990879885126320160) (lf 70926084202605) (lf 70926084202605)) (lf 3244381))) (node (node (node (lf 1155085) (lf 9372026936926361485336) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 846775146168942612) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965261) (lf 1152998479011069964) (lf 7583965261) (lf 7583965261)) (node (lf 8389615675) (lf 103361475477546) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143619751945) (lf 6862999535715749363752) (lf 18143619751945) (lf 18143619751945)) (node (lf 434227) (lf 98418102747184) (lf 434227) (lf 434227)) (node (lf 12913288357932669026390) (lf 81369229738004) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 141304358904033) (lf 12617236540) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 103914654638229) (lf 9372026949020989390894) (lf 103914654638229) (lf 103914654638229)) (node (lf 94905178124558541550665770) (lf 6051225685288554807304) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66528037642313) (lf 127553684439066) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309867) (lf 129749754937438) (lf 3309867) (lf 3309867))) (node (node (lf 99517413531813) (lf 8855473106447699329120) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325179) (lf 1062924286098538504) (lf 17114325179) (lf 17114325179)) (node (lf 62129454063665) (lf 10738319392) (lf 62129454063665) (lf 62129454063665)) (lf 3244397)))) (node (node (node (node (lf 89070240841860) (lf 3219847) (lf 89070240841860) (lf 89070240841860)) (node (lf 15503581351) (lf 806221308240166920) (lf 15503581351) (lf 15503581351)) (node (lf 141300197728417) (lf 6493920523659648335884) (lf 141300197728417) (lf 141300197728417)) (node (lf 2023603) (lf 792723699739787300) (lf 2023603) (lf 2023603))) (node (node (lf 1225005489071423496) (lf 9150395794262824747036) (lf 1225005489071423496) (lf 1225005489071423496)) (node (lf 130304007577741) (lf 806234503990509600) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916693) (lf 1044912086343876620) (lf 14295916693) (lf 14295916693)) (node (lf 141304224522429) (lf 1062970465587003434) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 50031738724379) (lf 9298167911833444024360) (lf 50031738724379) (lf 50031738724379)) (node (lf 9002839869819446395028) (lf 129754385449040) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15504007331) (lf 1044916484390502420) (lf 15504007331) (lf 15504007331)) (node (lf 3293443) (lf 15838576710) (lf 3293443) (lf 3293443))) (node (node (lf 105014166282395) (lf 8486403096093294919738) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570860061) (lf 738665110377365512) (lf 68723570860061) (lf 68723570860061)) (node (lf 8255299691) (lf 738678307201253408) (lf 8255299691) (lf 8255299691)) (lf 3350935))) (node (node (node (lf 1351813) (lf 1008905279020490804) (lf 1351813) (lf 1351813)) (node (lf 128104984289447) (lf 1062947927477813256) (lf 128104984289447) (lf 128104984289447)) (node (lf 125358554284164) (lf 6051252709085342334988) (lf 125358554284164) (lf 125358554284164)) (node (lf 16712114405) (lf 11006509092) (lf 16712114405) (lf 16712114405))) (node (node (lf 46732801155093) (lf 8855473069064303984668) (lf 46732801155093) (lf 46732801155093)) (node (lf 11142328850567662002214) (lf 98417297113124) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6107586587) (lf 1062926485256241164) (lf 6107586587) (lf 6107586587)) (node (lf 141304358985919) (lf 11811815472) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 15944730714125) (lf 9371756731943835041836) (lf 15944730714125) (lf 15944730714125)) (node (lf 2023591) (lf 5460866824533992112136) (lf 2023591) (lf 2023591)) (node (lf 16443580645) (lf 1044919782924959770) (lf 16443580645) (lf 16443580645)) (node (lf 3195157) (lf 1044956066809086032) (lf 3195157) (lf 3195157))) (node (node (lf 123708011454623) (lf 9150666030031676768320) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100906021037) (lf 1062924286098227208) (lf 139100906021037) (lf 139100906021037)) (node (lf 138554371768492) (lf 8560081971703559094304) (lf 138554371768492) (lf 138554371768492)) (lf 3178833))) (node (node (node (lf 92919001325701) (lf 9371702677753190219800) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560118009301034107016) (lf 16577036300) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 630795) (lf 738667311011233804) (lf 630795) (lf 630795)) (node (lf 2039929) (lf 846773490995822634) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 9298239963929923944478) (lf 1237015) (lf 1237015)) (node (lf 132503030849705) (lf 129754385449002) (lf 132503030849705) (lf 132503030849705)) (node (lf 138553499295956) (lf 81368558419988) (lf 138553499295956) (lf 138553499295956)) (node (lf 70926889590897) (lf 1062946276331208752) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 85837127663781805736280076) (lf 9371954890327439704108) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953526441) (lf 666607514460258312) (lf 12953526441) (lf 12953526441)) (node (lf 57731273498665) (lf 84668704145434) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178789) (lf 15838576734) (lf 3178789) (lf 3178789))) (node (node (lf 1017911383462019235) (lf 9150666034429723279432) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8523358271) (lf 846751504118808584) (lf 8523358271) (lf 8523358271)) (node (lf 62129856913489) (lf 87968312770592) (lf 62129856913489) (lf 62129856913489)) (lf 3211615))) (node (node (node (lf 10470137988) (lf 6862945485923151052828) (lf 10470137988) (lf 10470137988)) (node (lf 59926403964941) (lf 135799618912276) (lf 59926403964941) (lf 59926403964941)) (node (lf 12396716473473078755400) (lf 8117360102938608271372) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 17114833147) (lf 6308806698) (lf 17114833147) (lf 17114833147))) (node (node (lf 10330428900450345598984) (lf 9297969753449839362088) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1482931) (lf 990895284127760444) (lf 1482931) (lf 1482931)) (node (lf 70925010329693) (lf 1044916484390305812) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224751809) (lf 140750105870396) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 121508719763613) (lf 9297996781644673400884) (lf 121508719763613) (lf 121508719763613)) (node (lf 138001394393243) (lf 693629114103578632) (lf 138001394393243) (lf 138001394393243)) (node (lf 108807751488355205487820872) (lf 8560280126788628873242) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3178801)) (node (node (lf 125905424130181) (lf 9372026976508780085344) (lf 125905424130181) (lf 125905424130181)) (node (lf 1581121) (lf 127552476479496) (lf 1581121) (lf 1581121)) (node (lf 141303419314353) (lf 990879886334459936) (lf 141303419314353) (lf 141303419314353)) (lf 3162479))))))
set_option maxRecDepth 524288 in
private def p24361 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x207c3d94719903e1c623b0c81f0ec11d663f287588e771f9439d47e9904a20323f3c82510451f7641287e88ef720ac3bd475b90561d6a3e8c80510591c6e408871a8f7720443f747af90221eba28cc81d0a311c7640e871c8e2f207438b47b9903a1ffa3dbc81d0fb91836407860c8a331f9c28c44c38fa2130a233c7b908cd1ed63db84668f671ed4233478b8f76119a38ec7b308cd0c963c5832480231c7400847198e320042391c72300211c7e38f80108e371c6c00847178e2e0042259c6572001122624484b28cb70d9c7f9421f8cb6087a7d1c65b1f453e8632b8fa08ce3195c3384fa98cae3ea212fc65b04bd1b0632c86c087130c041c4438786020e1a363c6590d8d19be32b866e8cd7195c33546698cae19a2362c6590d8902de18280b6863b0bfc18e45558cb615522a7c65b0a9d154632d85508aa7196c2a941df8606077a258c65d096112de32e84b68c3f187c8104fc58b1e3f127fdc071027e029c7fd807aa0eb00fc25090738a921102832c1072096093411e900b20ca0722110c2c10441201e0ce812d039a006405884150842022416083428fc31f8440350718a6614fc316506f88b2403a836c459087941ae038859b04fe401a834c6b70b99419e0ce812ca0cb402c20a82dd0686013c0445063820e035400c80649f2305f43c4c02d00fd083e34784d0840f0c943068f910f11005e1078017040d41860d28342a0bf40542d6505d811a2e4a82dc2530685411e82d8151208d416e62381451a4d41663bb8754a0af0c2c063478d864a1ea43c6474f903e1d3a580c35f08511cb640f872c80db01240364aff95fe2c041a1505583f60962829c03f087941460ce8fbea09f1a3c2d5504d86520b12825c049005e01927d3c6571f4d0e16180838487070c041c144b58cba12d2406c80d0c19412600d82048ebb1f943ae5047827630ca822c457201d410e29185a8a083039c806503f899e40f63ea87c08feb1fd440f87c08e7f207c39f503b867210a281cc21705891d0640887409017012401680688f97202c3e55037814e030a037c031021a092403750358d020e0a819c74d0fe51e6640f8798a06324241c688fea05f0d84214502d89fe1342815cf9f0fe540a608380668f3b20143ce47358f3e1cd23b7c76f103a1dfa3eac81f0fa9409e0aa84d0a04b00e42a0843ca04705f403f5021866618a42a8501f82fe074280ec0a301a93c962948f248ea720143a9501b806601aa80cc29505d5405e2d590158ff61f6a20bc417084a0d0a809c3050606007a7becf7d0b5540467a9850b1be1403e01e84a308754036034806706ca044a805c1a103460d0a804c0330879401e239802700f63df42d447fb8fc21fea802c03f087d12ce07684b29fb319641fb8fd88d87196436140cd85fe03341ad831c87030c041c047bd8f7a119a3e4c7350f3e1f221c0c3f5070119b632b866c9f5b195c7d64fe586be0192414cfe51051400e40f87f49f2f195c7cb500186d23e5a1bcc2f902360de27ffc2f906f13ff641588289ff7048c7fcc74d0e553eb62c98fac9fef1f7440e87be8f0b20643c2478f90561e3a7facfe106213f5e32b83671fad3f767ee83109fe7195c2c7866a9fe3195c7eb46238c461ab27f7ca65011e28ea7f6c5b105610c4617b83109fd7196433f86c09fd320943e540fd8e4a03f27f3c2ff07820d5c323831c9fcb20ac409481b8f4a205e40c88168e4b1c9440d432185fe0c827f1c2ff06ae0c727f0c783102903fe3a480fe9fbf195c321835d0cd53f767ed80fa901720943a347278e4e202c3064fdb8e8e1e0e41287829fb31a0c361421f843e154a3a4c74910321e927ebc63d0cd53f5631283428e9719641fd86c48e4b1c943a5431b85fe0c6a18fc2ff063d3f4e7e88e6d0522319a7e8c27704f232127e7c2931cbd0dde17c83769f9b389c62b827f1c193f2e239827f0b3616aa3a1c0e5022908860ed82208d6720143a1431985fe0c62357c6b30c221aba440c88111f20e5c4814fc986021a041c34fc78cba03ac24284b29f8b195c31f8fa89f4b0c041c047878cae3f1228fc6450d610f6e1ed840f064a1e1c3d0442f8cae3e9210ec65b043a147c2a841178c22188c2544111822e0cb4088442d885e0ca42164f8588ce01ec7c287b29f8b0d9c320866e9f8726ec4ff86ed140528564df8a150da2285a7e0c179094613827dfc0ad02593ef60be8fbb807201fa7dcc36504b93ede0ba87f1806a01fa390c7210fe13ed6152803701013ece19b842a830700d40c1807e8ce30d8c3384fb1807210f27d7c03901013eb61b386709f570a5c040425f8436154a12cc2590656097a7d4c3670cdd3e9e1b486709f4b0da43374fa38a3615427d0c63f0cd1098e03a82629f3f20743b74f9d89a23e6e39887d9900a1f623bbc7210eed1d9e3f087668ee3207c3b84f998b420adc1314f978c7a19b2128c25100d13e5603480671f270d9412b4f91904a20323d5c81d0f553e3e00d801700d13e362ed85a89f17166c2d4478790561e1a7c4c24500d13e1e3b78f85903a1caa7c1c24b00d1254e2a689529f03151c2dd4f7f820a0d0a3a6c81d0e993df63fd87e10e653dee397876390221d8a257c5290b5107fe24084ae83e307c40ff801e8ae30d840e081128abb15745078571125515762ac855f125907e62ac855d13bd07be0f781f9003d) (q (ReplayFast.packedGroup 6 0x454600e820aa29f00cc220514d87fa1b128a5c187010945268038ff9807e11024a0c3a7075a0e6c4bc488d911a2464445838d111d24664468391072e24e22bdc57b1232158448a4937814e009c0938ff900f522364468937074625028a3cac30136289a8a1cad115ae026c51450fb86020bfc8a14951a1f6256c23d8950a1f711e423e89549f9f05fc1e949459f9e253449e838d12893f3e7e78941073224e27e7c393074a24da3f1c07521f516be13f8fce81d303443f140e581d2039400f45a78b4e11742d740db82f2128c01e80daa28b05fc34f84e2a28705fc20f869f07a122f6116892483db08b418581ec914b1ccc03d40ed81da007a18ec20b0c260c723f1c64d063d07fe27681fe87b73ff43f142c98592084c1ed489b917a226c1cc88a4a28308d41168ba88cc318d4330492b8f1e20822bdc5790aca276a069c5630aee15ec495403b8076034a89fc45117fd44f689e913f08a62fba89fcf0b227b113c22a8be2a277166438e50f5828e12ec091477b80ea43d23b5c77b0ed544e60338069042e3e4a89bc02d21d144d63e984d087eb04c41fa812ca267061c14d8082a2631cd4404512f86ca096a7bec4731efa01ea896c41b05dd44ae0b3812ca2530124033508b8976422a893c72b00f5449604482c11efd448e2cd82668893010c22446bb87ce1aea890c2b704c9447e25c84690f151e1e7e28787087d1c4638987110c7a3ea2332c6350cc9447633d8ffe87bf0f7c205511b87ba102a88cc0e11fef02fc07d44f788fe3fdc27b502d897240b2883c03f220d44262189108a22313f423f50c98b021c843d84fab8a12178c23f4f0384d601ea715c6870b79201e38e87f30b550fd61fa87a88fbb059c403476d8fba1db26d9cdb317a917062fd8039053e14ec2e04db39de602645ea911108b23bcc715846908d636ca757c17d219136ce75780391b6637246e7829f0a7617ec2e0c085088213742e04eaf9e063ef47574f039f7a3c0a715d1111c563edc6e34e2b9dd244447388dc700ea00e402184311d5a33cc81190a500463bd47dd8fab1df6058c715910d1aa1445e5eb84b917b144562fd85baa22714ec40c5111a2222f527f3c5fb0a76170412391131fce005a889c24705320bca888cef3011e3222862c69b2189443e38e87bea21b029c25d8722a21709e48854f03a14a3c0a885c46b0bd2166c29485a9220a1da63b487fca21320942cc87b4a20f151c83645598aca15640f4510583aa07a2881c7af0f85440625d87b2a1ef192c87b4ffb9ff61e2a87fc2b504c943f684e8126a1f7166c13985a90ff61e2a87cc59b0e391ed63d787b4a1ef080418d50f58b361eca863c457218d43ce0b48fbaa1e3166c13150ef805a43b60b8807e8cc30d2c33050eb814e43522c3c58704bd43a614f8080a1cf14d42a1862ca083410403350e58a82082a871c7530021438601c8faaa1bf1cd403d50dd8686042c82540ef81de12da7c6c5991f19416e120905aa1b702b400f81db0686069c1618088a1b30d6c18e50d7809220727c4c03100923e2284cc501213107d60fa801ea1ab064c869c4bd024543462d08262a0c3069c83050cf815a3efc2738131034e1ea200dc01b04151f3e3c687cea19b123406d44a58d421294273448b891618b2865c54710310dd63bb871e86e70dcc1ba8206a1930a7c04150b78c8642da863c53b2011431628884e4a18715344b044478a9a111a860c64b064142fe2fe90bd8d3616f285dc0330a8e0a641228441002e0824326801b00ca041c086831ca17316843d950b786ba19b2245c0af091542d600e8208a12f151c82940dd8532425a06bc0dd002a035a859c3f30f51422609f9088a1631ddc3a250af8b96200440187710f5e198c856c007089542ae02481b703460684854c81100c9429e34d85b6a14b0a7c7d750a3807e151c22050a18e2a1c4c33f86c687ef0fdc34186c6a13f00b4040509d8ea6119a84dc5230b75426625c84ce9eff04347bf50978bf614f42dd43858d021054213838502ce1ab284ac6450d59424e24680c48e531eac39450918bf6423e29d85baa11b1fec38f508b814e050c0915089814e048a843c03500f942160ea8262a10710ec840c6490a9541fe01581ed018e148c24684408e47166c0ea87230f7941f63de87790e46098c02082b5011141ee13190798ef21ef283bc26b1f5d41460b08fbe900b12e4402503589721ef2810c159004e01ea803c5390a9218b2800c10510213fee3f085ca9f331d3425d8f9902453fce25c87b29fa31d3425d81271f33003438e482d897620ae0538126904b153422548238896207e2e587e10f612076018824500c9206601e84a30881042625e87ee820304040848342902308f41268342901f091c179480d8b322016218871c8fff01c480347ef804e3fea3f2c26d1fa1098603a826084cf01d4133426980ea09a2132c07504c9198e03a8f9883ff19540ff464f8c9e198a333c64f0ccd198632786608ccb193c33246bd8ca21af235dc6510d750dee17c837a824301cc090412780e6049a092c0730249111e2188446889710c422541f98ab607e2091c07302450c3e17b830e86270bdc18944498862112203dc07100f51f360b090508f530c0481a47958f521e52192c81906491e7e40c87cc8e471e7c39147798f3e1de23b4c79f0ed11d5e3cf87568f67) (ReplayFast.packedGroup 6 0x4ec07b830b206d4a162469283829a0312940c0f71a0149fe2cc87b2a4fb0a24347880687e30fc4362527b8a163b2293cc36d23e147ee1b691faa4ef37bc3478dc68a430c2c0f341dd83ba148293ac59b04e616aa8ffc07523fd499e0399266a4e71ddc84252718b3216aa937c4fb08fd49b6358870ca4d712f48b4526984461602933c4bb22f148e691c847ea3230ce48c85265897a43f2826c32b2099498e0b782aaa4c30bfc181820aa4bf061c155525d8a9a48aa03ec18100f902ae017810301560352124c24904760d0a079c103015603ca92dc59b04f2421292cc4bb029245a292bc5e90bb23b9292ac4bb245d494e0d989b49ef3179c2fb8f78a4a31414808524f8a0a11fa926c3f3058948ae2d0922aa49712f48bc43fb87f60fb438752498512413a923c68b0b554916244801e9f1709cc7c548078b32176c403524380ea166c0ea871d0ebe07aa920c317079d48fe07380b1025948f61ab9060a46b39247218d311b2a48d466c523b900a1f4c8b35239a2f21efa91bc17109cd48d62cc909ca467027463c523184de04ec1b6912120b247ea84ec073097a42748755017a2ce1a3c80b522f827645a2916c073240548ae15b85caa4531ee43f94203809200c480941f5840607d285ac0152169489e17f83030419489613d828d1c213e6e7cd807aa44712ec0a384d0a44339047a190d11d11487e18b817708360f5a90ec19d025d486e0a2815716b5486674082771c7539de73b8e3104f6386a90bc2c30346022290ac4bb09722e1a73bc28d04ee39da909c421049e0bca908c1072095483e14e920d8d4e16e2905ccd102ae371a8cdc29d233543460ea90d0a413177c23f52079a7643ac74552059c7e09dc7435203897a1c72900cbb517e62fe48ffc4b90b421c728adc5fb22b50c561218314a3fb12ec25c8d6aa3f712f40c9812482630c1418081308333049c09084bd03311df63f3877ca3f309240325029809240a24eec6b713b90c5618a8016a3ef192c18d51f5827e04828f9c54d0bba1adc50948a58eee22928dbc4b9226b201489a51938206412a8b7c0e702253f6618b80169fa305247e8434d852645ba0f6c02b03d90b261a682c89f3301cc7cc41ad9fd63f6207fc1ad01fd250613791929233250448c4937827e24da8bcc46b227544661a49118a17301d485c438588360e127f0c34b1fc144fe25d9178801b003c00645af889e44fa2bdc28b0b5d034e069857a8a3310d428c5173805e45ca8dac34b236d468e1f291a2a28b14448a246658696199288ec3e5223940862389020905b050c41646fd878246d232ec6fd0965196e01c843a81d30d6c07444898cba122231fc63f0cb50bee17c82fb23e3168413351ef88360bca8f6c16709c947ae125806c8b8b171427c51e984ee41ea802c541200900463598010a3cf00e403e51e588a2112a8f1c16506fa067c0955001a3c6019c8008068a3c701340258f7f102201b28f0c2a70101477e0c08788a05300bc814481d820e20727c1c0311f0547761b4866ca3b70124128c03308ae0942831c02f20c547660b18fbaa3af12e426851d58e4e208434850eb826e43aa8e6c0252399474e3208668a3a3114c88451cf8a4636cc7d851cd8466442a8e5c03d20d9472629d843ca38f121425851c589721c728e1c44f104947062298824a37f17542d451bd80d216348b04fe1a36e3f8433050fd80e60db42d090fca2cb13f489d87d322c946ee056812aa37305640ab8bd69fb31b147ec83f107a5446e33b8690a1b3193406890d88c870f9432140ff81c20d3c07f911a862318e418851b78c6a0c3a8dac3572367191c18d51b18dfe0d8c7cb508d8b36075484685a8a35f0a4413f8e10a35b18f433451ab8ce61af2886c02b221909967cf874d04ca0984232800b024d203e2ff880ea3531a443f388149ef73dec0f551a7828a055c6634e4f84ee09fc72751a58d3e13928d1c67b0d790c7e1ac864b03fa0c7a321c67b09e21af21aec64306ba19ba8d0c35d0c860c6a8cfc2b505e146762fe869d0b79466e35385bca33309fc8cbc47300f54656320842ea32712ec1b6917920b244828c8c33d0589463e0169174810b061c042466383aa198a352c6a50c59463621781d0810b00dc042518b806e0a84040408585420212890c5a12241462638181d0a30f0d6c18c48098b42075413b85cb1012098a7f9c4691fe506de0248789036e02227e8c07306da16847e84799814e1cfc3a787990186461609081ad0769460e81e84d0a3030a3403d510fa21e11fa40fc81f089545fe2e588098ef22022394c51b0a9d016e394805aa03f0124126823d20160222230c41b203d0036230800d08c645e41b6917d8eaa45ee3bb8266a2f30db40a48126833702c40cd812ca2ef0d6418c517582f601f28b9c0ab020603628acc5a122b115162a285370c5945c6019843ea2df1a3c2cc8f7ca2db0d6c0688114a2d70f14357516980e6166c13e836d08ce1e2c3a98777024e002c8914083854e020a09ec4bb027a048a8b3c1550a02459625c846f041d458e3fa85a8a2c3115c804444b8086112a8afc6870b4945761f682c4a2b714f42dc46458c8a12a2305c69d0b71126620c824305e5125624c860b09293fde1a48ff6a2b31adc2e4436f86de081a8abc30b1305455601c8440892f120424b48538616214a8a9c0130035))) (q (ReplayFast.packedGroup 6 0x175413c8291056a31a460e8c41089e153401592951002200c3f0873f0f5e1eec3e38825251211fc00281e3036a06c4061450f8066476c2878e4d0d4a22d462e529f84c6001c41248b58126365a352c5d50b32316c6ca8cd91c6601c42398027029601ec3ff87330e56148c3f087ab0baa1664218854d2276172421e8e43089a4bf2287c59923b601249958223049a08f412f86a50baa14a4287846b0b521fcc3fb87fd0e9a3e7c3d587630f761cd494f808920c222d49448c311926308c8758c44a513113c94448b5805201ec0f488b5000e470a94fc2b505ae0b7c84290c318d2024c6d2450f8d4a14a42ea91db2656093411e82230b320124287808920c2326c01484730b521fcc3fb8763220a07a4007929e8a1f0ad428746a5a3b64cac126823d0b320124352846b0bb24ca46148c4f192a10c4988906101120b5c16e82df11aa06bc4a446a5a3b64cac126823d0b32168c0248c9f1e22341c7a2802908e610c49518d6d20c2022415a86a4a65700cc2cc804900d2113499585d50a524cbc23592ab0fe61fec3d587b90f8e4cc46249333a49e3292998c07101263754218854d088e1e2c2e484f31be14cbe64d85290baa166401484730b521ff439a807b1bc24cb60a58d008a1f14a42ea85990a1e31ac64690d10a9a45fa287c02908e616a43f987fd1f3e1cd4287908500f6052c6d3532b9e6a329c994c0931be51a9664f80290d4944c603d91310b9506de7bf82c1036d4c9e015814d0616030a075c0eb096d449620d8049242e067489290a0a64b07548f85323897a0504990c36d22fb07542d0827522fa20aa98fc049242e3dfc1609306a63b466c2db8ef30a460c2c0f54f7b82ae0c2c7bd807aa6371fd4955407d853601f298cc27922094c5e01683350682407c16b8080a62b175480b531380022092988ccb3189e427461c5069a0d231da525ca4b14920d0a529ca5314a20d0a987c03125b14c36528827514ad430e2ef90c28ecb07ac06486b38d661d9227cc4f90d6e32b2985d1ff0f7e4822626c50b09fa313297fc7e10f564bfa660c5f319814b0e0398cb3258632ea984d18700d94b3602482c301120fbc1784e75a59a3a32717c7bf2581385e73a8e1704f638ba3e4c1cf039216ec27d81350ba61f22850c19d2141188e30a8622a56347fc3df406180c24ac2983c049011206ec17852c38b424b0a8d3d1a7027e354286ed19321b94b6e14e92daa60b021c09953039d1609dc72153018fc21722968c29d0bfa4b4297fc5c925fb13cc22351f5814e47d297dc049011206ec1754fa9a25606740e7851325f604cc308868107ee3ea438652fb826604b40b28382a5b717f496d50cf8d4e433a7a8cf511d1e3d1c6b785a125454be614885990baa1ffa97bc07b1f0e4342352cf4b1a0e379c7228e8d029646647c3925a8d331a643524243a35e090a45ad2f7029604e466148a9915222d436888b6a5ef349409f8ccc9fab18647ea52f5874a224a24ec04901120bc406ac0e706c2044a057c49d015e035290dc0d313be27642b4891696fb486c5be813f16c5049609081250016119413342439c8e09dc7474239848608e41a1501d899e43d4246901c9ceb09dc1468e74a5d30a3477951ef82fe106c14e86a707ae483c18f91ee9fcf0a647f35225a44a3bca02ac1e7000a015406144a5a5d209ec1468b9a8917129427386950915049e093800b04cd4bce14e85baa5e305747cd92eca5df05dc20d81d0a5db1a34816460b853a182a975c28d1c994ba65ce827717614b9e6ca82771b4d4b9634f83d6a5c71a9c2df52e184ee2ed2906c5fb24191af618286bca543061495052df829601ea96ec16b1f7d4b6e20e82f2a5b30bfc1818204901f107440752d7852609fc5d852d59b9237144028dcaa5a70a540b990b502594a7e7488599253d4b4620e82eea56f09fc14992b6a4db183c30c865924d94b3e0ce8132a14305940e4471182ba05146b446c7a1421c447d486110d8d4b367a28f3f259747fc0ae9126a59314443ee52c79fbe25244b386d712c54b1625e814522d14b0e25e907a862b0a5418a501988364062960c50308fd49c63449270947b499c3f94a3b947a28ec1a152bf8b3217542d252bd8a12488a266c46509994aee2eb859925731a2c0ab8f7c8f9301ec3e4847ea4e3175c93852b79fb22ec295ac15700f53f6614a8fd8a5671f0480192aca563404c7bf52af83a2039c0e6521f852a487a956c5990bb216aa955c5990bb216a2954c27f17693e1625d8f84869b05741a652a786da05141329126a54b194432985c8a19f05cc272416d82da433a242c08f17a103ce07980ab8962185424280ab22e605dc18d52a3827e48b489352a189c24a8427351d78a02475a950c69f0a2d4a7e745922d1a75138e0bc84e2a53b059c90e505d8122417249fc30b127d4a6e0248f829723176c2f58f4c8d7b0bfc06c450f99c2496c66c43db8d7a0f6c28747cb811e024c5c8449781f61f2c24b4e19850609c470c5175806e45d294cc2af12a944861b69120a52f1a1c1e852958b32172a80ad0150b4d4a4e3df9110a5231fd423f5175854245d2947c2890d1e169a946c1f701ad4a2e15b85a103aa41ea82dd05b1efe01b287cc07521f14a262a68580a257067489544eb89d611fa8fcc91b05a626d2086c031021a47e2943c21704ad40de25d91688277) (q (ReplayFast.packedGroup 6 0x485c8ed803302961a940c98089056a0b047bf806505ae0b7416f81c9039e04d417b81b11a3e339c6648c29097a01d42d081d523d10bde2368469197232bc174c4db0b7906c60d882e904ee329a174cc711d52385c15cc5bd23de1a7428941b1805610c40d882b900f61ccc3bb82e921a23a8a174c4312546168474b42b998e2075496141b198724bdc69f41938092485c0a5818d034242ac40890a91efe4c7c0dd81bd05820bac68881b10056064a0d8c46d08d232e465781a78b6613920c9c26b032616840d38f75196636142d987ef09ca12ec7b541a784d6069a077d1db1c9a476c78e84310362176407741b188620124073921700664004226859923b603bc235814b0362022415a82c11efe019416e81cf09f611fc3e0877124b631c47518ce71a7e0a440d9c029254506c68ed80e70066052c21880ef0b46012490b818d034220448548f7f263e06ec160860105d61b2413582b10716344423585990056069c59a8cb31666361409f87ef0ffe3df433a84bf097614b429291d4834f10c465392a31aed064e6388ea319ce042469f414b8092485c0ce808905823dfc854806501620b7416f8fa881df166407391db193e341c7a28473235e00a49518d6d224a3bcc95d8e7525923d3a073c0e7029644dc8ed80ef0326391c6ce85df1c7a15340d3419381ce38d40a580ef01ce476c2a685d5034e365a077c0e723b63932073c0ef029644dc0738f1e82530c2c1b6897c81cf476c0a580ef1e3a14a42ea8599005a0124094808901ce0194126823d20c23ebc016804900ca088c13585290baa166473d8f0b08d6442c2d4800300561fcc661922d19f904a67d7829b04d600b402482b505ae0b6c03280e7230e375409490ef0326496c3ba8f9f0ea61fcc2d4846b19ee35648758f0e832739fc69c8cdf1cde064c18588d6825304a492d8f9f0fe616a4237846b1e1904a673c8e7f1cde39f4235901681df052c8ed812901de153489b81b1034e37d20d8c5df1e6d03be2ea854d1f5e0a6c135802d00ee012402982c7034e36a428782bb05720ad404485d101ce03bc032824d05c60b9418c89bd10e627b44c9809f069e038c32a82f7035f0c9439c41a79f5e00b402481a701121744073806505c60b944de81b310e5069e7d7826b005a012416082d70aa6019407381ae8253052c89b91db1eca476c6f9814b1f5e0a6c135802d23b601240d880892082113407380650446093411e906105d23a5c03a81d51eba10c40d387c10f7e1d3c3b081291a0e492c6644129805643ac0f3830b1aa9039e7dd802d22de039c1958329035243bc094801f03be189c309851d095211020d8c2b505ae202c22681b105d3176479a41b19d2e496c3bb87c71eba069e79a81a588d6493a0c4c5c52041052e0c48c5d0312323c0c4814b0362476c0d28c490092022464d8ca70bbe15341358ca918da09d46528c8900661414968904101aa174428b806313ee21bc17481b3136506968ed81b10296062462482c1056a326c6538ca904d631b413a8c250b4207542ef854d0b9620043b8826906d61d3c03a8431194a32247f990eb194630d43538173025e0f5491e83d28313069445a8188834b052c0c48277012636a20c4d205029744c462e9131191e44c46249131184a052c8ed81b1006644c494a8ca70092177c2a681a508b602242e8818d1952329428281a7049a08f48308c3521d604dc3a787df09f217f49688189117d069e024808901aa069c14e830b1911069e024808900ca45bc24e835b0bfa145c4c541a5984a312422785df009202246548ca5249e1f043df873f0e9e1eac8758825186a00140d381a51022019406a80f5053a4c9c6445295994e323c2ef82b50a9a143c6365131829622d40a5913122ff024c6ea5131a3b606c40a591312652024c01480331be211b42ef80930a9a113c0248089031a10c40388df519a2042469481a7034a204406a8da9053a168490584eb00f544c615a93290bbe1534049850f1b5131063f7813f08ca44c20a5cc9b029638fa2e2c5a10e661cac3bb87ab253d052e0a58f0a8ab304246ac414b9bc206c4352804923b6156404480330296116c2388e870ba2340401980490112410401485c51e651ede00288248b8b07542a6818d1e6e3cc46c685fd0d36310498e85b70ebe10dc7cf87b709be434427d85c49b1b145c79d85070d6e45344fc4c418bfa4b4434d8ef30b6e0c2c2a183211325174612f855300ca0cac8b7414b806601240449041089a3a1c68081d50b421534218802900e2052c03d87330e561d9c3f087ab0e3a111c2e885d30bba3ccc21891c522fe3cda2e8c5c909e63cca2acc029056a310422e8471252a3c4c67b8e791e1a075484287730ee21d8c4008d8d0b9a15642e84f178d361c326c6cf0f0d6e3c5c2fe8d8ca52b153415a8e8703aa42143b987710ec620042e585d30bba00a479b8d0122ff3cec7988d8d8d364c72620cde1056a00a474385a1210a1ddc399932d00f506be62082db05c2234c0d789469883258446e82d9035e26f2352d1db1e6913ae399872b0e5a1f8438e87c109d61722287c5a122fe43420d8d1db0a1e06c43528c5d04fe024c6c646a5a35e316a0d8c26b00920a4413c8c710baa14a4635846b03620224634844f0a9a310401980d50446160439081e38f8e4cca06ac06501aa0baa0d8c46b0a52) (ReplayFast.packedGroup 6 0x168423480f882d7028407380d904c6326c22785df0a9a128c8078819047a148c111824d00c616040db91f70fd6035c09a816b1869098e0248251194d06be014918082a305ac6b340d9835e054406c81ff9bc211b4227821081b305440738431014200bc251900f103208f41268063036e47dc06b80d9026a028c6f0846d1b5234a49328dc682a3039c0d7854d0142054423685050bbe113c90481ff0f8e206411e87210a4649a20a8c0e7035e15340248251014207fc2518819047a05443948fc5049a11cc0db91f722e62044161808907fa0fbc79b8d8d217e16c478b415181ce10c4050802f0946403c40c823d049a018c0db8ef323ee054406c80a31d0e49946b3423d903201248c981b7047a0224121c2c10586437211ec1a907de021c9668fed05d506be02482511be6012412881ae836f128c95040e780920944050802f01ce01a422681a7036e3294653823d188e312c2348210847b10c464d8c6d19461414234930a836f06dc6f880931e6506de0248251014200bc0738069089a069c0db81ff1bc211b4108c5df086237bc6d492b1222107fe0498f3108e210c474392051c7e3cc4014815323fe449a0dbcdf3035f024c79a41a789464a840b640f9886203e4904416b8e9a1eac3db90d481f348b43df40e7847a09340178049015a418404493050586007c7df81df02d618841c140a18092039c90b80a101df00b407781b700c903be0249217262e2042062d059105502860508cf9014238d405080e700920314077846b08da11a40198c97192203e4044901f2156069c03240f98092485c1608f7f215201940d082d705ba0b7c0e482e9039d03be07780e701420314647802b0092039c90b80f90112407c0c681a1033a00cc85490ab01ea4bec0de826b035e357c053813f0fde01ec25d872f03fe3c8a0d7c26b0212356a07cc02b0092039c90b82c11efe00cc80090a900ca11340d082dd0392073c09a84fb24121f04396807b04ee39ea062c02b0092485c6468e790b42075413b80c501f211cc23881af0112407c7898f0d034200cc85490ab034f4c7c97d81bd034d06be024802b03aa09dc06280f908e6485c15a82c1210a3dfc3b987630066019411182d705be441484d8f1281f301ec399877704c60ad40448f0f031a06742ac40c582ae04fc77991251ab102860508cdb0142031407c846d18b903e606280a101de039c8ed80490066052c07c8089203e0634855806501ea4bec0de826b18ba009c0d78d35014e04fc3f7807b09761cbc72981ff8e8206c684984e0835f042469940f9889e177c2a6804901ce485c8ed82b505823dfc2a990a900ca068416e82df11ba073c27d92090f8e1efc3f087ab0b96173c22385a109ea3852062ce3f014303e405080c508da3092062cd01014303e401980ef0a9a012407392170356476c02982c7014203142ef846b08d206bc85480650342097c80f82d705ba0b7c46e90c3137a21cc6368275013e0f741a784090e761e9a0d7c049242e40040318f7f263e0b0404492fb215606f465481a719450316077803301f2326c050c45b23b6039c0a5854d0092485c239846d08e2028485480650342097c80f82d705ba0b7c0ff40a18056012490b9001089a06ac02982c701ea018c7bf931f0582022497d818d215606f40d780a7027e422405087510e721d043d7879f018a030c223863b0902124a0d7cd6f034e35a207cd1db01ce00cc07781af184a012490b9001089a052c0388d0101f2407c032931f25f609ac0d88d0f0bbe10c46898ce3198e17f42d0922d1c5e345a0d8c5df0a9a10c42cc85290b521fcc3d587b92276111c2e484f31a1d03e62ef854d0092485c0d58053058e0b047bf85532152019406f81a105ae0b7416f88dd218626f4439828d07ba0d3c204874901f106be02480e7242e00cc800844d01de06ac02982c70362326c1218089203e01947bf931f037a4bec108826b035e329465485fd053a1b1465691871912140c35b82b9861626420d7c5df0a9a166429485a90fe61fdc7cf87ab0f721eec41285cb254a16046368045057608c404f82fb035d090e2ef8049242e4004226854d056a0b046368f7f0b4242a403285cb03420b743f081cf0f8e49ba0d8c04901ce485c800844d0a9a06ac8ed82c70362022415a82c11efe154c032822305ae0b7416f81cf09f607fc2ef90c3241223744de8873051a1f1c1ee834f08121f8439087a50b9e16042c188170dae14ac32741ff839e06ac02982c703fe489415c824283ff21844a388d312c202841ee834f0bba1cec3d3840e836300ac02480e7242e400422691db029615340c681a12156204485480f51efe4c7c0dd81bd04220b042e982eb04d606c417b83251aea029c09f87ef188201ec23287330e561cbc39687e10e9a1eac3a087c10b924a948fa8447104a0314061847f07ce0be402281ff06121f3a192c26b021235e42fe829d0b661b146be91a70a0622a217bc0710a9a10c42cc85290b524be43f9813f0f561ee489d84470b9213cc6ba41b184d600ac21881b11ea217f414e85b30b623e9c7d291871de6055c185889b10fa15d444f41b18a524be40c9c13f1acd03be8ed80ef192a476c788846d1c7600a40738049032633fc7408f29243235842d08109027e063403d80890e660ad493941938066052a077d1db1c9a10c4077804901ce)))) (q (q (ReplayFast.packedGroup 6 0x32e0658061805e435c024881d021a485c12280311f12094403082210582076c394854f20320c72065c02f01964384624802f21c2032c647814b005e438402480a10196091486b80d5020603e40858089035232a41f7829905d503560a5802f21c2012406582450062069c06a802f1f12113409c80d90bbe0ad42a6815108ba172c40187af104a001400088010e9e1cfc234814b21c2032c86b80f503c632946128ca9194643ac1088c3483c730946548c89250a428a0a8c0d9005e43847c480cb089a177c2a68c6d0b4205442e541a7805e0a64654414b805e43840658c8f005e438406c80cb029604e20a8c7e103c5052e0178f89089a32942a6843108d617642cc81a518da1f043e387bf00ea4bfc93f4139805e438402482510196329a06cc0cb005e438464d40cb819604e46ea40cb805e435c122804904a2032c09c8df11be607fc06c8df4819700bc02480a10196091486b81390296040c07c810b1b5202240d483ef05d60a546f8843108da34a49628dc6829704e4065804904a237c42ec85990b4610c42368071005e3e2422690d71b5209fc6f9854d03fe13ac6688027254646646948135241648fc14a811309320d841ad92e50c0104e604980cb9e16032c799410b805e091412140cb805e435c12280cb08e611c479b8f3101b3428c14c8547002e4b8c86c40cb9bc21a942a6802f00920944122803121ae3a1c065826b04fe09ec79b8ef30a8e4b6c18a8fd904123cec28b8113043a1adc28383390d8a27e2065c02f1f123a1c352843100e2113406580d90e5603e46b384bd027242e403d87ad262503e601790d70216040c02480a10062436a06cce870b4210c491691c51ace069c79840cb9d0e16842a6843100e200bc7c4844d048a435c68080cb0e661cac2e287e10f561c7415a844709e612742e985c881ab035404440cb804e4b7a017c02f165a00bc0658a5f005e2c240178b2701b200bc0248b1508da052c563844f0bbe153421880710066187430d833f0682077c56c801f0b42202427582b50112067454980b701f205ac08384fb25de2bf20a5c02f0092094459440d9819600bc06c8a5e819700cc0248251005e187430d860f067e0d0489b8fbb0a96077c8aa801f019612a487780b681b3036401780e781262ac206ccb15005f012405080d9005e3c8206cc02f1ec200bc06c814b1e72039c2348cab03063d62073c02f01b2039c0a58f391bee01241288505195639447b391371f5e113c7b48e9b04d605a20a5c14b01b2039c01780ef812637da06cc02f01b205446558049242e03ba0a8c02f1a2a036401781511e7211ac65591371ed1054601781511ec10b763b485a885af0c2c1b68894836309e40b4415181b201241288431005e052c0a88c631cb6367c89b8faf1cba386c135829b0bd2166c7189017213a395c8778d3682a3052c06c802f02a209ac7d78caa82a300bc02482511d3632ac6fb8f67226e141422781691ed1052e0178f3881b300bc06c8d15005e39440178151004e012490b803320021134128814b005e3ce416b8ea71b1209dc09f807b0e661cac39787670eee1d343a081b101120ad416092a724b63dfc7848f7700ca106c14e87c904460ba20d8c0a70092485c0c690ab0342422c8548f6f01ea06f40d842d7805e00cc024921704a2052c79c802720021134038843105f2075413b8d7b014e04fc25e810900f606343998731011241f43b387d90582166c7bf806504460b5c16e91050392073c29184fb08821f2424684d9099e3dca17cc02f1d35036601780d91bed0ba6291910484230a7486790bf0a2d05a62cd85290bd2458c23f415188da3ce206cc0931e7100be024802f014300cc809402f8092028401780e701b2060c89b807d02a23eec1288faf01e604d40b4826b089a084417c82e91bb23c8c7958e7f1abe3bb425d800d245d0be623584691e4d0ba61748f2d1e4e3a0c7778d630bbe0c9488842e985d234946eb8da51b8a01cc25e800d22c90ba62ec924f0f821f5480192ab0a46455424690991e4a38da108cdd31e1e3c347898f111de611bc2cc931482a3028406c91370306039c0248fbb04a23ebc8ef813502d209ac079844d02a2084480882e908d611a47b642e985d20be47ba8ea51eda3c1c90483259fa21efa17cc4310bb211fc3e087bf2006499c9558f6b0a52394a174cd851a6a361c90485292635084689b8183042211ac2348f5684230124079844d04a2060c17482111be50ba602480f3089a094489b818324a20ba403984bd05ee3d9407c85a11d310bde21885d9034a44ec3df42e99f7605a489b8d79009203cc2268faf04d63eec0b48135030617640d287c10faa400c955852322aa123484c8d7282a310c477981511bca3d1c7458d6b1e7a098e25d846f245d05460a8824d9e6e08f62378f3082a33bcc21881511a4e37a49358da682a33cd471f8e8702a23cdc29485a10fe646fa079cfbb005e019c067865a81b3028407380d901e6323a0b5c145035d03ce05080e701b20284073917f1e15039e0178049242e48448328811049a42ac07940d981b2329406c8df10126039c06c8d6b02720364721802901ce35ac038843126063a2c2d0816b1e7a11c47c2416b83aa028440c823d0a46088c88281b70ebe3bcc7cf927881b3036462480e701b2098c64d8505089e05ac61a8c6d1946) (q (ReplayFast.packedGroup 6 0x7540f5830b17ae47fc5ec40f984a2002405280f902430a6c7d740f98bb202642358599005e3ebc13580f917722ec480b8bba81f30264235807501f22f5c5ec84b905ed03e604c8bfb08d61764285868f256611fa054c02f174a3ebc135829b173a405c5d340a5831e0024128802f226602942288ba316d202a42e08c00815311442358fbb0056113409a81711f5e196c7d8826b17062f545db848d0a46029c18580c703521d12052c251031e002401780a508b611ac04c8fbb015217045b840a9829e44cc09a8171024217045ee9321177d029601780a516d20294128818f01523eec09a8171005e04840a791330b8203e45ee414f8b822ea2090c5c1171503e61108bbe815309447dd82510012063c05285d90b3244cc01782c7026a05c405487c120061cfc07c802b1706029c7d7826b0b52148c7d891551b66123482b40f98b3210c4064cb77213a2e9a054c5d9226600bc23f850d036a2e8c0888bd5180a0c2c1b040a58132002202dc36b1f3e43fa004c251005e063c052800900b62d9c6838cd902064294684405b814a0024128802f0152016c5fa8bb517e216847d7826b053e0a6c5fb8ef30baa11bc80b8bf280b702a40528009031e0944218802301ee3eec7d78135053e0a6c77980c900b63a347a58f3f03ae3d12064c1d91c8d02a6052818f04a200bc0c8825122663bcc0528009031e10c4021802301ee3eec7d7817104d602a402d8e8d00c235b2054c0f70046010c0a684311c222b145608e451a620d3c1b687ad0e9e20ac25f84c1024102960c78251086200bc6678b9315522ab46ca8da70086008c03a85a103aa3eec01c8faf026a09ac14f829b1bd23bcc18580611a4e43b46f28de3097211bc347913b20f61c8c3f9875f0f2e029408581e705920eda030c1d500ea08ba004c251086200240548faf05363bcc14f8d091f7604d46708d0308de1a3c0308d0481530944004818f19b23ebc14d8ef304d63eec09a8ce102e233141b693250eea1d4c8fd8d048013063c1288431005e002407c80c9176a2fc40a78faf053e0a6c5fb80a91de5076e347806117e50326226818f04a210c401180f71f763ebc32d8fb1026a09ac14f829b091a148c77980c91c8e3a3c18581d50ec903260ec830b01921d143a087670fae07ac0ea8e8922ce3a2a07cc02f01f206465d08bb5044a3eea07cd1331de610c402180231f763ebc2e0817104d638fc79b8e8716262c3c07c8d668013063c1288431005e06447dd8faf026a09ac14f829b1de600245da8bf117ee02a60eb8bf28013002479b4011891a196a004c23d1de610c40ec830b01ee008c0088e891d161a3c25c91d70fa61f5c89d87410012030a008cef30862076418580f70046010c03a81d500220bf405480c9091a196c8aa858b0b0a148c0888515063221a4433924303d621942e1875f098e3e7c91040a9808610c439e80a90f56194c22541d99c22390472181d788de076a0c8c18f04a200bc8998fbb0b8206445d08225176906460b88ef30862010c01180f703ae064422f80f70046010c2188e3f1ace029c09d80110e7a07543a6920683af391c7478d6f00ea0754053801083233bcc2cc8431246a0644745909d1a75064607b8023008610c403a81d50022029c6b3418fa1c20942090c36d014e01d439f874f0f321c6494181210c760c1c0eb81d90322063c10343e78b32090e21882430e550af60179106845301c46f3854d08a60d3c3d687b120061f8439091071bd2166423985d50296207c2e483e70cf20ff429192bf0afe16042d4862f0d9608a413f82930d221df415e43fd88b2414a1eec5d90bbe30521b7c295101d015e02b81e68683148c8af425184a20dbc1a0438988d63eac3fa810a86df02640478c4886c317fc18c886886a717fc29d860a869f010c8e043419bc2094419cc08b19350c66190864b06310c760178093169d0c668d0832106320d642ca861306561552128c31d04a10c960178b94863b00bc18acb4f005e024c5ca42f9853a14ec90642eb8fc24562128c02f17dd090e8e28bf2845f029c1b6871b0ee64c920d3c275034d089609a913302e23bcc5c0822184ea084618580a706da4c943b987750e821d4c3ce9185264d07fe25d836d0f7a1de4992401180224c9a0f1d2551a61076e3478060835307542cc87fb0ece1ddc2d681eb07324c920d3c36d264905463f985a88297010c8e84139a1be1ff2085c46f24e1040e2a685d508a608cc29490c90895016e22980430466016c41240f9815204ea077c851230e222a073c46f00ea4432054c30b03aa01d401587450e7a1d9c3bb871703d6079c92d91f101520294292852d044a08bc15d836e81b30d4c11b40cb8d1e1352030d1ff0fa6475a017c0cb165a032c01790e11956036403080cb01dd036679c80cb81962c2406580e7165600bc12280d900922074065861d0c32183c19d90a30532151c85d84a9216a106c353912b07123f3a073c02f0196438452f804904a2039c2ec846b0b32168c218802f048a036486b881d0196196432b8f89089a01c407c854d15b209fc06a82b501124c1c0ce81bd0376180438786871f961fcc3fe87ab0f7244ec39a8825088e172400084f3233229fc09f8a9681f301241288b290195039e58a80ca81b3032c01790e114be032c0738b1481ab16642e5880110061dc43d790ad21e1) (ReplayFast.packedGroup 6 0x2a942188227150a45a41b684bb22462acc3b981830e36029c5384227954e11ac8768ab5156613f434791b6844b2a8404c8a28844300e48094207807a128c35e41ff8532078a0f5c69d079d078e18182ff0a8e08320edc30305fe43920ecc245261d075e31c911a836f2a8c04c8a2b0143012405041a984f64b2a03ec07d001200bc0498099169505b622a8ca680fb0024017807c82a711bc3f987d30b52133c291848d087d032e0aa80ca829f0a54920410b8a82414a03ecbe10116323201ac76b046d00260858009006a43a403e818302a610c48708faf21e609ac0a78de91b9e37f46d78d9d1a5611a40f5414f82163ebc1358fbb026a0024879803500fa060c0a98431005e0b1c2cc814f0bb211ac0b681a90b5616a434791ce83531fcc9338d2882db060c6f7414f9b4e378c7798d2708de40da085c02f02a62e54085816d011e054c0048431005e379c1a787ad036e3bcc0eb8de9029e378c23881a92172369a0ebc071020611cc0a58d95035202a46f141b782a6379c1a787ad0ec20084004802f058e06dc6f491cb0a46151c6ca8233051a44146d341b79bce008408185d5069a08a46ca416d8216054c004802f188e313c228834f0f5e1f0c0b68c5108d6040c9048c3f01523134625416d989e0d3c3d88721188e177c88391cb187e148c11992888217075c0478153155e2aac0eb802100e200242188da70b4205b40648169036e36549738de91bc6075423981a922761e2c83d87f30e561ddc15a810b23324c946f68135028e0dac2ff841d1a4e0bc48dd823f049e41820d4c4b91bc905b66d3802108623bcc13d816d1bd214ec40c8de308e206a20b6cda71de609ec010843108e605b46f181a9a59637920b6c4731b4e3bcc13d84a3103205b42918541208e06a46ca41d79892054e0048431005e075c0a98183006a01f48748fbb1f5e43cc09a826b03b6078c604846903b1078e2188bfb17aa2edc1318b8283b72fc45da8ef317ee098c5c041d9806a43a40178bbf0b4201d40c18c0900fa2f748798b8b09760db43de90fd0ef2002c8f8415383ae00240ec831d089a00bc5a68153227a2fd20a9c03d005e054c8e48bf682a700bc0a9829103b62e820a9c599005e403c5f8815308e201c40ff8541174200a40f141ff807a10f20ecc1d7063a07620edc541048e4ada0ecc1d7001200bc5a681d917ea076c5f8815303fe2fdc15e8ba125c200bc5a68bf108e200a403d872b00e210c490041ff805e4aa4238807107ce054c03d8001221212e45f941db805e41ba0ecc02f03ae2d34004843103b22fc4238815303b62e8401481ff17ee05a45da84a51de64b2c5f941ff805211c4038802f0b320a440f1c24300f5076e01780c903b603745fb41db976a3bcc0a984710862076a0ecc02f03ae002440c853b17ee2d342a08ba1052200a42398523094606dc5da816d1de6411c0d4c1af03521cca0ebc1d7001200d4874807d21c202640c1824d1de63ebc13590f3030610c40ec81e31d1e35bc7a081eb80ea16840ff41e39de643cc0f18e87086249546b341e39de643cc0c184311ad23a2491784bd1e7907667088e4703c639020ebc0990671064613a9084830b4c043d841698a7617ec979414f830a1a9c25184e681f30a642a391152395032612385411fb102a680788190a821162052d2d9048e2992004c02f04a202940548009214a2e5a004c0a9014a094400490a519a900261288009031e029405480c91f5e00942288043086209ac14f829b1b5e373c03a85a103aa01846958e031f7605c46fe846909fa12e47f9907b0f5a1f048f285c308fd03268528d9c815302940178b9504a200240c780a519a23ebc2288d9708d61764135829b015203246d18dab0d1e4ab43fd8dad0f8e4442064c45108d617642cc80751f7604d406492d51b924a4c6e540c983aa00942358431061603242919155091a37bc34792ad0fe61fe48ff87d920221352064c46b25561da40f540a99b523eec14d826b02e2371c01280430862018469440a5831e0024128802f014a02a404c80c9029e113c07c8190829f429460a40f9886200bc7dd80391f5e04d4135829f05362efc1ee80750b4203e45c590ed1812303c090c4691fe61f0488840f997ba08445df40c9805e03e2054c0a5031e0024128802f08d6026405480c916be2dbc7dd8faf04f2113c29481b105364aac2858b630fe62dac7cf8171264a0db45ad40c9805e0944004818f014a026405480c91f5e0a6c22c814e819316bc899846b01922ef45d88fbb0a520a3c0b892ab16f21fdc3fd80a70e821f1c99381b5241103268998fbb04f2075403a84c5005611ac2ec8599086204d40b880c902421534294910b0a1e4aac118822705761fcc3fb8f9f0f561ee438e85190ec647c417d8825088e4a940f5867d008a120c3c6830d06e6130a090c27917b608445c440c984f211ac282909d02d22e22054c09908d617642cc8431005e2d740548fbb02e20322052c00904a2029404c8120832342945b841219f5e00bc14f8c0081f342945d440a5814a063c0048251005e16642ec846b01f21144054812116d62d7c7d7827905362d8c80b8b6c824309440c780a50b3200242ec846b01f21144054844d0242053e2358431005e3eec7d7865b1f6204d4135848d0a464aac3f987f70ff21d8c3ec814f177242645dd414f8056))) (q (q (ReplayFast.packedGroup 6 0x157450585651411014602882c1011108660288088842b086410a46bb8cf61e3c7fe81eb056e1aea008c44d00211af623592388d4b499c3f985c4876b1a2481643138cd23e8431e85b6842b085400f423d83aa0db418983b5059608f43cd467da00e4524316864d041919e633c90a51df519e65d8859b1de611ac5e984310cf219f40048bde8cfb3ef488b46798cf21c743f9867d21c22e7233ed0a51df63bcc5d882c704f236cc7d885230b8a2f7a33cc0751761077e28e81de8ceb263c1c689b88acb159449346638cc619d4492855b125119d62ba8569140d0a9e2ba82a68cc715e42b0856d12450a9e0f28e4c830306041534653a6321da47c5464b824e1ef2153c2a7210d0ece7dd8faf075705ec15543a387460eac1d983ad13090eae1d1894d076224e21d1c3a707560e8c49e458986b246ca208c58904bd10362088323081918ee36d8a04875f0ebc77d86891de90ebe345868d1ead0e761d7839d12f1186e31a8ff50cc1186640d86608c171b5c36d892c8bab3f4c7e6438f871e0ea41d0897e87bb0f9c50a83dd1385174611582351c990f9e35a83e6844b00fc11241d78732075a16bc28305ad173e218922c8b8b11ac95545c38be22e422d6c46b2559165604a905c8b1702543e545858be23de22acc5f124ad155623491108a5b06ac928452b886242e2292c26d0cc50a3e0bd828e83b700fc0ed41e3807e078a17bc63b05ed07ae1f281ea8a330a648ad4505836e2aaa27cc03d163d13ce03a907c89d701d484644c788d24592261c0750e45130603a907a897f16843da834e85d70d3c2a682eb0f6112760198541049610fc00b90d92035126622b90248927189c2a54407880e3bfa241c6270c2612a222fc28b1c31116e08381770391112e0ac8f9d204110760ae81ae87f30fb41fc81ce881f0f7450a840987ba10221f3c40f142a0f741f3440f8da61b6c36689c488131b9c50d43dd8dda1b5c1ee43e78da61b2c4e043dd8dc6286216fc2df250d0f562919154876f0a9c8a5436183021fc219cc59908de176c924431d805a478218cc47124450c4e1b682650f2e0ed2186c26d251502ae05584b685ef0d2405f831284cf223448c8267112a0e3c44b426787420e54451425184a2099c4db86db14050b5e14682771cbd099e36c86f1138d094637686eb0da626ea113c50300d507fe0ff8f5b09fa3cea0ffc4ff0a063cc2035cf631e6614247a9401b8062006c03541eb8cf60dda0b0c1750f11049e3ab8779024d046601f824703b500f60db80a102320584113809b007a299c7db8a80807b00f452390a514e900f60db833306620c9c19a82ff060a036c01e8fb714c20dcc23481eb03fe29645298a57261a075421880750256292425d836d04a241e413342518b4229a2095c301060a04aa113ca1f1f6e28820b0c119014206dc18082ff060a11b404a808f147e28ac51080db007a28a451a81eb145a05741128a27035e1cac1138a23025706740b0812a844f3f44520422585fe0c3417b41eb82ee0c6208cc0a1044e02540478a3f145628a408c827b04ee28b41128a26823328a423681b702320bf41288a23145a0db449b84bd146d0466514802708da06dc51a90210e561cc43a687d90232288c1318a37145a290451784310351046651a8a2908da06dc18082ff0232029c89f8a2d08360a741e781eb0d0e0c72113c0a106c20b5c0db83730442089c0418fbd1f763ebc02083b72286058c13581d5005601d41ea809b145a28d419c8a2287ab01d45728aef15120ce61b68338876f451c55d437394aa026c50f42d7a14a0b5c0ff803f149d0b5e0db90a5143e008c16b8373008629621b9c25114ae0c2c18082ff06620c9c19a833314a60bf4524836d107a4c340308a6885af06dc1808305259e29842348331064e0cd41998a5300ea06dc18082ff149212ec0a182d708360a741e781eb0d0e29b453485090b4213443e9871d0862296216bca611492050c05c830105fe295c0c582d686c302840db8a3f14ce026c01182211f7a3eec7d78af500822cbc0bd8163052e2c345818a9915962b7c2188073014e075438d8751227d0ce6053800d21c620b218eca3514464af4522431986020bfc20d829d0799094614e8250861b0a64123853d002d0c1e119822d1455020e0bd808285fb059c098428f86020bfc14d828e85f7058c3c441ffa14a07fc52742f786660c9c0f182f7053209720f5c30105fe0a740f542f786060bfc2a3820a854b185c315854109524552147c41b07990156003805484c70c04182819d02ca04aa128c30105fe1a9c0bf83d4849b093455d827715a109361418271157109161398a528487299c1388ade80bf017c02e801e847f14ec2db4225807e0a8c0f141b7844a06dc04e8095149908de1d188f6844b06dc04e8224844f00e415281e2844b06dc11280490441089604d8a24836f06dc0178227044a08dc04c90a5156d08f63b181e6846f06dc0178227044a429451f4227844e28940498a1e844f02640478a4c844b06dc017822521c22a7c04c8a26844b06dc0178227144a08942cd807508d608847d78039053628bc5168237146a48ec51b4237805e28bc218804104f2075403a90ed0306288c510836d005608be053822986ea448a113c1b7005e089413c81d50b3601d42358099004a08847d78fbb0072010414d8135154e) (ReplayFast.packedGroup 6 0xc8e22a844f145d0b562d186170c52152c16a83110a9a274a188c32314b10b5639c808f0e76299214bc6290c2e0a5c01c854b20d907ae08f8faf005e0ccc1988327066a0b540f58a3b011e29920f5c2d5023e3ebc01781d70622287c52c834f02061eb4527900303d6148c2e243118c3e047c01781d7061e0c44191c08f145d0c462278952861f047c017845885ab3ebc58d8a5b08e62c1c11bc11f005e28c40eb85990ba60d3c08187ad1586400c82181ea845701dc18082ff0b4646647e582b1026a4a5a101cfb5158507ae01f873505ca489a0ebc1d7014229020ebcb2103ae076e0478a6883af2c8401e846b036e047c2e9828f160a438456691d903ae2b8454d91cd03aa0db459c91230bfe3e7c59e87f3248d05f60468a3e826300dc1509226823f047c19983270262047c0be858d01423ec41b9417d86660c9c2c8813184ae080c12e411f8142047c01e85a30c060dcc01e85a30755047e576811f026202845184131846a08ac58d81db1585047e2e9830105fe16cc364811f15ee2ba40db803d08d616640988ead21f6107c577817d07a21a1c56880750b2a2b9a0becead007a16640db81ab08d6287417a813502f605940bb8a55151229d425d90210ffe009c49b872b1efa499c31b8677086a10cc41887e90f461032098c11f15d200f42d186030aae16cc3128617071604c416a817d15de1ac4347830e82fb2ba401e85a3036e05f4157411f8b661b242e986250c2e0bfc58881b7007a06ac2d186030aae047c0f5838b046e078416a82b302fa05d43588605061e1cf434786f90e1206e453e830b120223ec1ed88ce861f18143a2864312210b5618082ff11ce23941c6839911d21d143214237846e076c5664237807a11ac0db8599012a08dc16a81db149d0b561c585a30c4a185c0be86b10c0a0b543c09003249216a456485230e2d08de15b81db157107ae0f580a1013628b20f5c1b702f602841b9411f8aae00f4098811f03af166c2cc8ae082630c0417f823711021c1c321813107320e7c43e413186020bfc47b83b110fd047e2ab86c906020bfc08f8131120623dc43f86f90e0e1c0c384890b120e242448286730c6a198426591a88263047c2ab803d08d606dc36485d302620d14187835103d60c8c1f083e307ca0b543c090030e9e1dc42d581d7121e1be449941d78cee19847f0861b102a42143f3837b2116075a187c46b0d92174c34387030dea1bec2d58831105e244c48787f3223a1984901856083d7047c0db8131068a155c01e85a308d61b2418082ff06a20c441a586611fc2204c40a878303d623a448883d1061d07ae36485d3083e1be458281eb126a0c3c47641eb83d61aec292876f05a90c4636485d3121e20d418889310df2208433b89331ffa1aec7ff91ab05aa48b43bf435186020bfc38383de868b155c364830105fe1e443ca8817104e198418887070df60f7a188c90f0e061b24487888712621c240eb84cb123904c636482ff11f221f420f86f90e0e1c0c3848b05120223f447f88fb062219ec1f2862f09960ddc4958690823f155c0db81ab06020bfc1ff811f11ee04c41ef431186660cc417f82b7058a23ba098c3d90d921bec47e835108161e9440b8666823f0ffc2ab81b7035600f423586c90ba60d141c883d908161e943d087a30f0a205c3c78ffd0fce198408f86870dea1bec2d58833106a24cc3f9911d2406468a08fc03d08d61b2418082ff07a22c1418881d7026220dc41c8889151a047c40343118b46132433b8311061e3ffc0a1887a899320dc41c88891262201c38284c9123d0c3e31c830f03c20aaa1c8c3ff06020bfc0db81ab0aae0e441efc3d115f50e461a286c90dea1bec48589070c320f7a11bc30105fe1d241c882368e930c0417f887d071a21fa3a2c7070df62442321c38b0d920cc4193830105fe1be43818709085224d448488ff1262247c1cb86611112204c0dc8ffd0c86234239ec30105fe23e41cc89028c0b0c0417f903106020bfc1c983a511ed16ce312833306620c9c36186050b4600f45908ae916460b1456b82b70b66238c56182a308561cf477945b38ba60ccc19882b70a4a0b1447188f51f3e16cc3bf88f30da20b5239ec40311e11cee2948a4e8e73148c1998331064e0cd451d8529144e1cd601f92608e4700f45744719a2d22b4238bc03724c10eae0db82a59f6e3ef47dd8faf054a0eaa1b9c37314aa198e574861d811e28aa1b9c61d012a0dca30eca5b011a28c22eac17b1f7516562d587f3100a2bc22c5c04d00d115ce6de85731b7515d619b82568abb1874254445f8baa0a1422f43ed87de0fb42be44f19b7e3b140498c8288bf09cc62a43e988be17521edc67309e20fa41ed437987c60de22adc55b0aba22ea2adc5751106156c44245758ad215d445c457d809202222bbc5770b2a162c6db457798862d0c04d8c468ae7140427e8db68ac320a48d141f983f215822b7cef302b60524662456d970a2d440a28bd68ad73ab40ae8149185d07fe13d92a680d707fc035455f8abe1b7c36588c68acb314c0048c448ac7195c32c870a8abf231446486d31199034e2af921b01a6159c2be89288abf486c0698a0f0ad624b20fcc1f90abe276c2b689d88ac315842b18a070aee28222b1c5670ac6282a2b0c9d713a615844ea455f8ade15cc507455d9182157c44342c18cc6)) (q (ReplayFast.packedGroup 6 0x16f208fc48d07a904767d7925f1f7504660c386a709c9043e087804d0096416a087c06700d209047bf40db80ea16843de4017848e005a020c0a5005e02940208a33011e2c42020c04114b600e4312861706020bfc06d90a5051e3ef48708fb700fe13e47798b170d622b0c53d8ad702c61a3c1858a9106da25fa06dcb0700122c82020c04101b606dc7d7826b21c20a5c01e40db94b20106020803914b90106218803d036e00dc17f810f005e404c0208119149e287c22880db14c20474524812b04c6298c5238a5709fa12e4534830b0bb2210435e411d805e287c01281b7086200f423582ff060a01cc25d8a5104f2166c0ea80e709861ef438e8a470ef21f4c891836d023a298c52b84fd02ee433426740db821e04645279013008206dc1998331064e0cd417f830501b60bf45238a4b014e294c0178a1f004a10c401e846b0262130a08cd013008206dc8ec90231f6e0a3c03f81350286189430b803d0b461ac401b82ff025204640c0811f151a05f45374181806e0bfc5698a7302fb0c2c3478994825300dc1998331064e0cd418082ff15922b6c57f8a7d02522a520a1c03d0bb22b8454d8b31023f046425d8431007a11ac073916914ed0466218803d08d62ae455e9037150d043e8098041036e438408c8a65089e00f4199846b06620c9c19a8a5100ea047c53082fd1496043c098c4bd14c5047e08f84b914c5047e01e8075089e11ac087d10914d102960528abb15d206dc01e846b15ce10c401f810f14aa47648118fb715122bbc8ba8a750976050c38c8ae4821f2ba4050861c814b02840528af315d206dc01e85a30cc60a9452a40f787ce103c4e440a583c218a430b8557014a05f42a540a5814a14a439140a58e460c1c01b833303c20c9c12a89250bd22ba201bc0a501ee060457a81d715e6047c135810f15762b4413f827d14aa3ab401b81310b1a4b620c0c0a501ee05f62d1872281ef047c0be85a3007a06040be85a3007a03dc561417d81ee047c27c828504e62ae207bc11f01ee168c7da803d14b609c456b40f78366047c07b828b02f903de0d980f7023e09ac1998331064e0c0c19a82ff03b616340ec820c83b7047c135833306620c9c181833505fe08140ecc037048a299a07bc0a5023e09ac199832704ba03da0d9c1d7023e09ac01892d90496076459b828b036629920ecc1d70b4600f458d41d783b202940eb811f04d6078c12641d983ae029408f81d915ea09fc56841d983ae01dc08f828b0485075e2ab833306620c9c19a810f03ae07640d98a5283b313e4052811f04d60ccc193827304fa295455d8ead01ee09748c781b715d1075e08785a3007a080c52d410f814a047c08785a3007a2ba40c0c26d15ad043e052811f021e2bd41368ade821f029408f8279050a2b4207bc30305fe00fc10240a5823e189430b833306620c9c19a80a503ae168c2fd85fd007a187c59086c30cd62c8c56b8b1b158609dc13a8a5b1de644dc14781811462096c2828a7b021e08cc07b885b10be21742e386d710ae0b8442c41d7823e41dc05284f9023e075c527827f1571075e08f84f904f20a4452841b3a0ee047a052c1190366075c27c811f04d600fc87080a504fe2b720ebc60103b2075c0f590e103b5076627c811f04d607648708a1f04fe28a20f5c4f903ae06dc213846b023e09ac1998331064e0cd418082ff21c2023c529807504fa295c87d83cd14c2059452584bb029629620ebc4f9023e438452d827f15ad06ce08f826b03b2089208fc1eb023e06cc01e802f1462075c2e984f90bf617f458d8b2315ae0bac58c41eb836600f458341b3823e00bc0eb8237036607ac1108311023e06cc0f5802f08a228ca110c1b7005e088414791d91f6e0a5c020843108a219e45138a211452288c015806083d7047c0eb81eb00122c1a0f5c11f005e07ac5188237158600942ff8b2303ae16642d185d305aa3bcc20d828f04c60b2452d8a9108e62b5c5838b19086208aa16ac02f146200942cc82ff060a0b541728a5a85ab00bc5188025044247647db8fbd15ae01045488a7b162e003403041b3846e047c0eb81eb0bfe00bc2e981b314622c1c56180430862002401282d514b60a3c8ec8fb715ae3bcc548806114f50b5608f802f03d6174c0eb85ff046e06cc5188ac3004a2c1c0048b230b320bfc18282d51de60b9695c834d14f6036c58b42d588e6047c01781eb0ba6075c2ff8237036628c45618025160e002421885990b46106c1318a9105922b5c58c822ba45a1fcc395822a8593189430b830105fe0f3c1e6817f0d5106ce01781b703660c4414bc221051e47647db8fbd00822be45478a7916162afc56a800d01cd06ce0db802f086206cc5228acf0086023c0128a6d051e47647db8ae31dfe2a740308a82836710c40db802f06660cc41938335071206cc5648a35004a010c0478a61051e47647db8adb15fe2a540308a7c836711ac0db8599005e0ccc1988327066a0bfc1828fbd05fa036c0d9808f14c6292c25e850300e61af20d9ca1f144e288451b81b3144508de08f811903d7047c01781d703d628c458d8b07020608dc561847321c2296a0f5c5a30c021b2408f81eb05b60b94173861f005e075c14b8fef061e0c8c188854d0c560cd425a81b703560bd418082ff05aa26b448a89cb12e2261c4cf82950caa0b241c684ad1ded) (ReplayFast.packedGroup 6 0x1146fd41918be210c47dd81351f5e09ac01c846b1b6237fc03a859b1c0a12e427e8121100a027e2268152808b09cc22780d4800700e47dd84b5000637746e0840f1c1636bc02290ed023a061c24b8d28808b10c46d78dc11f763ebc6fe8423081237f42d0807508621264703844f0242380a001c4b51f7604d47d7826b007201dc11790c723c2000c6da8dc308963684756809f1b7e10c423c87370a9a177c0c190ed0eb6143c6658d290576029c015806106da011499290590331000e01c91e11f6a12d48638fbb026a3ebc1358003030643b469481910bce36a420587730ee21d8c400922b07d615346e28d93199a0754116802b0a410fae7268dcd047a334a0c8c4551b62374411e8cd6800700e48f08fb5096a431c7d7826b1bee117c6d28dc51b26376c6eb85a1056e06440ea822d08d20fac3b9830d0ec6000c00681e71a520c2c8798ccc88bf179c7da90c71f5e09ac2188da900ea168422f8e4d1b32113c24e44b5845e2e5211ec02b061608f224ec5a100ea10c40908d9a892f3bec24c83b11c0e1dc42a68801245511f639f876120fd11e62d0843100ea37046dd90c71b7e113c2ef81211b7910266ce82ab061a05bc204445f8a4a06dc3bb8dfb223e3802205c525076236421f5c4b91bb108be029808f08be11f4205847907d6010c2188db100ea43846cf802504f2075401c8faf1f760a6c09a8dd1092e37fc0c190ed045e335a24bcdb10b3601d4235868f1c0a12e427e913488fb023c029845f08f20fac8528e0a88f3026c6dc44678b4212ec1b6812701b5117e2b2857688ab367c7da8e0a889737047da8d8e886b0a6c8a5422f9a520db411740f981f23f9a219c5470b71108e234846b1bf9103e2f885e71c15083e0ae820e881b1a3c23592910b55102e20583eb1bbd102e04d8db4881312ec69443eb801237521c8c16709cd0de627d85fd0d36158c2d1803d058e151c2a1853b09be128c24d843721ce466c190847d08f226241c889e1074a0e644d789a108461a0c337870a83d7420c80441558c9a3f8a09ec1eb17a9004609e8ead0d1e055484f8ec304d60de42858ee108de17642e287f90ff61f643e384d5002211fa09ec0390baa36f48c583611f5e3eec8f08e2519de09ac0c3816f1dbe00ac7348ed51a9611bc03a81d50b3612ec0538eb7086213cc233818d0ea604f21bccec30a16148c8aa848d1f6211342378379179a115c76e85e90a5211fc71287c105421f540658eac86f30264761435989b2135c1eb42d5812a023c706802f173507f61ac81fd23ed057e08d815f05aa0de21f4c027027e01ea1f2c41f0e290f8e7b88f270a9a3dca1f0c32d20750cee197833b08550f7e1af82e503f615d21edc63101f90f666a2836d1cc50ef634083eb077a0e0a1eace7718c609d463a43cf8b0a156477143cd9d663b342a68ed0879736ec04c8bca8773195c32c870c86ab0d5432743b588863c421bbc02b06ed0ec61379120852f05fc14b417d88de05f206cc57901b10eae14e919c81b710c406d43a9805e19e21d1c46f07690e761d4839c86cb1b6c1b242278d92089a1a8c02706a10e461018eac861f18f4187421184f213aa02ac075097d0006000805480c309d40304137826e08421c4c02725450dee25c84c6861b01d41864377851a3dea0d8c46b036106a623881a886e7115c24e43658ba610221b1c47108950d5e2ef9288819711bc065407d835601f21a8c29325750d1632b926c866b11bc924413b804a04ea199c43124fd07b614081ec85fb0bf43ee433187d60d5c1dc842a8657038407842cf86563eca132c00b03cd08f61b681d5047a0b4c16781e704ca1d7a07ec0e306aa03f432743278a5a3cc42808f3281df090c77f83a3111e4bd40774323890e12a2188c5f31da50c3e37f8130860f0c1c187895f0da62572187c6d90dd625aa183c96312ce1b544ad430387960c0a182c46f0cb63ec42468523202a134a181c4dd2129033e067857086033b340178bfe85ff3b3c0178c0085ef0d2405d863907623f7217ace4d05323d2a072c65b0906420202fc36501ca017c08a42eb86be0b8c21542e7838240ba172c35f05c610a2170c63f0b710b563ac8792832f046c0cb40fb8cca1c9407d42c98a5e18242984245848a0fa463987e518c109161f4845e8487091412142a5854616e2126c4a309c5064e4fd89fd0dc626d209fc24d027e064c5c142978a22469212ec6412319064e0c9802f04b90a3e7d091d30881098e019845722c210ec299849b0d32139212ec13f012a351a12ac69d0e2906162a68185069d09360478192848b09144a686cb1295091636b86d112d1090e4b6894f0dc625aa11bc54d0e52283a115c4650b4906ce13681b2844b11ac2378f3e81b3084c16680d8832f0f8c7ff81970eba1e4a110d12b033a0064044420d8faa38ac2684205897a029c26142039de607ac0178bd483d707ac1018ef5011e3224029809b1f763ebc756816304d642946a88efb1b663ec477e85230d4a10c47744203811e322401c80992046371a0f5c0991b8d078e44e80bf10a9076e08b915483b3255482a891683af11a481f847e836f15340d9c2b70a1d03562a682b701a9044e07281128303115c085417d8b3609f4827414381c6145c28981ab098a125a098c3630cd504ae32091dc81e30bdc7ed8ff681db03c407641299fd6))))) (q (q (q (ReplayFast.packedGroup 6 0x327a305c5a10711171e486860b125d0c4618885c70cfa3b12328c29d0b7918fe36589648a7b27fc46d84f513d50e6e1cd889112760e5c4a1439b8a7a0eb41cd897c8a7b229c1ca889c8657215443c88b106562272018c0310a7a092c7cb90b70ca114f67eb8654806300c429e85b50c7e3fc47ef86628d23258c341c6d712910946128838f0d061bbc36e8a168d070e3c12889c30daa26fa33ec5e51e9919e60b2812e8ceb273c4d586db13a119ce14c8f808cd7230c36a88c689ff3d0c27f8f488ccf01ac289838e8b57230c2d588aa8ccb25cc165891a8abf157c4614663a0920432219c299086517d64ef89e30d9627822e3c5dd0bea3b1a188c5f90622178c77245958d8a1b0419486110cd515e68e990a2899b156426642a588d2171a03bc0770549138e8dc84e28a97178492e422b893208aa107c46f041d0646237819087bf11bc92c43d587160f52136c2e307bd035613980d4836f09b40db45378dca16521d2c6e707491406228857888ab11c4280427984f211521a4c46d0a95077629b81dc81df0f5c07740fb869203ea06ac5db01a906de2f081b68cc3176435e40558862015209bc275026d157e32f855e8cbb070c0364659839219740e64635811e18d2310c6130c421ab232ac0311fbe3fc48a9836900c919468a9810c8c87000c6e9439988060e62320c08f16f918a63148c8c8c6f04c431b4639986a0504612461993f618644fe46378c7e0bca2b9d27b0ae50f764ff89fd0da226d21c9c39307b9186636589fe8733266c4c183991381064e0c9861914021bb44dc46198dce1b9436f89b68b2b1bc436c89c8874b1b3437289ba872701ac1c9867513450e4e1c983a5073226621c9c97b072626021eec3dd1de50f9e30c808f0c6d0f761ee8ef6873b0e7477943dd8e2a3ab477f85f90a06064a1cec7110b2a32721c7c2511f8627ec36b89b486cb0e3c4a2839d130a0e544ce40f787ce03dc1ee83650dbe271a1c7c3ff071e2512284ced30a123b22000c7670e8200020b7c46902dd0ba617485b68c6f02545e74635812a2f12317c093000518a65a5809b18f1189604c80028c3f027470e461da18e3ae230dc09d012631e2188c5f706210996185815704c91866641809b16a9185e25c815b03ad08f60a0823c8c130c843268543229d07b60b385911139031e015830b03da1acc0634605a38e139a2e3c5090be611fa2dfc03923c116ce2d9809b012a2cfa269c07509a516ce5b0808f183d16ae36b88c6847b09b411e426584ca031a2d2c09d0005134e01581d506da09d426380a709a516560a48c328b230c8432686a109cd122e09f8145198902be019810702f202bc25188190962122a2bcc4531e6915de1b6893685832c54588862c850305ec7794271850609c470842338e7e1d84140421d846615dc5fa420b84160874160457784662f1c1168ba08467174476282331c3d13362668ee28adb113408585ae8a7312ec5c444e396c605745b5431781ba441a096c54702590a965c181470ad900ee18b8177007505ce2dd84e30b7d04b635382a4803b00fc14a817325a604b40978539003a02d41bf867c89ef194432a84f68aeb113c65340458bd201122b8c01522a115960178b588ac700bc5d54535805e300a245c5350915158613d8e0c8a9711ac2348cb087eb0fd426b8015088115160178ba68a632e9c8638e588a5f0a74896452d8a7617ec8534521855216ea287c4511791142e2818c048a0b068c2be450182ba4bb227cc4991ea913ce2278f64836715340d944eb8a9a09ba271c69d0c0d135676c8fb51c450f8e7b983e304dd134e38f846522f5132e25d874f0ef6132a266c5e90bbe3b9a166c50b00050a06015815b05020c2c1328281061641fa130c1d50056029c1b6913f06161d543b3877703ce0b3413044cba27e3bea264c02f16b9131e0a080a700e607541b6871b0ea220aa261c3f3021d119e1f68b0086e7041c9469062866b1a3c2668334855f0524233422ba18e0abc1b940cb8456047c06544978b42117a115c68f0456125a203c02f174510162038ed3080a3ab225fc00918050b961f682e480c300ac03044b5805e1e24931909e895f00bc735449d8d1e00e432d843d091a148c82f80ca892f1a3c813447980123dca231d0c7194d101e200840688bf01cc880432585221022117c437214d000e001822f0649000e00180951b7111562cd925b20561022225c4571f05000e0018c48884740e403240b381661512137c26f056e1684857440fa2ee4c22205c0951d59102623585e9095d0fae25c81d685bb20143f9400f801e118c16e81e8857717c4144868f0609066625d800d00161302001c22f064a000a0b7c4b909fa1342001c003096a05bc6ea4191801a49620b7cfbb026a00e423585a3086205bc876811d030e34a424c8559032236a46dc843108d601146e69169097a38020c8cdb11ba245a425e8e0482df10c47dd81351f5e06446e18da11b7601d40cc8d2902de36f41bd8eac833309ac23592590d4a3ab429182a122c2363c2948dbe832310c47dd81351f5e168c2f88191057605bc1558499033236a403a80451b9a0dec70042bb8be210c41358d2905760a841f586a50a4645846d480451be50fae218846b1b56366418684bd1bf10aee6948073086209ac23585a3055612640cc84bb24ee201a0ccc5f11b56) (q (ReplayFast.packedGroup 6 0x279c05f8d1481c70b3c8d689fb03563fac31186210aa227dc11b88b3096214f44f583ef037610ac438835f0176038c48d856901f508de0dc84b10a7900c63648feb0062012435d8250838b1b24351866904a20f1c1e288b312b6057e03c8caa81d303a42da8fae81d300e422084d70a25013e11f80bd0026140c36480e90d6e00d402785171f7a18da027c0350d92145c01a83130d9206ac1a384c5009e08dc1f881bf038a071c50c8877118e238407082f7132e0cc44d4839f0cee102c0af43478c6e00d2189c5bf0d92145c3648637025a013c11b83f104b6285c12c831307cd08de15f8236862724bc2b485b70e52284a11bc3e70d9203dc36285bb066e3e8c16182370a9a26f43718a10858718d431440e9817a004c28186c901d20b0c2168517025d0b0e2818013017a03a436482c31f7a0b1e28983bc85871b241098033077a0c4c15f81c703e201247f242bf8d92141407b40e981d216fc153c0030126027464340e98d92020c1018637025a05fc189821304b603dc1fb914d07a2072407484e684b700cc20981bf038e15f402484228427084c04a82c28427121464342038d9227f401a812f0d96021c4fd40bd802617e42f18ed08027140c3648013017a0b8428b821313fe1adc10142138026178c10140bd8026140c36480bd04261adc28b80348427004c101d0a505e502f600985e30be60e9489b859281671b343698a00810f04c42a185b6802702cc16385030d92004c35b85e3010e431c29d82e113fe08fc31b91130d42136c26b88c707ea428c21c8fc9064236cc4d48397132d021e00985e30d6e06ac05985030d9200d40438feb0426131433984db09ae231c4f48203037e071c37e88e110ee265c88c80bd0e8e3fa424a420389ae080c2da83dc84070e84101421380261adc2f186c90a06144c01a40878d92021c0e7c3f10252165414c825a810f06ac50c804f01ee10840df81c5038e23842af887701c20bdc4cb85b70a8e47da027c6c9062500d636489ff07e23fac23b4013a14a02cc16386c908aa013c863853b05c2037401a823f0c6e444c35084db09ae0c841fa844108723f240098db30736021c0e785ab037e0b6404441cf8c8230ac0a08c3a810f46c432c8fad010d046e0128000806b429406e83d50a76155c281895b13fe27cc35c85b7006a046c1c74035858e0b6417186fd12e6246c4c68213057e0d1c0f2803482371b248d88f970966073c1b38087810e0bc2027c4550166140c364811b009e3fac2da82a70c6e135c1eed14f08b210e2153c5b505321b244f9831313f6094417186fd12360a9c4c6404f8a0602cc22a811b0532168c01e86c9077a0c4c12d8421082a06fc16c82e3005e0224028855308b2013c0698b3b0685096e36480f70d8a1d2c19b832905e200bc12d43bd8d9204bc1f886710c3104be36483dc8237429436485651f0215dc31b86a109b619a41ea8891023206fc37e83bd11aa04bc4a1839b023518de36485128237046c6ab4577a14a3e041ea895a8acb1b242dc85470a8618dc1ea89630c7e14ba1eec3dd08ef16540c94455a14a02cc28185f308ee0e94863853b0aca09ac14c8455222608fc35083210aee318c63a8b59191630ac012863b09b60fd461d8c990862000231dc30b004a29ac17e883f000230ea2bbc08f0aee290c0b383f505f915de0478bdf17822dcc5c684bd0aed11562b280b3214a11dc2f983a5218e09ac14c8cab011e2f7c6058bab02ba11540148f9a8acb42942f9909107490f561ea8e7719150e9665d808f005e305a170cfeb047d085e1d2863b137102ce28186c9053a02cc10b85650d6e145c1704565842e0a747d782f385e6024c047802f17310bce2b28c5285df3f5c17942178836466c364829d0252085c29d92130b723e5c333421788360a74179919b0d9204a4352865082331b24348852e81671b242f185f3042e02cc17c811905dd02ce14e8faf0165164e7048099182d0bbe7048093197502ce2f180b30126159210bc5e30356466c85280b38be602cc6298e09218e1b42059c6c9053a04a405986e70db6144c20d829d0a0628141c786c905e611ec7eb85930ce902ce36485030a261b2414e812908360e3c32b829d0b4600f401780b305e60bbc23d821706ce096c2c989aa8833024c04e8c8087331b242f289c30d8a0fdc1cc42ed8d920a7409486a7241e0b8426f8a050c921b7c1d28a03083219b2170c6c90cfa27fc1ff8feb0e96064c17082ec8dbb09dc89346d9811600bc5fc46d78252257a36ac5170809046628b8118880b10b420289b48acb02642b246d1811e2e62361cb8717762db411e8ba6824b051413d836d03fe01ec15a87330e5615f43bb874d031a0492360c09b16a515162a28e2487333fac194839921ee16da35ec0490d7704340f84699858e0adc34c874b13860b3c16382b722ba25da359d1fd097a35a2354c5a118d91a5e636852518b916f6634852518b116ee7f585b68a5f04a44b345058d8a1d2c28244c797be2e345e0823d16e50b0e04d8b5883e30fb421540b38a5e0b0c14e841b05e608e402785bb0b7a07c434b80b280030c2c13a84bd098e0db40a0882b0eaa00043a846a59fae199a34cc97707e225ba33ec9ff07e226d22c8c1670b222282331c30b132d0e864b382f30742270a2c4c029051a4bc21d0c3a10b12265a32ace4d051a) (ReplayFast.packedGroup 6 0x379c6f580d51b4d064e4ab89e503e649120bacc9b012237820a9cfa30b0e162a05ec153017a05d40c98fbd1e16064c21891751de63cc47dd81631ace0f7c743419383262fba0bac153076605d40c9c0971bc105d605e8bee829b0534429415f84d60a2414091e682a702f45f7808d19350456288817f083e1a7c95781d10e2a0da408a412fa5022fba05ec0bd09320ecc05e810f88ae3ec424c80330092202c07980670482094c0ef8112817b02f42ed8f38817b115c94d80bd0066115c00880a10092019c03481050482054c804843b0a6614fc2c7849b1e762c541608511021e105c097415388ae40a40698f3119363c2c79c8d01097211bc038880d01a31cac81040bd8066115c05e8541049645c42cb844b23d63e3c8a9836901a2044a098c28b04e631aa05ec457006602f48228049208240348c8857c825f1afc3894129901a054a05ec0d30a2a02f408cc2ad12b5034e142828b18b502f61938de080233b2c7af8f33013602f42f8801101a63ef47db85d523b2301c5b68ef7170e029c5dd913f206605f2008cf33002202f407d8f9105f617547ae8ef71e3610c408c80451d2904667538f6f07be362207dc0951966324c65b804518dd03a60ec8fb081c7009c5b6401180223b2a059c2ad12a9004605980111e6602547de8ca4816702cc0088f3301b2026c5fe40d99f5e175424c82aa81673ccc05980d3812a1b02059cf330166025465a40b39e6617c41a480110066115c04a81812052012462f8c2700d2458401582230a46194c63740119e6602cc05e8dbd01a6021c76a8dbd1dbe0044069c099179902f62d28f3281673ccc20c8002810f126408e404f8d62147c839403b820e00ea01ac637000100c623885888003004c3648031000200d407186b7047e1a9c7798ebf0bca100c34c8e86806b1b2403580e30062004c00086c905c21adc4ff85e51d7d0006364803105c2431c009803505f2444c2e08ef3047e1a8402785071e722fbc7438c9b1bc2340435b802104f6055c0438299064238fc18588450b2200046b340879a023bcc7c08321127e38fa027c035002600c411f86a105f23bcc88986c905c214ec2ab85a3009e0a641908f390d6e27fc4fa8991010e280c12882e305b224844ba81e501b21db41644087a3623e5c4dd8329071a1ea44d2404fa11e00c201ac6c900d6004c01880350d6e1b24170853b218e013c4fa884d010e0a7414c829f1de602cc17186fd124226440f28c5b1c8238445d08021035102ce3648251137618f48d086ad13221a041c689a4810f42440184035806a4242027c5190b720a7477980350d6e27fc4fa8a05042e1b7c34682e31406390449091a103ca264201ac29f1e8602cc650403180261b240188311010e038c35b80351fd61a9c77980d31f0202f484f804e81a700d43538ef30d421b247f583110b6a20640698321132e38fc1858d0081a700d435386c91fd60c442bc82511d0e3afc1ff8698817b259c75f82871935013e12c821d125d00d63648311006a013c3628595066e0ca42db84df0a8e3e8c21b82570175021e36480310622038c35b806b006900c600986c9214a034c07186b700623fac35386a1010e141c05e82990b6a20641908f350bba265c5068e3f03ca24bc7eb82e304a102f685280870d4e3bcc35086c91fd602f418783071f021bf432a85dd132e0eb41ca866b13520e146f040878d4e3bcc35086c91fd6168c01a85dd193e021c14c85b505ea206468383210571021e7c092eb0dad00c607186b7214a034c00986c90062073c364804f0dca14dc3758087143500c636482ed0062080c77982990bba393426f84a10946474c683832103260c2c1f8899081c7004c79c40d38d9201ac36480e31fd6034c35b80130b4600d442685dd1e7e327c074829d05ea3bcc7468029035103a63648feb0dae02f403c88b7078e3bcc7c092ea81c71b2403580d30d6e004c2d180350062177414e82f51e7e327c7798e8d00521a3442581a881a7004c3648ca11e8613fc0598129006202f4187830701a61b646f540d39f02392420d92e8817b1b241778250816711c414e82991de6162472440318b72150c3648129006204bc0988618806316e42a186c9025200c410b8131016502ee0698f34809f1b2450c86e90dc2270c0438a1680631b2409485b9042e28142a186df0262280a009c6c9002602f40278feb0062431c05d80e904261adc31b86a722261a8426d84d70b66231c85189e901820c844cb40bb806214ec86386c9009e3fac05e80130a0627fc35b821300723ebc7dd915523c20c0c26e811702ea101400140318d9200c428b80310d92013c7f580bd002602ec35b80fb0066038c31b84db09ae231c8a785b50a5e012408c89c3038e3f940f8411985a20e9c75640fb802602f4027803101761adc36480e91fd60f9c22c913d13c502ee0d586c901d23fac2d1803d042600cc071863709b6135c14790a3229e16d407d81bf038e0cec37e80af023232ac03c809510c624ec05d8cf08233224419588b103c60b5c61240fb8232057c2d540e38d4e144a018c6c9009e3fac009803100723ebc7dd91e10b6a110426e909523a609442168fb703b500c628180bd006a1adc364804f1fd6004c2d1803d04260a9c0e28031235a094419d86fd131a038c057869501f6138424d90e70a4103ee0e084dd10e2))) (q (ReplayFast.packedGroup 6 0x5fc13180bc80bb011476980111d7e0174001809318f9017675f805d019e31f405f808f16f60b0c7568145097a023c235843122d22eba067c05d0a223afc63e8eb308d610c42bd8fc1009633ac7688d470b320e2205fc5110f9a059c0ce912b03960734212874280db009c95a405d80da01743178c431d5a31fc8b387d3097211ac63c843121f2319a02ecead1d82033c6db84b922ce1f4c758843100b901b663e8ebf1d5a15ec036808f179612e434784fd041e1f6c3fd85ad17a101b62bd806d1d7e3ab402084570066060481491290566103c4a881c7038606f41a28267098615f2036cebf18fa3ab404780bf17960f9c2f4806d089e0b0a05fc0bf0bd203340368ec8819b113c75940bf88d63b5c75c84b909fa10c410787d321f212ba036c68f02ba02fa02ed0f91cc5012e0b3819d243a15f485991ec808b0174022804b03c60132025c05d0b4a004402e8045009601b41d9804f893202748c580031df6013c78f84f30b0a03341f18e9e819b12e47dd813523163ebc01981cf03f601be024806503b6070c8fc406d808a0174026c0951951012e022805d0096078c026404b808a004402e80cd009616941d990250a8211348aa848d009e01b42f3809b183101b68c58efb022e026c036404b819a0114008805d00de17dc06c8117009601bc2fb8039013a000c2ea8efb01362fa46048b711752113c11980e881b3036408bcfb70b49036604e800322ea476406c846901362fa460a8b7117162efc218844f014e132c074c7c10aa903667d7826b18123dc40748f2680df026c60a406d9812185c5b8404f89fa3d5a026c09501362d5a025c5d122823052022c05d02be07640228f910b49011602e85a502be076406c805d0b4a057c008805d03b20ecc2d2803908d617c47dd8fb705f645d409a8faf02ea01142918549040207ec08f87c108fe113432d806f00d219740368117033e12a4337804d009619940e0804f070e18ac1c983fb0685047e8ba846b0be2400c7c5811e808b0bec8ba8fbb026a05d42f8846b1f62113423f87c1200645d423585f1023e077c0be84f91e3201147ac41df9dd23be40228efc823f400c3ea8e71023e3a4a0cfc60f0ab905d623584fd03be05d477a819f1ae507660af805d03b2078e7de85a483b301742d2801100ba057c0ec83b308d617c48128541089a4554246809d01363eec8c5800301da04d40b183eb0369077e27e8f1883b3057c02e801103b202741d9800283b31694235917501363eec09a8163036a12e422c82bb17a9073e7d89155091a11340eb41b597ca2e145dc8bd7033f10c4935417589fa3a4a08fd28f023e0cd20afc05d0b4a033402e801102be02540c982ad048a17c441d846b195a31746518c6d0a2225444ad8457194e05d4294895909d21f8a0c9c5f1055a091441d84b908d63174636830d1955057e02e80cd012a323c6558181194e011463640ed89fa2fea066c05d012a026c5a740bf8aaa40f40b740bd8a2205fc20f815304ba451202ecf37002202f405f805d033e03342f581b51f7a3c442188f3f044a12e48ba8ef323b23edc2b781ce819b02fc0668fbd017e03340cf917500ba00440768bb517c22fc40c980750b3611bc16e40ed833e02fc066805d017a00448ba8ef302be47647dd86b301da04d421880e9044a073e74691691ad903a611a845308b203a20e2c0b70429064e7798bf102fa2ed2066c0bd00ba067c0c98ef30512116406692988327064c01f838b08b203345f78235122e1e1c09889df122e07844aa81d903ee27540fc89890a4e086c8da8fb90f0621b440a8354833f017405f80bd033e0ecc0dac5eb0325067e02e80bd04b2087405f819f02be23ac2ea82aa833f02f402e821d04b2034c15688ea83272fd40468c9e80bb02f42e1805c82eb471c25880bb229d02ae25b832d0155017605f805d1f760bec7c8817b1f5e3bcc13580f19e62359c0c88e8681db3c346ac81911cf10356019865b090607aa02ecf0b017a01742268f351d0e035479c40df896e037c0758489238e12ac0f080ed03ea07cc0988193127603c443141538a221a7c1f240fd8c6603f205dc6150925017680480bd00ba05d40368549085e00cc0a980ba82eb00cc0cf80eb2012017e3c381fb0b0e04c44aa896112c625642b383b480bb402405e81750c26146c02e805f085e02ea02fc06d00bb05d428e8627017a00cc05f81b5201e067c082805d1f26017c89c81bb816e067410c41b582ea00cc05f819f020e120c21d419f806644a20bac0bd006607aa089c19f06fa19e2067c47308de327205fc0bd017e11640668b911bc2033c8078111025e21b2067c515064e273a066d13d17ea140478840bf817a170c0ba80bd017e03cc22681bb01e610dc0248faf1f7600e406784a109b2061c77984011e6a044c03281c5232a03341058e3e8227018c08981b508ce21aa067c0490a2a0c9c089806512360b4c4da80cf07860f82089c06310e2494c1af83c307da10a2079c0491f5e00e47d880f31016019c80681fb067a3e4a05fcfaf1f7600e48aa865b089a06ec02481cf0306061c7798401017e019479a81db121a0b2c1168e3f12de07cc8268112817f018c18f826d136221ac4c180bf1a01073e0248515064e073c032891b05a626d41e181db87da0b9a0e7c06310e2494c1e1826c838b14a445e41bb8c86) (q (ReplayFast.packedGroup 6 0xac63e802b1c42046400580b30bda00ac01986c9052200a40b080490176115c8229161087644a403485230a0a126c082812b0446090400f868701ee071c30c401f8092169c3fb876303d2074c00f80b7253a0674926857c8177058405d844d023d02ee0248033201e40248948f95227201a405d8105037608520b0c5031d9504660158c7d0056388400580b30bda00ac36485090522144c08c40b39d7e00ae0b08c5d03260584059800b0056113422b80fb0a06329c0d88c6c805717bc019900f2012148c0248069044600aa0cfc9cf09ae17d2015c46b184a00ac3298c6c8327058465180b302c2064c6524161812a02ce64d80b3001611cc22b85ef1c7e3cd406980290a52194c74340d39c7e08b479a40b381a6002c2f78161016506661e282508317157c07b813f038e47b20b0c00b006610ec80485ef0d9201248948f0b1f8e01a47998f390a0a161c35b8a13088627c206cc6c907920f0496340cd8d06259a052cecd0bbe3b42040c117019a12ec6a6403b820e0362016c5a1056e06644a0400b814a004401d802d010209ac3c4817b026a3e440b082fb0b46002c756817509aa3b5476d8ced1a92399c25e9320818b0db406241759d5a3b4475980c788d239941578d4680170044052803b0f1205ec7c881611f6a0bec863800b019e04a40638eeb028b38dc6ae823d1cf9031e0638e2d1ce606dc78040c7818e3a4a094ccfb19ba33940db8d18819f3c1472b8d1d1b0608f4750400ba18e05840168f9102fa3ed43c4817b0c120204135813505f6033c07f800b1dfe3ba477b84fd0972179c2348129089a11fc3e0852b1ce1002e2f38469028a02e473d800b001a210c1858d2e828b179c2348145055e35dc0db8d3282a713f430b41459c263a5c185854d132503fe679846901fe337c66180b9001a002a07fc46919c60abc66340cf8f1205ec7da82fb019e3bf407ece9b1ca208f46bd40cf82c23452063cd73047a392a005c5a1056e0c342608e391a5e002c93240b9897612e46af40a5802200ec3c4817b026a3e440b08fb505f63bcc0528ec71d86387c7318d4519d20f64359917c814b004401d878902f63bcc7c881611f6a0bec86380a5017202f667b8d591c6608f473c40b9807a3cfc74481b71c8102ae6838cd9036e3382052cd0b1ae23a4411e8e48807b34047438d67014e250201dc011014a00ec055803d18f9012e26f822f139d00f62d1803d218e297c6568ca7015e144434d80bd0096309426f8c89186a12340a080a7214e148c2a380c718b902ae01d8c7d00763294055803b002202946558c8f218e00cc0be90c70aea179c6538ca30a9a11a42aa884f0f7e1aa440240ab8076329400880ab020e00ec05290c7194e32ac64785f70a9a113c05c80531946155482587c70446097c39083570b0627b41ed8872814b326c01dc0110b46029401e803b012a0514769403b814a00448638095019e3b2c76680cd08da3b2401d8ceb097213f40ac87c1004e08343968f02819f029404a8ecb014a02547598011014a025408390c71d9a033405580b908da014c76885df0a9a3b2401d84b909fa412c3e687c10f8e088c12f8d470faa1c842c189ed10e6051c07e84ce814b004406780ff1da602940a240ff802203fc0674145817a42f48538547055104a689481c1028903fe07f90c71e762c4479a8d010a221a6c05e84df23da3bcc246813f1ace429c05385230a8e031c71f40ff9032041c86584a3040e05e42a180af01ae0cbc32b8b2502a60c6a067cebf019e01c40088033218e3ccc7988f3b1e723cd46808471097217840ac80491e1615340948d6701fe05f445f8175031607040e180630f0e09520bec7290a9e120c2204175917e24a40e082d3137903fe029806504be22fc439818b0716107c4de82d101fe0422094cf39218e3cd4785854d086201240ce8089056a3fec2d08e86822b00a4141807a8157471c85180aa819f041c00890c71e623ce479a85e12052412c785844d0f9a097c2a68d67028e22fc0bb8ef3008b09bc743403b9d9a3b2476884fd2411004600880451d9d00460228011007604a40678115000602645e48003030600e4876808701e6113476685e9034a1f043a78ceb21d6351a08ac0cf002200ec09480450ae6000c04c8bc900063ebc08780f3089a05d475682a1022905d676491670fb21f142ac81a4825300ec02280111d7e04a42358fbd0baa476475a8ead1f7635242188135097a45a473341298022011401d8ebf09fa12e423585d51f763ebc756813504d61a3c26887db0ff616b47684117889a11ec18241159c42045c766405d9a8a3ac421883df1cc500ee0228c7d007618bc067403b808a31f401d8011019e01740228ed3022a01c404782c3179603b4218850f09721984109403b819e00440228ed300ba31f4020803b017b107c34f83b9017900ee01d8ec9006612e427e817508ae0604038846b1d6633ac7108ed102b20a442cc85d9025105d603884fd0972014c0afceb306023b4421880cd0cc10516024912900d244e47ca857d066e06f4363403b808240a422b8ec92052113420f845b034606840ce9211031a05142ac803b049215540518a8b0f821d3c87a4145a052113420f810702ee074427d811f80a60c0471081178362399208ad14509460452074c72b232d03660bb81d0819f011475f40bd8a22) (ReplayFast.packedGroup 6 0x172c2e484470b060ad435a84ed0cbe15f438781b91131017e0248033225201a421d8f95020a126c0e2400b8a22041c0bc800b0499006e02480330002006c01ac4572379006e00085d30c06006c75f80350102113402f82fb213e09ac0ba8ec880bf3b247568ceb1d96056c2348555007a1f04246872d214631f40d78e20806b3b24814844d0f9a3edc75685d30ad600d4851848d007a32047708eb71cd209ec063403d89fa0faa01ac1071f6e48443e69029089a15ac75680330ba60aa403580af0afa00d41c0805f1dc2031c75b401b8002180c2e9801b1f760bec7db8fb5213e04d4040826b0b62113401e80a11dee013c7808f051dd639cc0d98e2c814302840678129028a02dc2a6826f1d2502de7268e9d047a35fa050c04f1e36028407f80b70a9a09bc74a40b79c9a361411e8ea2814303f4690404f89fa12e40e7403d807a3bca00fcf45009e390a00dc0010c06006c0508081089a02cc2e980951956328c04a80b72146123400f8153192632cc2758c6e816f02546528095016e056c61240b78aaa1f1c39084b909fa00cc0eb848d0882148c2318c8f06ae08b462e40a18036000430180a10167025464440a1a05211343e685d3012a328c65284fd097202bc851848d0142075a057c5d30f9a40a42268ca52422041c01982a900d615f41c0805f0143052461a405f8aaa1f043ea84b909fa075c0b7848d0d0e11040fe80d703720d9200dc0010c06174c779801b0102113402f8e8681030124019912900d2402421d90971f26150c191821480bf3c2c79a84eb1e71006e77980010ba640a43e6844d073a017c00d806f9942327c64684eb18d5006e77982870035017e7868f3f1e8613ac744401b800248442089029089a180c3e681071de6181c024803708e201bc02f90a3021a077411d849f094e2c54316801b20161a4c37b857d249a1a1202fc00100d6017c2be406f9e1e3d246b582af1d15017e0c6805f1de501ae81c832905bd017e2388f391e163cd46b38e3f035e1cac3a687ab0f6e434a02ec0ab1a1500f6798803d1e71011e25e8d48806b0a342b0401f984630846158c2909d63072003c4bd086200a40b58109126e0e24399872b0e5e06541b8859d0ece1c843d58741000e111c24082648037484411d8049021a402c2be83f90589002e3809188800f15342c18581088e209431884ad000e011c30681e706121e32000c01f0036002c00080131d95007e75f8001803600040058013012a007c7c88ca4803f000404a801b0016004c3648505218e0c4401982270a260ef48d6866707da32947dd85d51f5e0bac03740018036002c36490c70002428c2bc80490a0a043400f812d03e20afc26b8250803f00d479940018036002c36490c7062200cc00f8f91051e3ce405085051936017c02e86a702fe03dc2af825b000247b409f8d0480bb02843648505218e0174035857d043e3c2c8f98f3280d73bcc14384030d923ccc00086b7037e0e64297405f962a02ba02ecef3218e2c747a28e4d015e1adc30486631a0d007e863801f006a390c7878f45009f06dc745404d98b606dc635401f806a3d2200dc01b1d9e007c7c8804c803f002c00f85f900361b2402e804d0baa3bec357822700d61a340278f6c80bb0ecc026c01f0036013200fcf370037002c364801f00363e447dd82fb22ea12647d7813504d6017c756868b00ba17b42848ec9010200aa02ec05d1d81017e00f801b1f5e09ac7c8800b0d9245d435782fb0bde017c11383af00d7002c36480b680bf03c4779401b8036002c00f805f030205842f6846b00a631f47598ecd1d9601c422792c1079a057c76887c708ca1adc980405f9d7e006e02f86870016006c01986c9003e060414780490a0a043407b81f107da05fc05984e480bf017c235800b0bde007c0c0809501d601ac07d405f8016006c01986c9003e0604147805f0d0e1a2c779817f09ca012428280f7082602ce0e381bf00ca15f411d82c480bf02cc005801b003e02ec64d86c90a0a01240c08033051e017c0bf85ef03560a2c06c80e109ae110429180df0b4e1fe43e88119019a0f140e3889112ae24ec4ac88630c6603041a58142819b1b24282817f0b5603340bf83bf06e64a7409f8d008233258c37983c503f60b4c2e340e18332256a05dc00b003e006c0c080330d920a3c059805f09f6141412883c502620c1a02fc17f071617bc36481ab118a04c4302896513de017c4fe850501ee28641dd81c7037e269c43a88df0cf6038427a81968167007c00d81810066002c364828f0bde02cc83a86ab0cfe1a0477984030512326c024929d021a07c4128894909b6135c1b9848b115502ce0058ef308061b24059405f89f6139200dc00b00be1b2400f801b017617b42848513108e3b240298ecb0972057a05dcebf00bf007c02f80bb0d0e002c364801b0bde089c16340bb80161b2400f801b00be025407d80bb01d715d464740bb88d617bc035d2c10f82400c93a8c6c8037115c00d405f8016017c3448f3080bf002c2f786c90176017c22b91ad026201ac289895b22d61414333405f8016007c05d85ef00661b2400d8131009244a4814806900d6144c075895b00be07bc21f84870c8902ee2f786c900d602de28989fc81671af44e0401b849615048028597216e04ac00d401f8766007a015c46b081a11948c1847e803f)))) (q (q (ReplayFast.packedGroup 6 0x11a418b84a5001a2eac6088bc1171a00a40d784fd006207fc399873118360ad43b387d9084e17f418c82f10d0e088c174400d88d2003423481af0e5600ec5dd8fd1170d00365bb800d173500ee218802903522eda002c43108d22d645a48b41029212ec5a3803b006e43f42958b57000a1eb407c91c316a9007e5f18431098a2d3c038808125ae1f34271801f17be445c5b1917901a1020609e82ff062e05740ce8469011213f40408c10811305740ce846901122eac6088bc103aa06bc01884b90e62306c3ec85fd09a21a1c2db852306ee41445b9408982ba06742348bb700d6101a040cbbb00d6151200fc68f003e30445b984b909fa0d8a00fc07106f6038c00f406f8b32176425d9267013e1982006c147097601c4006406382ca067420d81cd0a260d4c34e85fd0866018a035c27b035e3e1c00c4065889a127202fc44f241101665c584bb00b100ee5a38b4100762d2202cc4c516ae2efc77d8b8b00e201dc006c5a104f60db4006864a809b2e3401b8bc0808f300409e8b8303222eda022c029052204e4192403d89fa2ff201dc03d1689003e01d8047001e10c40048451008a3ebc2ea91d904d6013409e868f0b5a28f469e404da3b217542ec859900ea048477b80371ae901160078451008e023c63684310bb2166403a806a801f18940478047191e3ebc14d826b21c247640228e7b007201fc09a80b9001e3bdc01b8d5e801f00942ec846909fa013c29185c50fe61fec87c87c7001e016423f4047898a017c026800900ca43848528fb708b2011a032c04d08a2017c047846900ca168403a84510862329c2ef806b82423292032cc7118de13f401a404d88d201947d7829b009a1892032c08f191d017e047805f001201940358faf214a47641358efb08d23a641578d7880d701940048ca901ba11a4035806f18be31bc77b803d186d01be2348c6d0972036c3bc8c8918ba069c61a406b994a06742348c6d0972036c3bc8c8918ba09d400c4065801217540b48ca880bf023c312805f08d20134647405f8c4a17540b48c96809b438485291d91c7a3bec741803d1ac500662d09085264a0ad41b58089003204ca023c0e51f61011662c8faf23b2175413580451a5d00ee312808f00be00ec65b85d521c23edc8ec8f210862010c0238d88807732ac7d785d521c23edc8ec8fbb04d604d40268431008600ec023c0471d3600dc0738cf4807712e42348d411aae43e4347803a809b01346b2405f811e017c8708317197d017e02f808f00ca010c218806b214a32aa035cd8b1cba32fc75585d51f6e3bec2698d2280cb32648528f2e80bf023c02f4063833a014420d81652142073489792db0a25017e8ec8caa80bb3bfc0098ef6809b3bc40c88e84808f386c01b8e30808b38a40c88e0e807b12ec2d08075034e09d43bb800d0f1500ee3e9816e806f09f40c84035869e440c90440278a9a277200fc5d90699006e02482e503b60192003c29124ce03a2000c0070002115c01980492379001e00380010c0e0a5c00f801b000e00042ea85d301d631f46558027194600d464985550f821dc42de40358baa01ac07585550f821dc434b8caa803f001c0008607052e009c01a801f0002181c003860300363acc7668081089a00cc0be8ceb0d92174c7648159006e00ec2918441091a00f47654037883e00dc0ce8165214215f40e68063022648748338705058a0dfc05a855b067e439a01dcceb027e3b2c218846d00e23b3427e8555007a12e40908ed10f8e123c24884f70b3a167c2a6872115d6388439385810afe204c118864e806b00040038607003e006c236841f0ba640a43e6803b08b6113427d818d08fe1f043df80351cc23af475a8d430b42051c7cc4035886200d476a8d4b1cd2125c7704035806a12e402340359da214ac732401f812a006e78580070baa006c63d8c9f1942009c026401b9d7e001c0008607052e009c00d801e804f000430180070a8e0a8c0b9401b80363cfc7208f43036e3a2200dc0010862001c303841f006611c400d8271004e00d479c805d0c163a1a01ac14708e212e408381770076116c27d818d006a045471f4035828e11c439587310e9a1f6480e40279ae235b469881b71a75006e00086030f9a06740408f390afa113415a827101563cd40c48e86801743e43959198800f00cc0008049006a006c00086070a22002c301869b23da001c0228ead1f2231f42368ceb004e39940928d46808b001c00d8f910166001c00d80010c0e1444301869b23da002c7c88045012a32646498c31184631a40a080a0808b00042e9801b1f22180c303800700be425c226809500de0114655406f800e025400d8f91194d017e7c8805f012a323a035ccb318be06dc637405f9f22144400580950d3647b402f844d0ba632ac65380458a9a09bc63640079d7e3bcc00d80010c0e1444301869b23da002c7c885d3000e425c226806f091601146ac8f0f1cf233dc0508f14808b122c03580451e923d142758e8a808b02bc79c854d008902be7a68e8d1ada02861d884bd018901ae6708d0b09d6341a003cef30036000430385110c061a6c8f6800b0c12017c0038f0f003f007c7a440078a221a6c8f6800b1f22326c05e800b0a221a6c8f6848b089a174c680828700663ce45898f35161e359c71f80d30a9a029c185800708fa11743d687ed1002) (q (ReplayFast.packedGroup 6 0xbfc18b91130a5a0be42fd805d0052004c5ba8bc3175a055c01a8059171d00a602e911308da2eec2988b6d182600d418581570bc607b45c3402796962ecc5f4846d062e2e7c13b802720de2d940328bd3083605fc14e86a7009a42fc00f91d304862fb2013d11305f22d940328bd2802f11642d78bff004e3012006c46d00e210c42d7800d221e12f45c140158a6a2fec2d185d90b32005c837803b169e0054014929d2256067411080bf08b216bc1fb8489043e18044f188d913b2273427a854d181900a6218906f0b32176423580810ada0ff42918729005205fc2ec845916d204fc457906b0a9a2ef2014d2d716fa16a43ff87f316b6173c5b640158862176423585a3005201ac94e912b033a088405f84590b5e0fdc00a80a30912087c300843d139a278c46c89d90a46111427a8211177500ee2358b4b17662f9c13f8b6500762e7c1fe852320d616a409f87f3253a016c110403b88d609e402282b5044204fa00bc5d900822fec5f18b4f00da00ec00b8167253a44ac0ce8221017e0fdc00a80b5007e106c1bf90a1039a1d0c1b4835b065e093c838801d088213245d684d706b20b6c0c5403f833a014489580b1017e088494e85a325ae42cc03d83910a82091c03b4017807610c42cc85d908d6023c20d817f010200fc2a082470ada0a541b790191ff2082415a801703a613ec26b847f07a61f043e3836b0ee21f8413485cd17761adc5e140818b3211ac16a827f0101023e01d84310b3211ac96b8b7d0102042c6d98b830b3211ac5fe8389097a45a45af40898bfe467a040cba716ee0e24264406d8bb211ac2d181e1052201b43e68167253a44ac0ce8221017e0fdc00a80b50162014403d841b06fe42840e6874306d213ec197835b20e210f4220844d06b2135c23f82db0f8203dc3b88019178501ee1f9816705620e0c85986111faa0c8421081c901ea4774077406d807601ae5fe8b83052210c42cc846b07122da201dc5990bb200ea032c03502ae2dfc02cc19d00d500ee807844d0075012e0da8c06806b00d40b54047852601b2006c00d0a1500c60768c06804700c40028023008e012a02bc13b2162069a025d0a51f5e0a6c77d90e11e4e395474f8431008611e48ec8fb71b02134c68d4023808e18948708e4b21c23edc01191d908d63ebc14d8e931a1a012c7758f051aa636cc21880430bb2029c7d885230421012e8ec8fb71f5e09ac7dd813521c2008c7498d0d1ae60c2c0ea80a706da448c3b987410ec6015c06140479f7a1892011c0250046337201acf87034d00c6002808f00b200d43128cab191e010c2288431062e011c0258221017e1aa415a803110461534653404b8862010c0238ca50d52329c2ef81850d6e11441a787ad186a10c403984bd0f6611d40258cac808f14b488982f90a7617ec02e8047253a088485985b6808f011c0098c6518ee30b408d8c3c808f309c62f8c6f00c230da01ac6251956011c02c8065195200fc22c843b02da11ac2ec8c8f14be01ec94e82fd017e0fdc27d91d30c02067c01a8cbc80f711ac6528ca7186a31b425e805480cb32a40328c59192a47346344065994e040c62e404780b232ac02380a90a82091c0858ff900ee323c0328ca880ef059c895819d03364b4c2b8916d02aa0722032c4310b3211ac2268ca5184a31b461a8075097a029c19986610f7a1eb427d87570892005c2778db30c72048a023cca90bb2166464784510076317423585d914be11442cc806505fa088405f84fb056a11fc3e087c70ee21f8492d9069008d01960128043086211ac6528c2518da081461a403b88d600ec3fd87c724de3f0201dc1790075018e0ce801880b3023c651404d8d4e05fc273404b8d3617f4288804a808f317c92d8c6e802f05fc14a846108364abc8b680168077128c40c834109cd00c62e980310bbe3302018ccb3002632f200fc3f7035a1a741e9400d8bfa0de48534005800a00345e4400f80ca1032006c005000e02640018eb31f7605ec75691d91f5e09ac0638ed0800f023c63e400588d2003c0028be3000e00240018faf05360ea48528c19178201d42cd923b1821001e8ec8faf053609ac8528046800b2f8c002800905e500165f18005001a2d3c0038b8d003e30646088b8d028e12ec038841b086211a40188563178243e42cd827f0e561f4c3de812707d205bc1b58b730d0e053a018c147097610c423480290522465c39590f91781007e00f83170ac5007e0a38029053a11a45e0827700f61cb43e083ab2122306c60b844f0549001e00f843108d248540188b87181e176493380070fe61cac5d38bbb04fe3f2c1f48687243e2db2003c029028e001a018c07109fa10c46008b8324ce19840a3872b0fa616bc1d18c0506de101c0148291232d007e2349215003e2e1c0a383170a8a00a45dd80db04ee437a00fc43108d22e0c18b8147080e00a45db91ff0db900365a78c03033a106c0b281cd09f60144850843108d21314020800d00620564026803b003d013651c8b6d015a478c0804031801a00c45fe819d083605940e684fb086211a4262803b976e47fc3df805f0a260dbc5ff4031833a11a400f8bbb181e151413f8029114a006200fc19d08d212e45db80db0ef2393c00c8406801b1314031400597c6007c09e800508d20034018805925ae011a018c04d1831003600284c500ee) (ReplayFast.packedGroup 6 0x14a4009916100b5013e007803f008a10c403984bb009d016600080411f6a016400080410062009c006805f002e004404b800703060c74877802900560114991803e80bf020c8ec8fb70056011401f80292646004202cc00100823ed4013800100820164018800d00be043c0078013036e004202fc0010082009c02c805d802e00c402dc097000d01660168031010647647db8045007e00a4053894100210126807911308b1000601880010122005a000c031000202340034003801a005c0c180290222000c02440538b3643e40a840518baa011200dc3c30035013e237927c809b01d4114401d8226066c11c801c809711c420e404788e6011a024c171008a053419086470c9a48da001c003025d01160018ef28083000c64d403f8006359a01ec003162100ee0018b148067000c79b403180063afa016c0031e6100ae0018f328053000c680402780063ce200bc0031bc100560018f3a8027000c79a401180063a1a007c0031e1500360018e3e800f000c5f74005830e01fa001c013000e0014000800f0005001e002800d0066001c0098001000602740498011076e31f2008c005002600040018093013a001c0088fb518f9004600280130002000c04e8093001a00440c18c7c80230014009800100060274756800d002e43bc7328e2119d63b2c9918d46800f001400680130002000c00a8fbb030e009c0c08603000e00140008010804f004c006811d002b00540024023a1820c84250914e80230044364850d0da9004e0178004801b0034002802f0002000c04e8ec8801b0014017800100060034007c09d1da10036002802f00020b34001803300a600340078431013a3ab400990c7002e3ed47d7851504d603cc73280c7089a01d42d090f30c1205f46758023014a0482011cedd0a8a1534185898a802f001401780158002000c049809d18f9004e002802f0002000c04e8013002a043c2664015800a00bc000800d001e004c001809d08620b347d78005005e3ab4234800100920aac11580f3089a11fc3e087bf0faa400c0658e6d23fe3b7a009c005005e0004001800f012602741668c850bb2005c011400f800a00bc00080030c36001400790c7005e004c00082cd08d2000c7d78fbb0a2a04d4079844d08fe1efc04e8e611d6e013c8ff85b11091003e002802f0002000c30d8005005e004c0068001059a11a40018faf04d602747568ebb0b32003a006c005005e00041668469000600cc00a8431013a024c00690c723c213c422792090f7e319c01791ff1901005e002802f00020124019845700d2019c8b0843b0a2a161c2c68fc713d6273c22189f6801b0014017800100060054049809d08620b34024800d002e112c003918b004710c4002802f000213c46428c67089e166403a81211901005e002802f0066389c62b8e0d1f5e3eec25a807504d604d40378d2c801b0014017800100060054049809d08620b340f08017001a0d8425a80d5089a001c234847f1cca1f042d0845f1a9a06c46a7400d800a00042788c85001a319a00bc005005e000408780050066012422b8069005e0004156824522c214542c68950802b001401780010006024c00a40138bce17640098eba802b0054002802f0002000c00b918b0c3d00560028033002a478400b4015800a00bc0118007000a00bc00082cd08d200547d780f304d6113423f87c120061dc401385251d7606c475c40279d063a042cc8408804700140178001021e005600a8004802f00140178015800248cc0014013800a179c2ef861c801b113c0d840078bbe0f3a002c005012a00a4002800d03c6001c0098005013a000c2ea8fbb02c604d40f1800d08d6012c002809d000617547dd8163002e10c400985f1026a00342359215039e148c3f18bb11f7604d47d7826b002600142f8868f0029005e002809d00063eec0b181351f5e09ac2ea81e3001a004c2f88be517a62dfc34784bb002b045c0154013801a300400680050046027400180271f6a3edc041803b0062005c7dd8163002a004c2638baa802711a47d7826b1f76058c0028013007a2e740168b76807b10c40db85390619004e7dd816300723edc0028b9b177a2ec45af844f045a08cc3e08555002500ee00281e3004d00c6002809d0006009c0418fb71f6a00347dd8faf0a76058c1358015006200142f38bab16e62f7c5e08261171900c60138005013a000c7dd8163026a020c7db8fb5001a013c0094029801a2d3a013c00d000a02545a74023801a2f8a00bc0050bce17dc60b4015970a2f5c5d28b6b047a2ee2009c6c31ded003604d8004800f00f40184005801a2f240038039000a408c3124005800e00340028edb07963eec7db85d523b204d46768ead1a92029c00981e109aa399c2358eb50862499476a40139f6e33b48ec8d490baa3ab47118eb50862010c0308e66800f001c006c023000a2fec0068fbd000600e421a90e10752060c87684bf17d62ecc5cf8b65026e2dfa006c023062a008c29a8005004600545fd8027169e004c8378c01062e00a4006929d044202fc1fb821f002d00365b4800d0b422eda006c46d086200ec0068e4d171209dc1c4403b977a00362ef800c805311b45dd8c0d16da2e9c2d0854d0bbe09dc40482b5044204fc5c383e9006a1ccc3968ef70fc21f040bf829d0d4e4b442e4805f11261b3c609401388da))) (q (q (ReplayFast.packedGroup 4 0x43840204023802e006e017808b000d002e0008005001a004403a802d005e001c013802108e2006c0198023008a009400784310296002c0098159019200a2011c01108e200bc00380210b4201d40ae80232331009625c802a80370004002800d0013037415e40058002009c00290a50066006c004800e80370044016805123b200dc01f4005800200bc0038025005a009c020807108e20014019859900fa0a4400b8011003600fc0ce800f003210c43bc90350055006e2388071028e12ec8cc872b101a003a002c001005e001c002808b002d0016016847100e2000401380110b4209dc0028045003600a481080238e5600ac402800e803705a4009801b007e067496e401b88e200bc00384bb00aa003a002c27708e2012c01a8733007e1ddc0314001804e00c40008041009e3ef400b8005010a011402e90ef005600fc9188010800b013c0008041007200140188059006600340008041009e3ef400b8039004e176c022840100b6427c0c18789010e00a4011801b0c06455a027c001008201640198031004e00b402f8011009e12648c58013001e01142a592290671013e018802d009e016e02d8016809f017c02c803300020104018802723b245d4027405f80b200cc2378001008200c4013800d050a0ecc00b80110a4a3e7c3f98f8d0a46) (ReplayFast.packedGroup 3 0x14c2eb8014802700bc0038019001a43840088041004211cc00780a90052011c1a8872b002a1eac21380bf069e00fc00981ff048e022200cc0191f7a010200cc02f08e6004401a803f0f9a02fc0148351002900260028001004e00240c78019004644cc0204019801a005c0178007008a006c020800303060044005c03f00ae00a2004c001001200140008eaf0082009c006800b05f2106c14e86a702fe00ac1eb90c5003e0d7400a82430d6e01e446688ad0dc6232a005c001005e001c0028eaf008200840388027008a0a34007843100860124014801103aa134c01f912b033a028c1ba8018800b001400680010016)) (q (ReplayFast.packedGroup 2 0x60c008800d008a000c005400f8b3200bc01e803b00260114899817f005601042398015001a004413f800f015210c40148389007e067400e401580260114899804108e600bc003802100561664148800f0862010c00881d5002a00a41c4803f22564a74051836b009900563e68819094600fc2919145097a) (ReplayFast.packedGroup 0 0x9c000802f000e00140048033001e005c03e90e12266))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24361 : (runProg 6 (evenMask 217) (s24361,get4 s24361 0) p24361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h44 h71 h85 h98 h103 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u104 := (R u103 (R u101 (R u71 Z1988 71) 101) 103)
  have u99 := (R u103 (R u101 (R u71 Z1997 71) 101) 103)
  have u111 := (R u103 (R u101 (R u71 Z1999 71) 101) 103)
  have u119 := (R u103 (R u101 (R u71 Z2000 71) 101) 103)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24361 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3820,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z927,Z5850,Z927,Z927⟩,⟨Z1620,(R (R Z6866 u44 44) u108 108),Z1620,Z1620⟩,⟨(R (R Z2906 u104 104) u119 119),(R Z7479 u111 111),(R (R Z2906 u104 104) u119 119),(R (R Z2906 u104 104) u119 119)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5077,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1106,Z6222,Z1106,Z1106⟩,⟨(R u57 Z2067 57),(R Z6977 u111 111),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z3138 121),(R (R Z7601 u85 85) u99 99),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z592,Z5351,Z592,Z592⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6512,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2439,(R (R (R Z7265 u44 44) u104 104) u108 108),Z2439,Z2439⟩,⟨Z3304,Z7719,Z3304,Z3304⟩⟩,⟨⟨Z714,Z5601,Z714,Z714⟩,⟨(R Z1494 u85 85),(R Z6771 u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2670,Z7385,Z2670,Z2670⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z985,Z5962,Z985,Z985⟩,⟨Z1649,Z6906,Z1649,Z1649⟩,⟨(R u121 Z2939 121),(R (R Z7505 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u8 (R Z378 u7 7) 8),Z5126,(R u8 (R Z378 u7 7) 8),(R u8 (R Z378 u7 7) 8)⟩,⟨Z1138,(R Z6298 u85 85),Z1138,Z1138⟩,⟨(R u98 Z2160 98),(R (R Z7014 u104 104) u119 119),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z3201,(R (R Z7621 u85 85) u119 119),Z3201,Z3201⟩⟩,⟨⟨Z639,Z5402,Z639,Z639⟩,⟨Z1358,(R (R Z6622 u104 104) u119 119),Z1358,Z1358⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z7285 u111 111) u119 119),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3326,(R (R (R (R Z7780 u44 44) u99 99) u108 108) u119 119),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z755 71),Z5668,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1511,(R Z6798 u104 104),Z1511,Z1511⟩,⟨(R u37 Z2716 37),(R Z7411 u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3614⟩⟩,⟨⟨⟨Z88,Z4453,Z88,Z88⟩,⟨Z1025,(R Z6022 u119 119),Z1025,Z1025⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z6933 u85 85),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u121 Z2975 121),(R Z7540 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z478,Z5184,Z478,Z478⟩,⟨(R u71 Z1180 71),(R Z6369 u104 104),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u37 Z2296 37),(R Z7036 u119 119),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R (R Z3258 u111 111) u119 119),(R Z7661 u104 104),(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨Z677,Z5443,Z677,Z677⟩,⟨(R u91 Z1392 91),Z6715,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u98 Z2583 98),(R (R Z7330 u85 85) u119 119),(R u98 Z2583 98),(R u98 Z2583 98)⟩,⟨Z3415,(R Z7805 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z815,Z5748,Z815,Z815⟩,⟨Z1539,(R (R Z6816 u85 85) u119 119),Z1539,Z1539⟩,⟨(R Z2805 u102 102),Z7431,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3690⟩⟩,⟨⟨⟨Z182,Z4961,Z182,Z182⟩,⟨Z1063,Z6078,Z1063,Z1063⟩,⟨(R u37 Z1882 37),Z6956,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z3074,(R (R Z7569 u85 85) u99 99),Z3074,Z3074⟩⟩,⟨⟨(R u27 Z518 27),Z5309,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1236,(R (R Z6442 u85 85) u119 119),Z1236,Z1236⟩,⟨(R (R Z2377 u102 102) u109 109),(R (R Z7219 u85 85) u104 104),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨Z3276,(R (R Z7680 u111 111) u119 119),Z3276,Z3276⟩⟩,⟨⟨Z698,Z5499,Z698,Z698⟩,⟨(R u91 Z1426 91),Z6752,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2652,(R Z7366 u99 99),Z2652,Z2652⟩,⟨Z3489,(R (R (R (R Z7825 u44 44) u108 108) u111 111) u119 119),Z3489,Z3489⟩⟩,⟨⟨Z883,Z5784,Z883,Z883⟩,⟨(R u27 Z1564 27),(R (R Z6848 u99 99) u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2866,(R (R (R Z7461 u44 44) u104 104) u108 108),Z2866,Z2866⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3825,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z932,Z5854,Z932,Z932⟩,⟨Z1627,Z6871,Z1627,Z1627⟩,⟨(R u57 Z2916 57),(R Z7484 u119 119),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z5086,(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨Z1110,Z6246,Z1110,Z1110⟩,⟨(R u121 Z2106 121),(R (R Z6985 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3172,(R (R Z7606 u85 85) u104 104),Z3172,Z3172⟩⟩,⟨⟨Z603,Z5361,Z603,Z603⟩,⟨Z1321,(R (R (R Z6576 u44 44) u99 99) u108 108),Z1321,Z1321⟩,⟨Z2449,(R Z7269 u104 104),Z2449,Z2449⟩,⟨Z3310,(R (R Z7725 u111 111) u119 119),Z3310,Z3310⟩⟩,⟨⟨Z718,Z5613,Z718,Z718⟩,⟨(R Z1499 u85 85),Z6775,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2680,(R (R Z7390 u111 111) u119 119),Z2680,Z2680⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z999,(R Z5978 u85 85),Z999,Z999⟩,⟨Z1653,Z6913,Z1653,Z1653⟩,⟨(R u121 Z2943 121),(R Z7513 u99 99),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z415 1),Z5141,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1142 u85 85),(R Z6317 u104 104),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2166 u108 108),(R (R Z7019 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z3205,(R Z7627 u85 85),Z3205,Z3205⟩⟩,⟨⟨Z645,Z5408,Z645,Z645⟩,⟨(R u91 Z1379 91),(R (R Z6640 u44 44) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2554,(R (R Z7300 u44 44) u108 108),Z2554,Z2554⟩,⟨Z3351,(R (R Z7787 u99 99) u111 111),Z3351,Z3351⟩⟩,⟨⟨(R Z773 u111 111),Z5704,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1515,Z6803,Z1515,Z1515⟩,⟨Z2776,(R (R (R Z7416 u44 44) u85 85) u108 108),Z2776,Z2776⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4659,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1029,Z6038,Z1029,Z1029⟩,⟨(R Z1787 u39 39),(R (R Z6939 u44 44) u108 108),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u121 Z2980 121),(R (R Z7544 u104 104) u119 119),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z485,Z5190,Z485,Z485⟩,⟨Z1206,Z6378,Z1206,Z1206⟩,⟨Z2333,Z7184,Z2333,Z2333⟩,⟨Z3264,(R (R Z7667 u44 44) u108 108),Z3264,Z3264⟩⟩,⟨⟨Z681,Z5460,Z681,Z681⟩,⟨(R u27 Z1397 27),Z6720,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u98 Z2587 98),Z7337,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3434,(R (R (R Z7810 u104 104) u111 111) u119 119),Z3434,Z3434⟩⟩,⟨⟨(R Z824 u72 72),Z5752,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1544,(R (R Z6822 u44 44) u108 108),Z1544,Z1544⟩,⟨(R Z2827 u39 39),Z7438,(R Z2827 u39 39),(R Z2827 u39 39)⟩,Z3696⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4987,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1068,(R Z6094 u119 119),Z1068,Z1068⟩,⟨(R u37 Z1907 37),(R (R Z6962 u85 85) u99 99),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R Z3099 u108 108),(R (R Z7573 u85 85) u111 111),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u91 Z546 91),Z5316,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1245,(R Z6462 u104 104),Z1245,Z1245⟩,⟨Z2383,(R Z7230 u104 104),Z2383,Z2383⟩,⟨Z3280,(R (R (R Z7698 u44 44) u99 99) u108 108),Z3280,Z3280⟩⟩,⟨⟨Z702,Z5506,Z702,Z702⟩,⟨(R u91 Z1430 91),(R (R Z6757 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2656,(R Z7371 u104 104),Z2656,Z2656⟩,⟨Z3496,(R (R (R Z7830 u44 44) u108 108) u119 119),Z3496,Z3496⟩⟩,⟨⟨Z906,Z5813,Z906,Z906⟩,⟨(R u27 Z1572 27),(R Z6853 u99 99),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2871,(R Z7465 u104 104),Z2871,Z2871⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z936,Z5864,Z936,Z936⟩,⟨Z1632,(R (R Z6876 u111 111) u119 119),Z1632,Z1632⟩,⟨(R u121 Z2931 121),(R (R Z7493 u85 85) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u8 Z367 8),Z5098,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1114,(R Z6262 u104 104),Z1114,Z1114⟩,⟨Z2136,(R Z7003 u99 99),Z2136,Z2136⟩,⟨Z3181,(R (R (R Z7610 u85 85) u104 104) u119 119),Z3181,Z3181⟩⟩,⟨⟨(R Z613 u108 108),Z5371,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1330,(R (R (R Z6602 u44 44) u104 104) u108 108),Z1330,Z1330⟩,⟨Z2477,(R (R Z7274 u44 44) u108 108),Z2477,Z2477⟩,⟨Z3314,(R (R Z7772 u99 99) u104 104),Z3314,Z3314⟩⟩,⟨⟨Z727,Z5637,Z727,Z727⟩,⟨Z1503,Z6781,Z1503,Z1503⟩,⟨Z2692,Z7400,Z2692,Z2692⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4271,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1004,(R Z5998 u104 104),Z1004,Z1004⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6923 u99 99),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u57 Z2948 57),(R Z7520 u119 119),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z443 65),Z5161,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1146 u85 85),(R (R Z6324 u44 44) u108 108),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R (R Z2217 u99 99) u108 108) u111 111),Z7024,(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111)⟩,⟨Z3209,(R (R Z7652 u99 99) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5415,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1383 91),(R Z6666 u119 119),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2567 u34 34),(R Z7312 u104 104),(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨Z3376,(R (R (R Z7797 u44 44) u104 104) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u8 Z792 8),Z5721,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1519,(R Z6807 u85 85),Z1519,Z1519⟩,⟨Z2792,(R (R Z7421 u85 85) u119 119),Z2792,Z2792⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4906,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1034,(R Z6050 u85 85),Z1034,Z1034⟩,⟨Z1825,Z6943,Z1825,Z1825⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7550 u44 44) u108 108) u119 119),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z501,Z5206,Z501,Z501⟩,⟨(R u8 Z1215 8),(R Z6402 u85 85),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2353,(R (R Z7195 u44 44) u108 108),Z2353,Z2353⟩,⟨Z3268,(R (R (R Z7671 u44 44) u108 108) u119 119),Z3268,Z3268⟩⟩,⟨⟨Z685,Z5466,Z685,Z685⟩,⟨(R u27 Z1401 27),Z6725,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2642 u119 119),(R (R Z7346 u44 44) u108 108),(R Z2642 u119 119),(R Z2642 u119 119)⟩,⟨Z3445,(R (R Z7815 u104 104) u119 119),Z3445,Z3445⟩⟩,⟨⟨(R Z829 u72 72),Z5773,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1549,(R Z6827 u119 119),Z1549,Z1549⟩,⟨(R Z2832 u39 39),(R Z7442 u119 119),(R Z2832 u39 39),(R Z2832 u39 39)⟩,Z3741⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5038,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1098,Z6174,Z1098,Z1098⟩,⟨(R u37 Z1914 37),(R Z6967 u85 85),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R Z3103 u108 108),(R (R (R Z7581 u44 44) u85 85) u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u91 Z558 91),Z5329,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1252 u72 72),(R Z6474 u111 111),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2392,(R Z7236 u119 119),Z2392,Z2392⟩,⟨Z3284,(R (R Z7703 u99 99) u119 119),Z3284,Z3284⟩⟩,⟨⟨Z706,Z5546,Z706,Z706⟩,⟨Z1457,Z6761,Z1457,Z1457⟩,⟨Z2660,(R (R Z7375 u104 104) u119 119),Z2660,Z2660⟩,⟨Z3519,Z7837,Z3519,Z3519⟩⟩,⟨⟨Z913,Z5834,Z913,Z913⟩,⟨(R u91 Z1586 91),(R Z6857 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2875,(R (R (R Z7469 u44 44) u108 108) u111 111),Z2875,Z2875⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z970 91),Z5871,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1643,(R Z6881 u119 119),Z1643,Z1643⟩,⟨(R u121 Z2935 121),(R Z7498 u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u8 Z371 8),Z5120,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨Z1134,Z6282,Z1134,Z1134⟩,⟨(R (R Z2143 u34 34) u44 44),(R (R Z7007 u99 99) u119 119),(R (R Z2143 u34 34) u44 44),(R (R Z2143 u34 34) u44 44)⟩,⟨Z3194,(R (R (R Z7615 u44 44) u85 85) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z618,Z5379,Z618,Z618⟩,⟨Z1354,(R (R Z6610 u104 104) u111 111),Z1354,Z1354⟩,⟨Z2511,Z7279,Z2511,Z2511⟩,⟨Z3319,(R (R (R Z7776 u44 44) u99 99) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z749 u7 7),Z5656,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1507,(R Z6791 u119 119),Z1507,Z1507⟩,⟨(R u37 Z2703 37),Z7405,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3599⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4307,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1016,(R Z6012 u111 111),Z1016,Z1016⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6928,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u57 Z2953 57),(R (R Z7534 u99 99) u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z459,Z5178,Z459,Z459⟩,⟨Z1161,(R Z6350 u85 85),Z1161,Z1161⟩,⟨(R u37 Z2278 37),Z7031,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3221,(R Z7656 u99 99),Z3221,Z3221⟩⟩,⟨⟨Z673,Z5432,Z673,Z673⟩,⟨(R u91 Z1388 91),(R Z6694 u119 119),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u98 Z2577 98),(R (R Z7323 u85 85) u99 99),(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3394,(R (R (R (R Z7801 u44 44) u104 104) u108 108) u119 119),Z3394,Z3394⟩⟩,⟨⟨Z806,Z5736,Z806,Z806⟩,⟨Z1527,(R Z6812 u85 85),Z1527,Z1527⟩,⟨(R Z2801 u117 117),(R (R Z7427 u44 44) u108 108),(R Z2801 u117 117),(R Z2801 u117 117)⟩,Z3666⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4941,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1038,(R Z6066 u99 99),Z1038,Z1038⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),(R Z6950 u99 99),(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7558 u111 111),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z509,Z5273,Z509,Z509⟩,⟨Z1229,(R (R (R Z6424 u44 44) u85 85) u108 108),Z1229,Z1229⟩,⟨Z2368,(R Z7207 u104 104),Z2368,Z2368⟩,⟨Z3272,Z7675,Z3272,Z3272⟩⟩,⟨⟨Z689,Z5484,Z689,Z689⟩,⟨(R u91 Z1422 91),(R Z6729 u119 119),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2648,(R (R Z7362 u99 99) u104 104),Z2648,Z2648⟩,⟨Z3456,(R (R (R Z7821 u44 44) u108 108) u119 119),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z849 1),Z5779,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u27 Z1554 27),(R Z6834 u111 111),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2862,(R (R Z7456 u99 99) u111 111),Z2862,Z2862⟩,Z3746⟩⟩,⟨⟨⟨(R u8 Z261 8),Z5069,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1102,(R Z6198 u99 99),Z1102,Z1102⟩,⟨(R u8 Z2029 8),(R Z6973 u99 99),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u57 Z3117 57),(R (R (R Z7597 u85 85) u99 99) u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z586,Z5341,Z586,Z586⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6498 u99 99),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2406 u39 39),(R (R (R Z7258 u44 44) u99 99) u108 108),(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3299,(R (R Z7714 u44 44) u108 108),Z3299,Z3299⟩⟩,⟨⟨Z710,Z5587,Z710,Z710⟩,⟨Z1470,(R Z6766 u85 85),Z1470,Z1470⟩,⟨Z2665,(R (R Z7380 u44 44) u108 108),Z2665,Z2665⟩,⟨Z3525,(R Z7849 u119 119),Z3525,Z3525⟩⟩,⟨⟨Z921,Z5846,Z921,Z921⟩,⟨(R u91 Z1596 91),(R (R Z6861 u104 104) u119 119),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2879,(R Z7474 u111 111),Z2879,Z2879⟩,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3821,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z929,Z5851,Z929,Z929⟩,⟨Z1621,(R (R (R Z6867 u44 44) u108 108) u119 119),Z1621,Z1621⟩,⟨(R (R Z2908 u104 104) u119 119),(R Z7480 u111 111),(R (R Z2908 u104 104) u119 119),(R (R Z2908 u104 104) u119 119)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5082,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1107,Z6230,Z1107,Z1107⟩,⟨(R u57 Z2076 57),Z6978,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z3144 121),(R (R Z7602 u85 85) u99 99),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z593,Z5352,Z593,Z593⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6522,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2443,(R Z7266 u104 104),Z2443,Z2443⟩,⟨Z3305,Z7720,Z3305,Z3305⟩⟩,⟨⟨Z715,Z5604,Z715,Z715⟩,⟨(R Z1495 u85 85),(R (R Z6772 u44 44) u108 108),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2672,(R Z7386 u119 119),Z2672,Z2672⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,Z5966,Z989,Z989⟩,⟨Z1650,(R Z6908 u99 99),Z1650,Z1650⟩,⟨(R u121 Z2940 121),Z7506,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z406,Z5127,Z406,Z406⟩,⟨Z1139,Z6302,Z1139,Z1139⟩,⟨(R u98 Z2161 98),(R (R Z7016 u44 44) u108 108),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z3202,(R (R Z7623 u85 85) u111 111),Z3202,Z3202⟩⟩,⟨⟨Z640,Z5403,Z640,Z640⟩,⟨(R u27 Z1363 27),(R Z6626 u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2541,(R Z7290 u119 119),Z2541,Z2541⟩,⟨Z3327,(R (R Z7782 u99 99) u111 111),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z758 71),Z5691,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1512,(R (R Z6799 u44 44) u108 108),Z1512,Z1512⟩,⟨Z2753,(R Z7412 u85 85),Z2753,Z2753⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4455,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1026,(R Z6024 u119 119),Z1026,Z1026⟩,⟨Z1773,Z6934,Z1773,Z1773⟩,⟨(R u121 Z2976 121),(R (R Z7541 u104 104) u111 111),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z480,Z5187,Z480,Z480⟩,⟨(R u71 Z1182 71),(R Z6370 u104 104),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2299,(R Z7179 u99 99),Z2299,Z2299⟩,⟨(R Z3260 u111 111),(R (R Z7662 u104 104) u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z678,Z5450,Z678,Z678⟩,⟨(R u91 Z1393 91),Z6716,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u98 Z2584 98),(R Z7334 u99 99),(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3417,(R (R Z7806 u104 104) u119 119),Z3417,Z3417⟩⟩,⟨⟨Z816,Z5749,Z816,Z816⟩,⟨Z1540,(R Z6817 u85 85),Z1540,Z1540⟩,⟨Z2813,(R Z7432 u119 119),Z2813,Z2813⟩,Z3691⟩⟩,⟨⟨⟨Z187,Z4962,Z187,Z187⟩,⟨Z1065,(R Z6082 u111 111),Z1065,Z1065⟩,⟨(R u37 Z1883 37),(R Z6957 u119 119),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z3075 u44 44),(R (R Z7570 u85 85) u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u27 Z522 27),Z5313,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1238,(R Z6446 u85 85),Z1238,Z1238⟩,⟨(R Z2378 u109 109),(R (R (R Z7220 u44 44) u85 85) u108 108),(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨Z3277,Z7682,Z3277,Z3277⟩⟩,⟨⟨Z699,Z5503,Z699,Z699⟩,⟨(R u91 Z1427 91),Z6753,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2653,(R Z7367 u99 99),Z2653,Z2653⟩,⟨Z3491,(R (R (R Z7826 u44 44) u108 108) u111 111),Z3491,Z3491⟩⟩,⟨⟨Z894,Z5785,Z894,Z894⟩,⟨(R u27 Z1565 27),(R (R (R Z6849 u44 44) u99 99) u108 108),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2867,(R Z7462 u104 104),Z2867,Z2867⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z933,Z5857,Z933,Z933⟩,⟨Z1629,(R Z6872 u119 119),Z1629,Z1629⟩,⟨(R u57 Z2917 57),(R Z7486 u119 119),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u8 Z364 8),Z5089,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1111,Z6248,Z1111,Z1111⟩,⟨(R (R Z2112 u97 97) u109 109),(R Z6990 u119 119),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨Z3173,(R (R (R Z7607 u85 85) u104 104) u111 111),Z3173,Z3173⟩⟩,⟨⟨Z605,Z5362,Z605,Z605⟩,⟨Z1324,(R Z6578 u99 99),Z1324,Z1324⟩,⟨Z2450,(R (R Z7270 u104 104) u119 119),Z2450,Z2450⟩,⟨Z3311,(R (R (R (R Z7769 u44 44) u99 99) u104 104) u108 108),Z3311,Z3311⟩⟩,⟨⟨Z722,Z5633,Z722,Z722⟩,⟨Z1500,Z6776,Z1500,Z1500⟩,⟨Z2685,(R Z7395 u119 119),Z2685,Z2685⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1001,Z5982,Z1001,Z1001⟩,⟨Z1654,(R Z6915 u119 119),Z1654,Z1654⟩,⟨(R u121 Z2944 121),(R (R Z7515 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z434 65),Z5144,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1143 u85 85),(R Z6318 u104 104),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2170,(R (R (R Z7020 u44 44) u108 108) u119 119),Z2170,Z2170⟩,⟨Z3206,(R (R Z7630 u85 85) u119 119),Z3206,Z3206⟩⟩,⟨⟨(R Z665 u69 69),Z5409,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1380 91),(R (R Z6644 u44 44) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2556,Z7304,Z2556,Z2556⟩,⟨Z3372,(R (R Z7788 u99 99) u111 111),Z3372,Z3372⟩⟩,⟨⟨Z777,Z5710,Z777,Z777⟩,⟨Z1516,(R Z6804 u119 119),Z1516,Z1516⟩,⟨Z2777,(R Z7417 u85 85),Z2777,Z2777⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4667,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1031,Z6040,Z1031,Z1031⟩,⟨(R Z1788 u39 39),Z6940,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u121 Z2981 121),(R (R Z7546 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z492,Z5191,Z492,Z492⟩,⟨(R u8 Z1207 8),Z6390,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2345,Z7190,Z2345,Z2345⟩,⟨Z3265,(R (R (R Z7668 u44 44) u108 108) u111 111),Z3265,Z3265⟩⟩,⟨⟨Z682,Z5461,Z682,Z682⟩,⟨(R u27 Z1398 27),(R Z6722 u99 99),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2589,(R Z7338 u111 111),Z2589,Z2589⟩,⟨Z3437,(R Z7812 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R Z825 u72 72),Z5763,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1546,Z6823,Z1546,Z1546⟩,⟨(R Z2829 u39 39),(R Z7439 u111 111),(R Z2829 u39 39),(R Z2829 u39 39)⟩,Z3708⟩⟩,⟨⟨⟨Z191,Z5008,Z191,Z191⟩,⟨Z1095,(R Z6096 u119 119),Z1095,Z1095⟩,⟨(R u37 Z1908 37),(R (R Z6963 u85 85) u104 104),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z3100,(R Z7574 u85 85),Z3100,Z3100⟩⟩,⟨⟨(R u91 Z548 91),Z5323,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1248 u72 72),(R (R Z6465 u44 44) u108 108),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2385,(R (R Z7231 u44 44) u108 108),Z2385,Z2385⟩,⟨Z3281,(R Z7699 u99 99),Z3281,Z3281⟩⟩,⟨⟨Z703,Z5507,Z703,Z703⟩,⟨Z1447,Z6758,Z1447,Z1447⟩,⟨Z2657,(R (R Z7372 u104 104) u111 111),Z2657,Z2657⟩,⟨Z3508,(R Z7833 u111 111),Z3508,Z3508⟩⟩,⟨⟨Z908,Z5819,Z908,Z908⟩,⟨(R u91 Z1580 91),(R (R Z6854 u99 99) u119 119),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2872,(R (R Z7466 u104 104) u119 119),Z2872,Z2872⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z941 27),Z5865,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1635,(R Z6877 u111 111),Z1635,Z1635⟩,⟨(R u121 Z2932 121),(R (R (R Z7494 u44 44) u85 85) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u8 Z368 8),Z5100,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1115,(R (R Z6268 u44 44) u108 108),Z1115,Z1115⟩,⟨(R (R Z2138 u34 34) u44 44),(R (R Z7004 u99 99) u111 111),(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,⟨Z3186,(R (R (R Z7612 u44 44) u85 85) u108 108),Z3186,Z3186⟩⟩,⟨⟨(R Z614 u108 108),Z5372,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1331,(R (R (R Z6603 u44 44) u104 104) u108 108),Z1331,Z1331⟩,⟨(R (R (R Z2482 u104 104) u108 108) u111 111),(R (R Z7275 u44 44) u108 108),(R (R (R Z2482 u104 104) u108 108) u111 111),(R (R (R Z2482 u104 104) u108 108) u111 111)⟩,⟨Z3315,(R (R Z7773 u99 99) u104 104),Z3315,Z3315⟩⟩,⟨⟨Z728,Z5643,Z728,Z728⟩,⟨Z1504,(R Z6785 u104 104),Z1504,Z1504⟩,⟨Z2693,(R Z7402 u99 99),Z2693,Z2693⟩,Z3595⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4301,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1005,(R (R Z6002 u44 44) u108 108),Z1005,Z1005⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6924 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u57 Z2949 57),(R (R Z7531 u99 99) u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z447 65),Z5174,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1147,Z6326,Z1147,Z1147⟩,⟨(R (R Z2219 u108 108) u111 111),(R Z7027 u111 111),(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,⟨Z3210,(R (R (R Z7653 u44 44) u99 99) u108 108),Z3210,Z3210⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5416,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1384 91),(R Z6673 u111 111),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u98 Z2570 98),(R (R Z7313 u44 44) u108 108),(R u98 Z2570 98),(R u98 Z2570 98)⟩,⟨Z3378,(R (R (R (R Z7798 u44 44) u104 104) u108 108) u111 111),Z3378,Z3378⟩⟩,⟨⟨(R u8 Z794 8),Z5733,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1520,(R (R Z6809 u85 85) u99 99),Z1520,Z1520⟩,⟨Z2794,Z7423,Z2794,Z2794⟩,Z3661⟩⟩,⟨⟨⟨Z141,Z4908,Z141,Z141⟩,⟨Z1035,(R Z6052 u85 85),Z1035,Z1035⟩,⟨Z1828,(R Z6944 u119 119),Z1828,Z1828⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7552 u111 111),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z506,Z5217,Z506,Z506⟩,⟨(R u8 Z1218 8),(R Z6406 u85 85),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2354,Z7198,Z2354,Z2354⟩,⟨Z3269,(R (R Z7672 u44 44) u108 108),Z3269,Z3269⟩⟩,⟨⟨Z686,Z5468,Z686,Z686⟩,⟨(R u27 Z1403 27),(R Z6726 u111 111),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2645 u99 99) u119 119),Z7347,(R (R Z2645 u99 99) u119 119),(R (R Z2645 u99 99) u119 119)⟩,⟨Z3446,(R (R (R Z7818 u44 44) u108 108) u111 111),Z3446,Z3446⟩⟩,⟨⟨Z830,Z5774,Z830,Z830⟩,⟨Z1550,(R Z6830 u99 99),Z1550,Z1550⟩,⟨Z2859,(R (R Z7453 u99 99) u104 104),Z2859,Z2859⟩,Z3742⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5047,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1099,(R Z6182 u85 85),Z1099,Z1099⟩,⟨(R u37 Z1915 37),(R Z6968 u85 85),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u57 Z3106 57),(R Z7582 u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z560,Z5338,Z560,Z560⟩,⟨(R Z1253 u72 72),Z6478,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2394,(R (R Z7241 u44 44) u108 108),Z2394,Z2394⟩,⟨Z3290,(R (R (R Z7705 u44 44) u104 104) u108 108),Z3290,Z3290⟩⟩,⟨⟨Z707,Z5568,Z707,Z707⟩,⟨Z1461,(R Z6762 u119 119),Z1461,Z1461⟩,⟨Z2661,(R (R Z7377 u44 44) u108 108),Z2661,Z2661⟩,⟨Z3521,(R Z7840 u119 119),Z3521,Z3521⟩⟩,⟨⟨Z916,Z5839,Z916,Z916⟩,⟨(R u91 Z1590 91),(R (R Z6858 u104 104) u111 111),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2876,(R (R Z7470 u44 44) u108 108),Z2876,Z2876⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z971 91),Z5872,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1646,(R Z6883 u119 119),Z1646,Z1646⟩,⟨(R u121 Z2936 121),(R (R Z7499 u85 85) u119 119),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u8 Z372 8),Z5121,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1135,(R Z6286 u119 119),Z1135,Z1135⟩,⟨(R u98 Z2148 98),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z3198,(R (R (R (R Z7616 u44 44) u85 85) u108 108) u119 119),Z3198,Z3198⟩⟩,⟨⟨Z621,Z5399,Z621,Z621⟩,⟨Z1355,(R Z6614 u104 104),Z1355,Z1355⟩,⟨(R u121 Z2516 121),Z7280,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3321,(R (R (R (R Z7777 u44 44) u99 99) u108 108) u111 111),Z3321,Z3321⟩⟩,⟨⟨Z751,Z5659,Z751,Z751⟩,⟨Z1508,(R Z6793 u85 85),Z1508,Z1508⟩,⟨(R u37 Z2710 37),(R Z7406 u111 111),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4355,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1018,Z6014,Z1018,Z1018⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R Z6930 u119 119),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u57 Z2956 57),(R Z7535 u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z471,Z5180,Z471,Z471⟩,⟨Z1163,Z6354,Z1163,Z1163⟩,⟨(R u37 Z2285 37),(R Z7032 u119 119),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3233,(R Z7657 u99 99),Z3233,Z3233⟩⟩,⟨⟨Z674,Z5439,Z674,Z674⟩,⟨(R u91 Z1389 91),(R Z6696 u119 119),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u98 Z2579 98),(R (R Z7324 u85 85) u104 104),(R u98 Z2579 98),(R u98 Z2579 98)⟩,⟨Z3397,(R (R (R Z7802 u44 44) u104 104) u108 108),Z3397,Z3397⟩⟩,⟨⟨Z809,Z5737,Z809,Z809⟩,⟨Z1528,(R (R Z6813 u85 85) u111 111),Z1528,Z1528⟩,⟨(R (R Z2802 u102 102) u117 117),Z7428,(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,Z3668⟩⟩,⟨⟨⟨Z165,Z4947,Z165,Z165⟩,⟨Z1039,(R Z6070 u104 104),Z1039,Z1039⟩,⟨(R u37 Z1875 37),(R Z6951 u104 104),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7562 u119 119),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z510,Z5294,Z510,Z510⟩,⟨Z1231,(R Z6426 u85 85),Z1231,Z1231⟩,⟨Z2371,(R (R Z7208 u44 44) u108 108),Z2371,Z2371⟩,⟨Z3273,(R Z7676 u119 119),Z3273,Z3273⟩⟩,⟨⟨Z690,Z5490,Z690,Z690⟩,⟨(R u91 Z1423 91),Z6748,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2649,(R (R (R Z7363 u44 44) u99 99) u108 108),Z2649,Z2649⟩,⟨Z3460,(R (R Z7822 u44 44) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u65 Z859 65),Z5780,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1558 27),Z6835,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2863,(R Z7457 u99 99),Z2863,Z2863⟩,Z3747⟩⟩,⟨⟨⟨Z272,Z5073,Z272,Z272⟩,⟨Z1103,(R Z6202 u104 104),Z1103,Z1103⟩,⟨(R u8 Z2030 8),(R Z6974 u104 104),(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨(R u57 Z3118 57),(R (R (R (R Z7598 u44 44) u85 85) u99 99) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z588 u44 44),Z5345,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6506 u44 44) u108 108),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2435,(R Z7259 u99 99),Z2435,Z2435⟩,⟨Z3301,(R (R Z7715 u44 44) u108 108),Z3301,Z3301⟩⟩,⟨⟨Z711,Z5591,Z711,Z711⟩,⟨Z1472,Z6767,Z1472,Z1472⟩,⟨Z2666,(R (R (R Z7381 u44 44) u108 108) u119 119),Z2666,Z2666⟩,Z3536⟩,⟨⟨Z922,Z5847,Z922,Z922⟩,⟨(R u91 Z1597 91),(R (R Z6863 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2898,Z7475,Z2898,Z2898⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z930,Z5852,Z930,Z930⟩,⟨Z1622,(R (R Z6868 u44 44) u108 108),Z1622,Z1622⟩,⟨(R (R Z2909 u104 104) u119 119),(R (R Z7481 u111 111) u119 119),(R (R Z2909 u104 104) u119 119),(R (R Z2909 u104 104) u119 119)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z5083,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1108,Z6234,Z1108,Z1108⟩,⟨(R u121 Z2093 121),Z6979,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z3155 u109 109) u117 117),(R (R (R Z7603 u85 85) u99 99) u119 119),(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨Z596,Z5356,Z596,Z596⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6526 u119 119),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2444,(R (R Z7267 u104 104) u111 111),Z2444,Z2444⟩,⟨Z3307,(R Z7721 u119 119),Z3307,Z3307⟩⟩,⟨⟨Z716,Z5606,Z716,Z716⟩,⟨Z1496,Z6773,Z1496,Z1496⟩,⟨Z2676,(R Z7388 u111 111),Z2676,Z2676⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z992,Z5970,Z992,Z992⟩,⟨Z1651,(R (R Z6910 u44 44) u108 108),Z1651,Z1651⟩,⟨(R u121 Z2941 121),(R Z7507 u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z408 1),Z5132,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1140,Z6306,Z1140,Z1140⟩,⟨Z2162,(R (R (R Z7017 u44 44) u108 108) u111 111),Z2162,Z2162⟩,⟨Z3203,(R (R Z7624 u85 85) u111 111),Z3203,Z3203⟩⟩,⟨⟨Z642,Z5404,Z642,Z642⟩,⟨(R u27 Z1377 27),(R Z6628 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2548,(R Z7298 u99 99),Z2548,Z2548⟩,⟨Z3337,(R Z7783 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z761 71),Z5692,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1513,Z6800,Z1513,Z1513⟩,⟨Z2774,(R (R Z7414 u85 85) u99 99),Z2774,Z2774⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4467,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1027,Z6026,Z1027,Z1027⟩,⟨Z1785,(R Z6937 u99 99),Z1785,Z1785⟩,⟨(R u121 Z2978 121),(R Z7542 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z481,Z5188,Z481,Z481⟩,⟨(R (R Z1196 u85 85) u119 119),(R Z6371 u104 104),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2329,(R Z7180 u104 104),Z2329,Z2329⟩,⟨(R (R Z3262 u111 111) u119 119),(R Z7663 u104 104),(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩,⟨⟨Z679,Z5452,Z679,Z679⟩,⟨(R u27 Z1395 27),Z6717,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2585,(R Z7335 u104 104),Z2585,Z2585⟩,⟨Z3418,(R (R Z7808 u104 104) u111 111),Z3418,Z3418⟩⟩,⟨⟨Z819,Z5750,Z819,Z819⟩,⟨Z1541,(R Z6820 u99 99),Z1541,Z1541⟩,⟨Z2815,(R Z7435 u99 99),Z2815,Z2815⟩,Z3692⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4984,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1066,Z6086,Z1066,Z1066⟩,⟨(R u37 Z1885 37),Z6958,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z3076 u44 44),(R (R (R Z7571 u44 44) u85 85) u108 108),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u91 Z541 91),Z5314,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1240,Z6450,Z1240,Z1240⟩,⟨(R (R Z2379 u102 102) u109 109),(R Z7221 u85 85),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨Z3278,(R Z7683 u119 119),Z3278,Z3278⟩⟩,⟨⟨Z700,Z5504,Z700,Z700⟩,⟨(R u91 Z1428 91),(R Z6755 u99 99),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2654,(R (R Z7368 u99 99) u119 119),Z2654,Z2654⟩,⟨Z3493,(R (R Z7827 u44 44) u108 108),Z3493,Z3493⟩⟩,⟨⟨Z898,Z5792,Z898,Z898⟩,⟨(R u27 Z1566 27),(R Z6850 u99 99),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2868,(R (R Z7463 u104 104) u111 111),Z2868,Z2868⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z934,Z5859,Z934,Z934⟩,⟨Z1630,(R Z6874 u111 111),Z1630,Z1630⟩,⟨(R u57 Z2929 57),(R Z7489 u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u8 Z365 8),Z5090,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1112,Z6250,Z1112,Z1112⟩,⟨Z2117,(R (R Z7001 u99 99) u104 104),Z2117,Z2117⟩,⟨Z3174,(R (R Z7608 u85 85) u104 104),Z3174,Z3174⟩⟩,⟨⟨Z608,Z5369,Z608,Z608⟩,⟨Z1327,(R Z6590 u99 99),Z1327,Z1327⟩,⟨Z2455,(R (R Z7272 u44 44) u108 108),Z2455,Z2455⟩,⟨Z3312,(R (R Z7770 u99 99) u104 104),Z3312,Z3312⟩⟩,⟨⟨Z724,Z5634,Z724,Z724⟩,⟨Z1501,(R Z6777 u119 119),Z1501,Z1501⟩,⟨Z2686,(R Z7398 u85 85),Z2686,Z2686⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3890,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1002,Z5986,Z1002,Z1002⟩,⟨Z1656,Z6916,Z1656,Z1656⟩,⟨(R u121 Z2945 121),Z7516,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z437 65),Z5147,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1144 u85 85),(R Z6319 u104 104),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2188,(R (R Z7021 u44 44) u108 108),Z2188,Z2188⟩,⟨Z3207,(R (R Z7636 u44 44) u108 108),Z3207,Z3207⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5412,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1381 91),(R (R (R Z6648 u44 44) u108 108) u119 119),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2559,Z7308,Z2559,Z2559⟩,⟨Z3373,(R Z7791 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z783,Z5712,Z783,Z783⟩,⟨Z1517,Z6805,Z1517,Z1517⟩,⟨Z2778,(R (R Z7418 u85 85) u111 111),Z2778,Z2778⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4671,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1032,Z6042,Z1032,Z1032⟩,⟨Z1818,(R Z6941 u111 111),Z1818,Z1818⟩,⟨(R u121 Z2982 121),(R (R Z7548 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z497,Z5192,Z497,Z497⟩,⟨Z1208,(R Z6394 u119 119),Z1208,Z1208⟩,⟨Z2350,(R Z7193 u99 99),Z2350,Z2350⟩,⟨Z3266,(R (R Z7669 u44 44) u108 108),Z3266,Z3266⟩⟩,⟨⟨Z683,Z5462,Z683,Z683⟩,⟨(R u27 Z1399 27),(R Z6723 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2600,Z7339,Z2600,Z2600⟩,⟨Z3441,(R (R Z7813 u104 104) u119 119),Z3441,Z3441⟩⟩,⟨⟨(R Z827 u72 72),Z5764,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1547,(R Z6824 u111 111),Z1547,Z1547⟩,⟨(R Z2830 u39 39),Z7440,(R Z2830 u39 39),(R Z2830 u39 39)⟩,Z3710⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5017,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1096,Z6098,Z1096,Z1096⟩,⟨(R u37 Z1909 37),(R (R (R Z6964 u44 44) u85 85) u108 108),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R Z3101 u108 108),(R Z7575 u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u91 Z554 91),Z5326,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1249,(R (R Z6466 u44 44) u108 108),Z1249,Z1249⟩,⟨Z2388,Z7232,Z2388,Z2388⟩,⟨Z3282,(R (R Z7700 u99 99) u111 111),Z3282,Z3282⟩⟩,⟨⟨Z704,Z5508,Z704,Z704⟩,⟨Z1455,(R Z6759 u111 111),Z1455,Z1455⟩,⟨Z2658,(R Z7373 u104 104),Z2658,Z2658⟩,⟨Z3509,(R Z7834 u111 111),Z3509,Z3509⟩⟩,⟨⟨Z909,Z5828,Z909,Z909⟩,⟨(R u91 Z1584 91),(R Z6855 u99 99),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2873,(R Z7467 u104 104),Z2873,Z2873⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z964 91),Z5869,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1640,Z6878,Z1640,Z1640⟩,⟨(R u121 Z2933 121),(R (R Z7496 u85 85) u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u8 Z369 8),Z5115,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1132,Z6270,Z1132,Z1132⟩,⟨(R (R Z2139 u34 34) u44 44),(R Z7005 u99 99),(R (R Z2139 u34 34) u44 44),(R (R Z2139 u34 34) u44 44)⟩,⟨Z3192,(R (R (R (R Z7613 u44 44) u85 85) u108 108) u111 111),Z3192,Z3192⟩⟩,⟨⟨(R Z615 u108 108),Z5377,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1344,(R (R (R Z6604 u44 44) u104 104) u108 108),Z1344,Z1344⟩,⟨(R (R (R Z2483 u104 104) u108 108) u111 111),(R (R (R Z7276 u44 44) u108 108) u119 119),(R (R (R Z2483 u104 104) u108 108) u111 111),(R (R (R Z2483 u104 104) u108 108) u111 111)⟩,⟨Z3316,(R (R (R Z7774 u99 99) u104 104) u119 119),Z3316,Z3316⟩⟩,⟨⟨Z740,Z5648,Z740,Z740⟩,⟨Z1505,(R (R Z6786 u44 44) u108 108),Z1505,Z1505⟩,⟨Z2695,(R Z7403 u104 104),Z2695,Z2695⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4303,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1008,Z6006,Z1008,Z1008⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6925 u44 44) u108 108),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u57 Z2950 57),(R (R (R Z7532 u44 44) u99 99) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z450 65),Z5176,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1148,(R Z6330 u111 111),Z1148,Z1148⟩,⟨(R (R Z2220 u99 99) u108 108),(R Z7028 u111 111),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨Z3211,(R Z7654 u99 99),Z3211,Z3211⟩⟩,⟨⟨Z671,Z5417,Z671,Z671⟩,⟨(R u91 Z1385 91),(R Z6675 u111 111),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u98 Z2573 98),(R Z7315 u111 111),(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3380,(R (R (R Z7799 u44 44) u104 104) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u8 Z795 8),Z5734,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1521,(R (R Z6810 u85 85) u104 104),Z1521,Z1521⟩,⟨Z2797,(R Z7425 u99 99),Z2797,Z2797⟩,Z3663⟩⟩,⟨⟨⟨Z149,Z4917,Z149,Z149⟩,⟨Z1036,Z6054,Z1036,Z1036⟩,⟨Z1837,(R Z6946 u85 85),Z1837,Z1837⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7554,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z507,Z5218,Z507,Z507⟩,⟨Z1223,(R (R Z6414 u85 85) u99 99),Z1223,Z1223⟩,⟨Z2355,Z7199,Z2355,Z2355⟩,⟨Z3270,(R Z7673 u111 111),Z3270,Z3270⟩⟩,⟨⟨Z687,Z5469,Z687,Z687⟩,⟨(R u27 Z1404 27),Z6727,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2646 u99 99) u119 119),Z7349,(R (R Z2646 u99 99) u119 119),(R (R Z2646 u99 99) u119 119)⟩,⟨Z3447,(R (R Z7819 u44 44) u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z836 1),Z5775,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1551,(R (R Z6832 u44 44) u108 108),Z1551,Z1551⟩,⟨Z2860,(R (R (R Z7454 u44 44) u99 99) u108 108),Z2860,Z2860⟩,Z3743⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z5052,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1100,Z6186,Z1100,Z1100⟩,⟨(R u8 Z2026 8),(R (R Z6969 u85 85) u119 119),(R u8 Z2026 8),(R u8 Z2026 8)⟩,⟨(R u57 Z3111 57),(R Z7584 u85 85),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z565,Z5339,Z565,Z565⟩,⟨Z1254,Z6482,Z1254,Z1254⟩,⟨Z2401,(R Z7246 u119 119),Z2401,Z2401⟩,⟨Z3292,(R (R Z7712 u44 44) u108 108),Z3292,Z3292⟩⟩,⟨⟨Z708,Z5571,Z708,Z708⟩,⟨Z1467,Z6763,Z1467,Z1467⟩,⟨Z2662,(R (R (R Z7378 u44 44) u108 108) u111 111),Z2662,Z2662⟩,⟨Z3522,(R Z7843 u111 111),Z3522,Z3522⟩⟩,⟨⟨Z918,Z5842,Z918,Z918⟩,⟨(R u91 Z1591 91),(R Z6859 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2877,(R (R Z7471 u44 44) u108 108),Z2877,Z2877⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z977 91),Z5907,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1647,(R Z6904 u85 85),Z1647,Z1647⟩,⟨(R u121 Z2937 121),(R Z7503 u99 99),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u8 Z373 8),Z5123,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1136,Z6290,Z1136,Z1136⟩,⟨Z2150,(R Z7010 u104 104),Z2150,Z2150⟩,⟨Z3199,(R Z7619 u85 85),Z3199,Z3199⟩⟩,⟨⟨Z624,Z5400,Z624,Z624⟩,⟨Z1356,(R Z6616 u104 104),Z1356,Z1356⟩,⟨(R u121 Z2523 121),(R Z7281 u119 119),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3323,(R (R (R Z7778 u44 44) u99 99) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z752 71),Z5661,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1509,Z6795,Z1509,Z1509⟩,⟨(R u37 Z2712 37),Z7408,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3602⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4423,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1021,Z6016,Z1021,Z1021⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6931,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u121 Z2973 121),(R Z7536 u99 99),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z472,Z5181,Z472,Z472⟩,⟨(R Z1169 u7 7),Z6358,(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨(R u37 Z2291 37),Z7033,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3234,(R (R Z7658 u99 99) u119 119),Z3234,Z3234⟩⟩,⟨⟨Z675,Z5441,Z675,Z675⟩,⟨(R u91 Z1390 91),(R Z6710 u119 119),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2580,(R (R (R Z7325 u44 44) u85 85) u108 108),Z2580,Z2580⟩,⟨Z3412,(R (R Z7803 u104 104) u111 111),Z3412,Z3412⟩⟩,⟨⟨Z810,Z5743,Z810,Z810⟩,⟨Z1530,(R Z6814 u85 85),Z1530,Z1530⟩,⟨(R (R Z2803 u102 102) u117 117),(R Z7429 u111 111),(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,Z3670⟩⟩,⟨⟨⟨Z175,Z4949,Z175,Z175⟩,⟨Z1040,(R (R Z6074 u44 44) u108 108),Z1040,Z1040⟩,⟨(R u37 Z1876 37),(R (R Z6952 u44 44) u108 108),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7564 u119 119),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z511,Z5303,Z511,Z511⟩,⟨Z1232,(R Z6434 u85 85),Z1232,Z1232⟩,⟨Z2374,Z7209,Z2374,Z2374⟩,⟨Z3274,(R Z7678 u111 111),Z3274,Z3274⟩⟩,⟨⟨Z691,Z5491,Z691,Z691⟩,⟨(R u91 Z1424 91),Z6750,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2650,(R Z7364 u99 99),Z2650,Z2650⟩,⟨Z3465,(R (R (R Z7823 u44 44) u108 108) u111 111),Z3465,Z3465⟩⟩,⟨⟨(R u65 Z866 65),Z5782,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1559 27),Z6836,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2864,(R Z7458 u99 99),Z2864,Z2864⟩,Z3750⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5075,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1104,Z6210,Z1104,Z1104⟩,⟨(R u8 Z2031 8),(R (R Z6975 u44 44) u108 108),(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨(R u57 Z3124 57),(R (R Z7599 u85 85) u99 99),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R Z589 u44 44),Z5349,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6508 u44 44) u108 108),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2437,(R (R Z7260 u99 99) u111 111),Z2437,Z2437⟩,⟨Z3302,(R (R (R Z7716 u44 44) u108 108) u119 119),Z3302,Z3302⟩⟩,⟨⟨Z712,Z5594,Z712,Z712⟩,⟨Z1476,Z6768,Z1476,Z1476⟩,⟨Z2667,(R (R Z7382 u44 44) u108 108),Z2667,Z2667⟩,Z3538⟩,⟨⟨Z924,Z5848,Z924,Z924⟩,⟨(R u91 Z1598 91),(R (R (R Z6864 u44 44) u108 108) u111 111),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2900,Z7476,Z2900,Z2900⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3824,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z931,Z5853,Z931,Z931⟩,⟨Z1626,(R Z6869 u111 111),Z1626,Z1626⟩,⟨(R (R Z2910 u104 104) u119 119),Z7483,(R (R Z2910 u104 104) u119 119),(R (R Z2910 u104 104) u119 119)⟩⟩,⟨⟨(R u103 (R u71 Z346 71) 103),Z5085,(R u103 (R u71 Z346 71) 103),(R u103 (R u71 Z346 71) 103)⟩,⟨Z1109,Z6238,Z1109,Z1109⟩,⟨(R u121 Z2100 121),(R Z6980 u119 119),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3158,(R (R (R (R Z7605 u44 44) u85 85) u104 104) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z602,Z5360,Z602,Z602⟩,⟨Z1319,(R (R Z6570 u99 99) u104 104),Z1319,Z1319⟩,⟨Z2445,(R Z7268 u104 104),Z2445,Z2445⟩,⟨Z3308,(R Z7724 u111 111),Z3308,Z3308⟩⟩,⟨⟨Z717,Z5612,Z717,Z717⟩,⟨(R Z1498 u85 85),(R Z6774 u111 111),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2677,(R Z7389 u111 111),Z2677,Z2677⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z993,Z5974,Z993,Z993⟩,⟨Z1652,(R Z6912 u111 111),Z1652,Z1652⟩,⟨(R u121 Z2942 121),Z7509,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z411 1),Z5134,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1141,(R Z6314 u99 99),Z1141,Z1141⟩,⟨(R u98 Z2163 98),(R (R Z7018 u44 44) u108 108),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z3204,(R (R (R Z7625 u85 85) u111 111) u119 119),Z3204,Z3204⟩⟩,⟨⟨Z643,Z5405,Z643,Z643⟩,⟨(R u91 Z1378 91),(R (R (R Z6636 u44 44) u108 108) u111 111),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2552,(R Z7299 u104 104),Z2552,Z2552⟩,⟨Z3341,(R Z7784 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z764 71),Z5703,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1514,(R Z6801 u111 111),Z1514,Z1514⟩,⟨Z2775,(R (R Z7415 u85 85) u104 104),Z2775,Z2775⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4657,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1028,Z6034,Z1028,Z1028⟩,⟨(R Z1786 u39 39),(R Z6938 u104 104),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u121 Z2979 121),(R Z7543 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z484,Z5189,Z484,Z484⟩,⟨Z1201,(R (R Z6376 u44 44) u108 108),Z1201,Z1201⟩,⟨Z2330,(R (R Z7181 u44 44) u108 108),Z2330,Z2330⟩,⟨(R (R Z3263 u111 111) u119 119),(R (R Z7665 u104 104) u119 119),(R (R Z3263 u111 111) u119 119),(R (R Z3263 u111 111) u119 119)⟩⟩,⟨⟨Z680,Z5459,Z680,Z680⟩,⟨(R u27 Z1396 27),(R Z6718 u85 85),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u98 Z2586 98),(R (R Z7336 u44 44) u108 108),(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3433,(R (R Z7809 u104 104) u111 111),Z3433,Z3433⟩⟩,⟨⟨Z822,Z5751,Z822,Z822⟩,⟨Z1542,(R Z6821 u104 104),Z1542,Z1542⟩,⟨Z2824,(R (R Z7437 u44 44) u108 108),Z2824,Z2824⟩,Z3694⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4986,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1067,Z6090,Z1067,Z1067⟩,⟨(R (R u37 Z1888 37) u39 39),(R Z6959 u85 85),(R (R u37 Z1888 37) u39 39),(R (R u37 Z1888 37) u39 39)⟩,⟨(R Z3077 u44 44),(R Z7572 u85 85),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R u91 Z544 91),Z5315,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1242,(R Z6458 u99 99),Z1242,Z1242⟩,⟨(R (R Z2380 u102 102) u109 109),(R Z7223 u85 85),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨Z3279,(R Z7685 u119 119),Z3279,Z3279⟩⟩,⟨⟨Z701,Z5505,Z701,Z701⟩,⟨(R u91 Z1429 91),(R Z6756 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2655,(R (R (R Z7370 u44 44) u104 104) u108 108),Z2655,Z2655⟩,⟨Z3495,(R (R (R Z7828 u44 44) u108 108) u119 119),Z3495,Z3495⟩⟩,⟨⟨Z904,Z5798,Z904,Z904⟩,⟨(R u27 Z1571 27),(R Z6852 u99 99),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2869,(R Z7464 u104 104),Z2869,Z2869⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3841,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z935,Z5863,Z935,Z935⟩,⟨Z1631,(R Z6875 u111 111),Z1631,Z1631⟩,⟨(R u121 Z2930 121),(R (R Z7492 u85 85) u99 99),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u8 Z366 8),Z5091,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1113,(R Z6258 u99 99),Z1113,Z1113⟩,⟨Z2124,(R (R (R Z7002 u44 44) u99 99) u108 108),Z2124,Z2124⟩,⟨Z3178,(R (R Z7609 u85 85) u104 104),Z3178,Z3178⟩⟩,⟨⟨Z612,Z5370,Z612,Z612⟩,⟨Z1329,(R (R (R Z6601 u44 44) u104 104) u108 108),Z1329,Z1329⟩,⟨(R Z2458 u44 44),(R (R (R Z7273 u44 44) u108 108) u111 111),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3313,(R (R (R Z7771 u99 99) u104 104) u111 111),Z3313,Z3313⟩⟩,⟨⟨Z725,Z5636,Z725,Z725⟩,⟨Z1502,Z6778,Z1502,Z1502⟩,⟨Z2688,Z7399,Z2688,Z2688⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4269,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1003,(R Z5994 u99 99),Z1003,Z1003⟩,⟨Z1658,Z6920,Z1658,Z1658⟩,⟨(R u57 Z2947 57),Z7518,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z441 65),Z5152,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1145 u85 85),(R Z6320 u104 104),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2193 u44 44),Z7023,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3208,Z7637,Z3208,Z3208⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5414,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1382 91),Z6662,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2564 u34 34),(R Z7311 u99 99),(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3375,(R (R Z7794 u99 99) u119 119),Z3375,Z3375⟩⟩,⟨⟨(R u8 Z785 8),Z5713,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1518,(R Z6806 u85 85),Z1518,Z1518⟩,⟨Z2779,(R Z7420 u85 85),Z2779,Z2779⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4693,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1033,Z6046,Z1033,Z1033⟩,⟨Z1824,Z6942,Z1824,Z1824⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7549 u44 44) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z498,Z5195,Z498,Z498⟩,⟨(R u8 Z1209 8),Z6398,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2351,(R Z7194 u104 104),Z2351,Z2351⟩,⟨Z3267,(R (R Z7670 u44 44) u108 108),Z3267,Z3267⟩⟩,⟨⟨Z684,Z5463,Z684,Z684⟩,⟨(R u27 Z1400 27),(R (R Z6724 u44 44) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2641 u99 99) u119 119),Z7340,(R (R Z2641 u99 99) u119 119),(R (R Z2641 u99 99) u119 119)⟩,⟨Z3443,(R Z7814 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R Z828 u72 72),Z5770,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1548,Z6825,Z1548,Z1548⟩,⟨(R Z2831 u39 39),Z7441,(R Z2831 u39 39),(R Z2831 u39 39)⟩,Z3724⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5037,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1097,Z6170,Z1097,Z1097⟩,⟨(R u37 Z1913 37),(R (R Z6966 u85 85) u111 111),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z3102 u108 108),(R (R Z7579 u85 85) u99 99),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u91 Z557 91),Z5327,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1251 u72 72),Z6470,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2389,(R Z7233 u111 111),Z2389,Z2389⟩,⟨Z3283,(R Z7702 u99 99),Z3283,Z3283⟩⟩,⟨⟨Z705,Z5538,Z705,Z705⟩,⟨Z1456,Z6760,Z1456,Z1456⟩,⟨Z2659,(R Z7374 u104 104),Z2659,Z2659⟩,⟨Z3517,(R (R Z7835 u111 111) u119 119),Z3517,Z3517⟩⟩,⟨⟨Z910,Z5833,Z910,Z910⟩,⟨(R u91 Z1585 91),(R (R (R Z6856 u44 44) u104 104) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2874,(R (R Z7468 u44 44) u108 108),Z2874,Z2874⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z967 91),Z5870,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1642,(R Z6879 u119 119),Z1642,Z1642⟩,⟨(R u121 Z2934 121),(R Z7497 u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u8 Z370 8),Z5116,(R u8 Z370 8),(R u8 Z370 8)⟩,⟨Z1133,(R Z6276 u111 111),Z1133,Z1133⟩,⟨(R Z2140 u44 44),(R Z7006 u99 99),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z3193,(R (R (R Z7614 u44 44) u85 85) u108 108),Z3193,Z3193⟩⟩,⟨⟨(R Z617 u108 108),Z5378,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1350,(R Z6606 u104 104),Z1350,Z1350⟩,⟨(R (R (R Z2486 u104 104) u108 108) u111 111),(R (R Z7277 u44 44) u108 108),(R (R (R Z2486 u104 104) u108 108) u111 111),(R (R (R Z2486 u104 104) u108 108) u111 111)⟩,⟨Z3317,(R (R Z7775 u99 99) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z747,Z5649,Z747,Z747⟩,⟨Z1506,Z6790,Z1506,Z1506⟩,⟨Z2699,(R (R Z7404 u44 44) u108 108),Z2699,Z2699⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4305,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1011,(R Z6010 u111 111),Z1011,Z1011⟩,⟨(R u98 Z1752 98),(R Z6927 u111 111),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u57 Z2951 57),(R Z7533 u99 99),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z455,Z5177,Z455,Z455⟩,⟨Z1152,Z6338,Z1152,Z1152⟩,⟨(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R Z7029 u111 111) u119 119),(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111)⟩,⟨Z3219,(R (R Z7655 u99 99) u111 111),Z3219,Z3219⟩⟩,⟨⟨Z672,Z5431,Z672,Z672⟩,⟨(R u91 Z1387 91),Z6690,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2574,(R Z7318 u119 119),Z2574,Z2574⟩,⟨Z3392,(R (R (R Z7800 u44 44) u104 104) u108 108),Z3392,Z3392⟩⟩,⟨⟨Z804,Z5735,Z804,Z804⟩,⟨Z1526,(R (R (R Z6811 u44 44) u85 85) u108 108),Z1526,Z1526⟩,⟨(R (R Z2800 u102 102) u117 117),(R Z7426 u104 104),(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,Z3665⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4938,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1037,Z6058,Z1037,Z1037⟩,⟨(R u98 Z1860 98),Z6947,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7555 u119 119),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z508,Z5243,Z508,Z508⟩,⟨Z1228,(R (R Z6418 u85 85) u104 104),Z1228,Z1228⟩,⟨Z2367,(R Z7200 u119 119),Z2367,Z2367⟩,⟨Z3271,Z7674,Z3271,Z3271⟩⟩,⟨⟨Z688,Z5477,Z688,Z688⟩,⟨(R u91 Z1421 91),Z6728,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2647,(R Z7351 u119 119),Z2647,Z2647⟩,⟨Z3449,(R (R Z7820 u44 44) u108 108),Z3449,Z3449⟩⟩,⟨⟨(R u1 Z842 1),Z5776,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1552,Z6833,Z1552,Z1552⟩,⟨Z2861,(R Z7455 u99 99),Z2861,Z2861⟩,Z3745⟩⟩,⟨⟨⟨Z247,Z5053,Z247,Z247⟩,⟨Z1101,Z6190,Z1101,Z1101⟩,⟨(R u8 Z2027 8),(R Z6970 u85 85),(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨(R u57 Z3112 57),(R (R Z7586 u85 85) u119 119),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z576,Z5340,Z576,Z576⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6486 u119 119),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2403 u39 39),(R (R Z7257 u99 99) u104 104),(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨Z3298,(R (R (R Z7713 u44 44) u108 108) u111 111),Z3298,Z3298⟩⟩,⟨⟨Z709,Z5583,Z709,Z709⟩,⟨Z1469,Z6765,Z1469,Z1469⟩,⟨Z2664,(R (R Z7379 u44 44) u108 108),Z2664,Z2664⟩,⟨Z3524,(R (R Z7846 u111 111) u119 119),Z3524,Z3524⟩⟩,⟨⟨Z920,Z5843,Z920,Z920⟩,⟨(R u91 Z1592 91),(R Z6860 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2878,(R (R (R Z7472 u44 44) u108 108) u119 119),Z2878,Z2878⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3868,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u91 Z980 91),Z5954,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1648,Z6905,Z1648,Z1648⟩,⟨(R u121 Z2938 121),(R Z7504 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u8 (R Z374 u7 7) 8),Z5124,(R u8 (R Z374 u7 7) 8),(R u8 (R Z374 u7 7) 8)⟩,⟨Z1137,Z6294,Z1137,Z1137⟩,⟨(R u98 Z2152 98),(R Z7012 u104 104),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z3200,(R Z7620 u85 85),Z3200,Z3200⟩⟩,⟨⟨Z628,Z5401,Z628,Z628⟩,⟨Z1357,(R Z6618 u104 104),Z1357,Z1357⟩,⟨(R u121 Z2529 121),(R Z7283 u111 111),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3325,(R (R (R Z7779 u44 44) u99 99) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z753,Z5667,Z753,Z753⟩,⟨Z1510,(R Z6797 u99 99),Z1510,Z1510⟩,⟨(R u37 Z2714 37),(R Z7409 u119 119),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3613⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4443,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1022,Z6018,Z1022,Z1022⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6932,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u121 Z2974 121),(R (R (R Z7539 u44 44) u104 104) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z475,Z5183,Z475,Z475⟩,⟨(R Z1173 u7 7),(R Z6366 u99 99),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u37 Z2294 37),(R Z7034 u119 119),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3241,(R (R (R Z7660 u44 44) u104 104) u108 108),Z3241,Z3241⟩⟩,⟨⟨Z676,Z5442,Z676,Z676⟩,⟨(R u91 Z1391 91),Z6714,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u98 Z2581 98),(R Z7328 u85 85),(R u98 Z2581 98),(R u98 Z2581 98)⟩,⟨Z3413,(R Z7804 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z813,Z5747,Z813,Z813⟩,⟨Z1535,(R Z6815 u85 85),Z1535,Z1535⟩,⟨(R (R Z2804 u102 102) u117 117),Z7430,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,Z3689⟩⟩,⟨⟨⟨Z181,Z4951,Z181,Z181⟩,⟨Z1041,(R (R Z6076 u44 44) u108 108),Z1041,Z1041⟩,⟨(R u37 Z1877 37),(R Z6954 u111 111),(R u37 Z1877 37),(R u37 Z1877 37)⟩,⟨Z3052,(R Z7567 u85 85),Z3052,Z3052⟩⟩,⟨⟨Z512,Z5308,Z512,Z512⟩,⟨Z1234,(R Z6438 u85 85),Z1234,Z1234⟩,⟨(R (R Z2376 u102 102) u109 109),(R (R Z7218 u85 85) u99 99),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨Z3275,(R Z7679 u111 111),Z3275,Z3275⟩⟩,⟨⟨Z695,Z5493,Z695,Z695⟩,⟨(R u91 Z1425 91),(R Z6751 u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2651,(R (R Z7365 u99 99) u111 111),Z2651,Z2651⟩,⟨Z3488,(R (R (R Z7824 u44 44) u108 108) u111 111),Z3488,Z3488⟩⟩,⟨⟨(R Z878 u85 85),Z5783,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1560 27),(R Z6837 u119 119),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2865,(R (R Z7459 u99 99) u119 119),Z2865,Z2865⟩,Z3752⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5076,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1105,(R Z6216 u111 111),Z1105,Z1105⟩,⟨(R Z2032 u39 39),Z6976,(R Z2032 u39 39),(R Z2032 u39 39)⟩,⟨(R u121 Z3132 121),(R (R (R Z7600 u85 85) u99 99) u111 111),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z590 u44 44),Z5350,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6510,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2438,(R Z7261 u99 99),Z2438,Z2438⟩,⟨Z3303,(R (R Z7717 u44 44) u108 108),Z3303,Z3303⟩⟩,⟨⟨Z713,Z5596,Z713,Z713⟩,⟨Z1483,(R Z6770 u99 99),Z1483,Z1483⟩,⟨Z2668,Z7384,Z2668,Z2668⟩,Z3545⟩,⟨⟨Z925,Z5849,Z925,Z925⟩,⟨Z1606,(R (R Z6865 u44 44) u108 108),Z1606,Z1606⟩,⟨Z2903,(R Z7477 u119 119),Z2903,Z2903⟩,Z3818⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24361 ok24361)
