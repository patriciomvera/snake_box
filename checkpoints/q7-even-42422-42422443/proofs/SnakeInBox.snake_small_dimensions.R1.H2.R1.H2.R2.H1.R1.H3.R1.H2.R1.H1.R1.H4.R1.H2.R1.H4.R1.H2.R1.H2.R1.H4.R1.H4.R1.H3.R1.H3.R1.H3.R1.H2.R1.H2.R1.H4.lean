import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s39275 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162391) (lf 738678306127511584) (lf 90117)) (node (lf 88521357582479) (lf 6845808645) (lf 88521357582479) (lf 88521357582479)) (node (lf 8389107741) (lf 837768495193604148) (lf 8389107741) (lf 8389107741)) (node (lf 120960977551514) (lf 7674701295563557027852) (lf 120960977551514) (lf 120960977551514))) (node (node (lf 1646761) (lf 3342661) (lf 7969840206738331500580) (lf 1646761)) (node (lf 95668787273862) (lf 1135002771930857500) (lf 95668787273862) (lf 95668787273862)) (node (lf 11953832472922519257092) (lf 1008908577555529786) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6510288977) (lf 792711606051405838) (lf 6510288977) (lf 6510288977))) (node (node (lf 14026940559) (lf 3424627) (lf 8117423177522647384120) (lf 14026940559)) (node (lf 103915460010125) (lf 8264952079822667284510) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 1026943867054456918) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958091) (lf 7674701299961603538964) (lf 1958091) (lf 1958091))) (node (node (lf 85231410240267290920763402) (lf 1026915279751708679) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3959857203) (lf 927836087010312236) (lf 3959857203) (lf 3959857203)) (node (lf 132505178595533) (lf 7969660049559096819724) (lf 132505178595533) (lf 132505178595533)) (node (lf 811091) (lf 882787996645490710) (lf 811091) (lf 811091)))) (node (node (node (lf 1597573) (lf 3211553) (lf 8560081971703559094304) (lf 1597573)) (node (lf 6509830175) (lf 1026943869269082208) (lf 6509830175) (lf 6509830175)) (node (lf 4228341791) (lf 1080962875072053300) (lf 4228341791) (lf 4228341791)) (node (lf 139103322218715) (lf 990868890144440332) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 1155085) (lf 3211601) (lf 846767995719483430) (lf 1155085)) (node (lf 15637749927) (lf 1135009369000722460) (lf 15637749927) (lf 15637749927)) (node (lf 98530627489893313900199942) (lf 9298239979323086733370) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 8117504219226196017166) (lf 1876069) (lf 1876069))) (node (node (lf 83417800140907063963435012) (lf 3408255) (lf 8117459208518689669180) (lf 83417800140907063963435012)) (node (lf 91276186993368266130636814) (lf 927828390428917790) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306155323589) (lf 9298167939321234718810) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980517101) (lf 6936669408524805292054) (lf 16980517101) (lf 16980517101))) (node (node (lf 33537319477275) (lf 1135002772669693998) (lf 33537319477275) (lf 33537319477275)) (node (lf 103366442524820) (lf 1008900882987483180) (lf 103366442524820) (lf 103366442524820)) (node (lf 8855446076609906933904) (lf 6493947545257412608012) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2072701) (lf 7674566195271317061658) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1220741) (lf 3440941) (lf 8117423164328507850784) (lf 1220741)) (node (lf 11476967587) (lf 125353252077668) (lf 11476967587) (lf 11476967587)) (node (lf 12819316910) (lf 125351037157430) (lf 12819316910) (lf 12819316910)) (node (lf 69825498701903) (lf 6936651389728249266190) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 43432789811215) (lf 3490139) (lf 7305757426680649449520) (lf 43432789811215)) (node (lf 11745468587) (lf 131948912230428) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 1008918473562914892) (lf 7047028805) (lf 7047028805)) (node (lf 13208364209916567371846) (lf 7010456383720266088468) (lf 13208364209916567371846) (lf 13208364209916567371846))) (node (node (lf 83573018345606) (lf 8925921308) (lf 990896377935134782) (lf 83573018345606)) (node (lf 131403384938639) (lf 8855446048566051340318) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232238784583) (lf 1135030259856408672) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449927727) (lf 8560009908611962896406) (lf 7449927727) (lf 7449927727))) (node (node (lf 51131384569877) (lf 138547525812278) (lf 51131384569877) (lf 51131384569877)) (node (lf 12416622745) (lf 8855274920576303972398) (lf 12416622745) (lf 12416622745)) (node (lf 52232775720983) (lf 8117288045344570212364) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523751521) (lf 6936804518712649908250) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 598041) (lf 3309881) (lf 8560226086891635212320) (lf 598041)) (node (lf 6641602578041397330052) (lf 927828389891653660) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4094042145) (lf 1135032458745249846) (lf 4094042145) (lf 4094042145)) (node (lf 53332690051161) (lf 7010483402019495477262) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 7600842271574581174406) (lf 3506535) (lf 8117459201921619902512) (lf 7600842271574581174406)) (node (lf 90673421238059478307651620) (lf 8456552476) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302231115) (lf 9298140911126400680014) (lf 5302231115) (lf 5302231115)) (node (lf 16175145129) (lf 6936768486617095995412) (lf 16175145129) (lf 16175145129))) (node (node (lf 12416393367) (lf 131950455947292) (lf 990910671586295896) (lf 12416393367)) (node (lf 7583703057) (lf 6862999537914772619308) (lf 7583703057) (lf 7583703057)) (node (lf 1071971074416656526) (lf 6789041407241773760524) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507192074449) (lf 8117396137233185439766) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 52231030448159) (lf 1135019264605519877) (lf 52231030448159) (lf 52231030448159)) (node (lf 104466155389082) (lf 981880384734838830) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101272217) (lf 7674638245168773726220) (lf 15101272217) (lf 15101272217)) (node (lf 3260681) (lf 882790195668746266) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 90119) (lf 3293463) (lf 7969741125347505913888) (lf 90119)) (node (lf 105014032031895) (lf 8456421381) (lf 105014032031895) (lf 105014032031895)) (node (lf 68723570745373) (lf 981883680853770292) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725987057755) (lf 8117450174931155845132) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 1812045835) (lf 3260743) (lf 8117459195324550135844) (lf 1812045835)) (node (lf 3288670247) (lf 1026919677798285340) (lf 3288670247) (lf 3288670247)) (node (lf 13490495683) (lf 8265123232001670463546) (lf 13490495683) (lf 13490495683)) (node (lf 123709890961617) (lf 828740403070435342) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 11879587985) (lf 3449251) (lf 936849883871707192) (lf 11879587985)) (node (lf 6936768500368374268044) (lf 1008893184392478750) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344237589254090412032012) (lf 123153758814294) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 8117450179329202356244) (lf 1941613) (lf 1941613))) (node (node (lf 102815008776331) (lf 1080958476085460999) (lf 102815008776331) (lf 102815008776331)) (node (lf 33538930286629) (lf 1008900880974135340) (lf 33538930286629) (lf 33538930286629)) (node (lf 132506252353743) (lf 5903633720499123699724) (lf 132506252353743) (lf 132506252353743)) (node (lf 8389566565) (lf 936831192174034966) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1335435) (lf 3227941) (lf 8117396142730743578656) (lf 1335435)) (node (lf 87046200935750735069642768) (lf 1080987064931844192) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8523341879) (lf 102263037575222) (lf 8523341879) (lf 8523341879)) (node (lf 15101305037) (lf 6124985643284297842702) (lf 15101305037) (lf 15101305037))) (node (node (lf 80999653353768227677749252) (lf 3424599) (lf 855775194974240806) (lf 80999653353768227677749252)) (node (lf 12416589993) (lf 1008918473160097820) (lf 12416589993) (lf 12416589993)) (node (lf 927851487757353094) (lf 8043708269816829296716) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 107598382910851810972958756) (lf 1044913185855619086) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 10268876947) (lf 3539327) (lf 8560226102284798001212) (lf 10268876947)) (node (lf 97318524510375) (lf 927828393113272350) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323533) (lf 1135026961187127386) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676941) (lf 6051252714582900473878) (lf 15906676941) (lf 15906676941))) (node (node (lf 51129237069845) (lf 837768495663366196) (lf 51129237069845) (lf 51129237069845)) (node (lf 34638441930791) (lf 94566456541228) (lf 34638441930791) (lf 34638441930791)) (node (lf 6107586579) (lf 7674539165976971395084) (lf 6107586579) (lf 6107586579)) (node (lf 114852565098911132447113276) (lf 6936714446720102334490) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 188423) (lf 3408175) (lf 7674728328156437577760) (lf 188423)) (node (lf 29140078370853) (lf 9060728934) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228358201) (lf 1008926169741606966) (lf 4228358201) (lf 4228358201)) (node (lf 69825364451415) (lf 8117243010447808053262) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 81605370651179753903570950) (lf 3342687) (lf 846773493277622320) (lf 81605370651179753903570950)) (node (lf 11745452195) (lf 1080983764853276700) (lf 11745452195) (lf 11745452195)) (node (lf 13490512069) (lf 9298185946023162839116) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243941) (lf 6493974571253223391252) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1677910037) (lf 112155286536197) (lf 8560226106682844512324) (lf 1677910037)) (node (lf 8781442908838841073806) (lf 1026907584915603486) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929465414) (lf 1135032458879664228) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194319) (lf 6936723451720333836310) (lf 16175194319) (lf 16175194319))) (node (node (lf 85837127663780156267462668) (lf 1008908580038639674) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178124558541550665754) (lf 8265060175009817395246) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12617996333166656897094) (lf 7969732107153134878732) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1024113) (lf 7231970438291049119770) (lf 1024113) (lf 1024113)))) (node (node (node (lf 1253511) (lf 3473723) (lf 8560280130087163756576) (lf 1253511)) (node (lf 8412526040113757855876) (lf 1080950779503951900) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 466993) (lf 1135039055815114806) (lf 466993) (lf 466993)) (node (lf 53332690018385) (lf 8117288046444081840142) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 2214731791) (lf 3309929) (lf 936845485825196080) (lf 2214731791)) (node (lf 97318390292645) (lf 6641602572536254922782) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980291) (lf 1008919574685155406) (lf 13758980291) (lf 13758980291)) (node (lf 893003) (lf 792714904586289172) (lf 893003) (lf 893003))) (node (node (lf 14563877013) (lf 8926511132) (lf 14563877013) (lf 14563877013)) (node (lf 132503030849709) (lf 1008900880973873196) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750412365) (lf 7969633027961332547596) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057856689) (lf 7305757412386998288406) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 34636696870927) (lf 112159246762060) (lf 34636696870927) (lf 34636696870927)) (node (lf 4094124061) (lf 1008901982499110958) (lf 4094124061) (lf 4094124061)) (node (lf 15101272217) (lf 8560081960708442816524) (lf 15101272217) (lf 15101272217)) (node (lf 3244301) (lf 8117504225823265783834) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548875) (lf 3375389) (lf 6789194540624220913696) (lf 548875)) (node (lf 720663361889681550) (lf 1008926172224684122) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 139100905971885) (lf 8265123228703135580212) (lf 139100905971885) (lf 139100905971885)) (node (lf 68725718605853) (lf 891789698342109196) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 11476770955) (lf 3457357) (lf 8117360117232259432486) (lf 11476770955)) (node (lf 3825541157) (lf 102258474139676) (lf 3825541157) (lf 3825541157)) (node (lf 13758963909) (lf 1008908577958264890) (lf 13758963909) (lf 13758963909)) (node (lf 123709823844560) (lf 846754801579950094) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1543675923) (lf 3391869) (lf 7231979464182001549372) (lf 1543675923)) (node (lf 8707709974640019669132) (lf 86869874753566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114897932) (lf 138546787434582) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194605) (lf 8117504222524730900500) (lf 7584194605) (lf 7584194605))) (node (node (lf 120409073868939) (lf 94566926499884) (lf 120409073868939) (lf 120409073868939)) (node (lf 64324987297813) (lf 8265123224305089069100) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353741) (lf 6936651388628737638412) (lf 132506252353741) (lf 132506252353741)) (node (lf 1908921) (lf 8560280124589605617686) (lf 1908921) (lf 1908921)))) (node (node (node (lf 1597603) (lf 3162407) (lf 7674692299359418548256) (lf 1597603)) (node (lf 1008894837821472912) (lf 123154228822112) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 34638576148527) (lf 1080976068271767606) (lf 34638576148527) (lf 34638576148527)) (node (lf 1135030266232520908) (lf 7010429358823966933006) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 112711552835723) (lf 3227993) (lf 990883183795601446) (lf 112711552835723)) (node (lf 1400875) (lf 113255469662236) (lf 1400875) (lf 1400875)) (node (lf 113263053914246) (lf 1080976068271849548) (lf 113263053914246) (lf 113263053914246)) (node (lf 128108474179749) (lf 7674521155976508391444) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1237015) (lf 86870478536732) (lf 1044938474623057980) (lf 1237015)) (node (lf 97318524477583) (lf 1134993975838162974) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629901) (lf 1135026961321525338) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906480301) (lf 6936696430122569564182) (lf 15906480301) (lf 15906480301))) (node (node (lf 18143888187405) (lf 98962892029957) (lf 18143888187405) (lf 18143888187405)) (node (lf 11437260579666835947558) (lf 810743598894448686) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 14832672917) (lf 6051252709085342334988) (lf 14832672917) (lf 14832672917)) (node (lf 16980345020) (lf 8117315074638915878938) (lf 16980345020) (lf 16980345020)))) (node (node (node (lf 1237127) (lf 3391797) (lf 8560172043696106668064) (lf 1237127)) (node (lf 88255274414891845003001860) (lf 131950321844336) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228325409) (lf 119855223881782) (lf 4228325409) (lf 4228325409)) (node (lf 69825364451359) (lf 6125012664882062114830) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 96217938927759) (lf 3424613) (lf 7969849220534656024624) (lf 96217938927759)) (node (lf 12550758539) (lf 123152148201500) (lf 12550758539) (lf 12550758539)) (node (lf 14027399365) (lf 9298239989218691383372) (lf 14027399365) (lf 14027399365)) (node (lf 108807456308923179341512744) (lf 7674566191972782178324) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2214797333) (lf 123154228576284) (lf 8117540278809540624454) (lf 2214797333)) (node (lf 1450033) (lf 1134993975972691998) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 1135039055949430896) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 6936768487716607623190) (lf 1974385) (lf 1974385))) (node (node (lf 18144022454287) (lf 1008918475643289676) (lf 18144022454287) (lf 18144022454287)) (node (lf 105016045559979) (lf 927837189206294574) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332287348809) (lf 7010510422517748121612) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260675) (lf 846761398649716762) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1253509) (lf 3408193) (lf 7969786163542802956324) (lf 1253509)) (node (lf 30239724199971) (lf 837764092583575580) (lf 30239724199971) (lf 30239724199971)) (node (lf 1597507) (lf 8855355991966666555450) (lf 1597507) (lf 1597507)) (node (lf 53332689952801) (lf 8117315068041846112270) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 3288473613) (lf 3441003) (lf 1044931877553291312) (lf 3288473613)) (node (lf 95119232770189) (lf 774706003098042398) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698537163) (lf 9298239990318203011150) (lf 14698537163) (lf 14698537163)) (node (lf 909355) (lf 7674674278363839266836) (lf 909355) (lf 909355))) (node (node (lf 7969822190145161576596) (lf 1080950781048127518) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 132503030833297) (lf 8264979109117012951084) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192783) (lf 5682263784414951669772) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367919587504) (lf 846759199626461206) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 52228882882575) (lf 1135020364117164037) (lf 52228882882575) (lf 52228882882575)) (node (lf 33539064438813) (lf 1080959576537169966) (lf 33539064438813) (lf 33539064438813)) (node (lf 104576584825608357357961242) (lf 8117396131735627300876) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244303) (lf 972862188216320026) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 7674638256163890004000) (lf 77978150488493595035746308)) (node (lf 855771350710796430) (lf 1135026961925505114) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 138551150149804) (lf 1008905281033994292) (lf 138551150149804) (lf 138551150149804)) (node (lf 68725718491165) (lf 8560226075896518934540) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 13624270987) (lf 3408207) (lf 7010609516003201613862) (lf 13624270987)) (node (lf 7046897705) (lf 138546787041308) (lf 7046897705) (lf 7046897705)) (node (lf 8412634141899923931268) (lf 1026922978078392378) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709555343520) (lf 8117423154432903200782) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 10403094675) (lf 3506557) (lf 8117450201319434911804) (lf 10403094675)) (node (lf 26941189316623) (lf 837756400565698590) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793849541) (lf 138546921832534) (lf 121509793849541) (lf 121509793849541)) (node (lf 8389501005) (lf 972858889681436692) (lf 8389501005) (lf 8389501005))) (node (node (lf 981886983952621706) (lf 1008901982968873006) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 103916265447573) (lf 8412724198492798189612) (lf 103916265447573) (lf 103916265447573)) (node (lf 8855446076609906966728) (lf 7969669056758351577100) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1024123) (lf 6789122479731647971354) (lf 1024123) (lf 1024123)))) (node (node (node (lf 172037) (lf 3309863) (lf 7231979448788838760480) (lf 172037)) (node (lf 123156108083344) (lf 1080989262411497477) (lf 123156108083344) (lf 123156108083344)) (node (lf 69823216705567) (lf 1080977167783411766) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690034719) (lf 5682272792713718054926) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 7527046280383705464964) (lf 3359067) (lf 828759094768107568) (lf 7527046280383705464964)) (node (lf 3959808043) (lf 1135020364117164060) (lf 3959808043) (lf 3959808043)) (node (lf 5973286983) (lf 8855419052257054507084) (lf 5973286983) (lf 5973286983)) (node (lf 1062977070777794724) (lf 5903651739295679725588) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 84023517546404981246148614) (lf 95666571690012) (lf 891817186132803646) (lf 84023517546404981246148614)) (node (lf 131403519221903) (lf 9298140884738121613342) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132620) (lf 1135030259722010720) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211023) (lf 7674566193072293806102) (lf 7584211023) (lf 7584211023))) (node (node (lf 51129505521677) (lf 123154228576310) (lf 51129505521677) (lf 51129505521677)) (node (lf 1515577) (lf 1135002771930923054) (lf 1515577) (lf 1515577)) (node (lf 14765555860) (lf 7010483400919983849484) (lf 14765555860) (lf 14765555860)) (node (lf 14093884496544365527102) (lf 7674638252865355120666) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 598021) (lf 3408183) (lf 8560181050895361425440) (lf 598021)) (node (lf 125905692565667) (lf 138547391611004) (lf 125905692565667) (lf 125905692565667)) (node (lf 516129) (lf 1135030259721961526) (lf 516129) (lf 516129)) (node (lf 69825364353055) (lf 693632414249074702) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 113811198828687) (lf 3359079) (lf 7674728336952530599984) (lf 113811198828687)) (node (lf 26941055082509) (lf 1080989262411497500) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638077641) (lf 1008919572671807566) (lf 15638077641) (lf 15638077641)) (node (lf 132506789388489) (lf 7010501419716539875348) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5972959257) (lf 8926314524) (lf 8117540284307098763344) (lf 5972959257)) (node (lf 62125695688721) (lf 8264925065921484406828) (lf 62125695688721) (lf 62125695688721)) (node (lf 131405532684431) (lf 5534662810227242549260) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584161841) (lf 8117360108436166410262) (lf 7584161841) (lf 7584161841))) (node (node (lf 34636831121431) (lf 112157031759877) (lf 34636831121431) (lf 34636831121431)) (node (lf 104466222637226) (lf 95665968037934) (lf 104466222637226) (lf 104466222637226)) (node (lf 1549287205854838808) (lf 6789194529629104635916) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3383707) (lf 7969849208440028119066) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1384593) (lf 3195205) (lf 7674674287159932289060) (lf 1384593)) (node (lf 88859811120685952419553286) (lf 1135001672419213340) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13624713411) (lf 8855364999165921312826) (lf 13624713411) (lf 13624713411)) (node (lf 53332555800609) (lf 7305703364793423233038) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 5436219409) (lf 3441009) (lf 8117414170323392626744) (lf 5436219409)) (node (lf 130304007577765) (lf 9297933719155262193694) (lf 130304007577765) (lf 130304007577765)) (node (lf 8043708269824413548682) (lf 1026940568519524438) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288176133264657432618) (lf 7674692292762348781588) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 50029725442059) (lf 86870479323166) (lf 50029725442059) (lf 50029725442059)) (node (lf 1080961229026328720) (lf 8265060173910305767468) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 101553310987325458780586000) (lf 6789068428839538032652) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1085497268139327664) (lf 7969849206241004863510) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 86441664369572614550798358) (lf 113258758389838) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4094074909) (lf 98964502659124) (lf 4094074909) (lf 4094074909)) (node (lf 121510733373595) (lf 7969840193544191967244) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195157) (lf 6493992592248802672672) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155653) (lf 3211543) (lf 8560027928508030550048) (lf 155653)) (node (lf 105014166282391) (lf 138546787303429) (lf 105014166282391) (lf 105014166282391)) (node (lf 33538661785629) (lf 918833288486420532) (lf 33538661785629) (lf 33538661785629)) (node (lf 14698496154) (lf 7969849200743446724620) (lf 14698496154) (lf 14698496154))) (node (node (lf 7379454317793767374980) (lf 3162439) (lf 846766896207855652) (lf 7379454317793767374980)) (node (lf 95668720124038) (lf 95665967710236) (lf 95668720124038) (lf 95668720124038)) (node (lf 97926681079912863791333380) (lf 1080966172667199546) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332287299617) (lf 6936804512115580141582) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 10805715085) (lf 3506547) (lf 855785090578890808) (lf 10805715085)) (node (lf 130304812884133) (lf 8855247890182446678046) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132727140365) (lf 123152148201558) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958059) (lf 7969849205141493235732) (lf 1958059) (lf 1958059))) (node (node (lf 85232590831888008332066826) (lf 94564845453317) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3959873587) (lf 9298086849239174463532) (lf 3959873587) (lf 3959873587)) (node (lf 114912858316945) (lf 8117234002149041668108) (lf 114912858316945) (lf 114912858316945)) (node (lf 811059) (lf 8117459187627968741398) (lf 811059) (lf 811059)))) (node (node (node (lf 1138823) (lf 3244321) (lf 6936804522011184791584) (lf 1138823)) (node (lf 2214830105) (lf 123152148201477) (lf 2214830105) (lf 2214830105)) (node (lf 8523341883) (lf 1135006070600597556) (lf 8523341883) (lf 8523341883)) (node (lf 14832853197) (lf 8560280119092047478796) (lf 14832853197) (lf 14832853197))) (node (node (lf 24740957921293) (lf 3244369) (lf 7674701309857208188966) (lf 24740957921293)) (node (lf 11879653541) (lf 102263037575196) (lf 11879653541) (lf 11879653541)) (node (lf 98531217785703672605851654) (lf 1080966173606936634) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 936826794127523854) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10182728842672787832836) (lf 3441023) (lf 891816086621175868) (lf 10182728842672787832836)) (node (lf 91277957943850287122169894) (lf 8043708244528061857822) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724033677) (lf 1008926171754922074) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177933) (lf 7010456384819777716246) (lf 16175177933) (lf 16175177933))) (node (node (lf 51129505521691) (lf 95665967710213) (lf 51129505521691) (lf 51129505521691)) (node (lf 101167217803412) (lf 8855464070661142249516) (lf 101167217803412) (lf 101167217803412)) (node (lf 8855446076609772716176) (lf 6789095450437302304780) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8389566557) (lf 7969714100451206758426) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1351813) (lf 3457325) (lf 855771896439357472) (lf 1351813)) (node (lf 11476983971) (lf 131948912361477) (lf 11476983971) (lf 11476983971)) (node (lf 12819316894) (lf 131948912230454) (lf 12819316894) (lf 12819316894)) (node (lf 53332689936415) (lf 7010438366023221690382) (lf 53332689936415) (lf 53332689936415))) (node (node (lf 43433863553039) (lf 3539291) (lf 7674692308155511570480) (lf 43433863553039)) (node (lf 11611234467) (lf 138546787303452) (lf 11611234467) (lf 11611234467)) (node (lf 5973352521) (lf 8855446073854818779212) (lf 5973352521) (lf 5973352521)) (node (lf 13208364209916567371814) (lf 7674539170375017906196) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 86871620378758) (lf 9060139036) (lf 1044939574134685758) (lf 86871620378758)) (node (lf 131404458745999) (lf 9298167906335885885470) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535523106831) (lf 125352782119012) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735119) (lf 6936714444521079078934) (lf 8523735119) (lf 8523735119))) (node (node (lf 51131384569869) (lf 8456159237) (lf 51131384569869) (lf 51131384569869)) (node (lf 101716906541208) (lf 9297996778346138517550) (lf 101716906541208) (lf 101716906541208)) (node (lf 48934106488855) (lf 720652912501719052) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040497) (lf 8117396139432208695322) (lf 1040497) (lf 1040497)))) (node (node (node (lf 598057) (lf 3359035) (lf 8117540257918819696672) (lf 598057)) (node (lf 8412490009117514285188) (lf 86867190202396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 499761) (lf 125352782102582) (lf 499761) (lf 499761)) (node (lf 53332690051153) (lf 7305631307199385174030) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 7600842271574514024582) (lf 3539303) (lf 891809489551409200) (lf 7600842271574514024582)) (node (lf 90673421238059478307651596) (lf 1135039055815114780) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107537483) (lf 981897976920883278) (lf 6107537483) (lf 6107537483)) (node (lf 1080992018976014504) (lf 7010555462912068419604) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 14563877015) (lf 138546786828293) (lf 1044956066809102428) (lf 14563877015)) (node (lf 91882494582086001678942224) (lf 9297969755648862617644) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1071971074416623758) (lf 6936615359831718608908) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507192074417) (lf 828744801116946454) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 17044242358287) (lf 1135019265344110668) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548349) (lf 1008901980888498222) (lf 1548349) (lf 1548349)) (node (lf 1777865) (lf 7969786150348663422988) (lf 1777865) (lf 1777865)) (node (lf 3293449) (lf 8117459189826991996954) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548871) (lf 3326231) (lf 8117315077937450762272) (lf 548871)) (node (lf 105014032031887) (lf 8926511190) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916399665325) (lf 1008905279020646452) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332555816989) (lf 882782499087351820) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 1812062219) (lf 3342663) (lf 990882084283973668) (lf 1812062219)) (node (lf 3825541159) (lf 1080962874132037660) (lf 3825541159) (lf 3825541159)) (node (lf 13758931139) (lf 8855419042361449857082) (lf 13758931139) (lf 13758931139)) (node (lf 123709890961569) (lf 7010609502809062080526) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 14027071633) (lf 3187075) (lf 972878680890736696) (lf 14027071633)) (node (lf 8707709976289488486564) (lf 1026907583170396190) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827885064449117683724) (lf 1135032458745249878) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584194661) (lf 882786897133862932) (lf 7584194661) (lf 7584194661))) (node (node (lf 120407194820747) (lf 1135001672419213317) (lf 120407194820747) (lf 120407194820747)) (node (lf 33538930286613) (lf 1080958476085805100) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709085573265) (lf 6051207673089068548108) (lf 123709085573265) (lf 123709085573265)) (node (lf 8389566517) (lf 8117540252421261557782) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1597579) (lf 3260709) (lf 828750298675085344) (lf 1597579)) (node (lf 123705863954585) (lf 1135030260326170720) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228243487) (lf 927853678659469366) (lf 4228243487) (lf 4228243487)) (node (lf 16980386013) (lf 6493920524759159963662) (lf 16980386013) (lf 16980386013))) (node (node (lf 81000833945388945089052676) (lf 3490135) (lf 8117504232420335550502) (lf 81000833945388945089052676)) (node (lf 15637815465) (lf 1080976068271767580) (lf 15637815465) (lf 15637815465)) (node (lf 927851487757353094) (lf 9298086866831360507980) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 107598678076771388835266596) (lf 5903633724897170210836) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 12147925139) (lf 125353251864583) (lf 8117540273311982485564) (lf 12147925139)) (node (lf 105015240155307) (lf 981871586225864734) (lf 105015240155307) (lf 105015240155307)) (node (lf 130306960629957) (lf 119855223980122) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676909) (lf 6125039690877872898070) (lf 15906676909) (lf 15906676909))) (node (node (lf 33537051025421) (lf 981883683739484212) (lf 33537051025421) (lf 33537051025421)) (node (lf 34638441930775) (lf 9298239971626505338924) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832836805) (lf 7969687071156861091852) (lf 14832836805) (lf 14832836805)) (node (lf 139104127525053) (lf 8117306067439661121562) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 319495) (lf 3440943) (lf 7969876233336327274528) (lf 319495)) (node (lf 55528894341157) (lf 1135039055815114757) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228358193) (lf 1026940568519524406) (lf 4228358193) (lf 4228358193)) (node (lf 52232909938719) (lf 675618015739559950) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 81605370723237347941498886) (lf 3514795) (lf 8560136023695180660784) (lf 81605370723237347941498886)) (node (lf 12550791339) (lf 1135026961187029020) (lf 12550791339) (lf 12550791339)) (node (lf 14027399367) (lf 1026932873683042380) (lf 14027399367) (lf 14027399367)) (node (lf 57731273498665) (lf 6789122476433113088020) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 2214797335) (lf 112159246352412) (lf 990899676470018116) (lf 2214797335)) (node (lf 8781505959783715651726) (lf 86869875146782) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929465358) (lf 1135039055815114854) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194287) (lf 7305658333195195957270) (lf 16175194287) (lf 16175194287))) (node (node (lf 85837127663781805736230924) (lf 1135009369739460666) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 94905178124558541550600218) (lf 9298077843139431333934) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12617996333166656798742) (lf 8117306059743079727116) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 1024097) (lf 7674692296060883664922) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1384583) (lf 3506491) (lf 1044923081460269088) (lf 1384583)) (node (lf 1368103) (lf 1134993975837704220) (lf 1368103) (lf 1368103)) (node (lf 466977) (lf 131949851967542) (lf 466977) (lf 466977)) (node (lf 6510338137) (lf 720654012013346830) (lf 6510338137) (lf 6510338137))) (node (node (lf 3288473615) (lf 3342697) (lf 8117540266714912718896) (lf 3288473615)) (node (lf 103915728511147) (lf 774706000950558750) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698520779) (lf 1026933973194670158) (lf 14698520779) (lf 14698520779)) (node (lf 892971) (lf 8560081965106489327636) (lf 892971) (lf 892971))) (node (node (lf 12416458905) (lf 9060728860) (lf 12416458905) (lf 12416458905)) (node (lf 132503030849705) (lf 1135001672419295276) (lf 132503030849705) (lf 132503030849705)) (node (lf 62127843434573) (lf 8117206980551277395980) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057660081) (lf 7674692293861860409366) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 52228882915343) (lf 113258758062158) (lf 52228882915343) (lf 52228882915343)) (node (lf 8389107771) (lf 1026916381008625710) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 6936804511016068513804) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 936833391197290522) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286739) (lf 3473693) (lf 6936768493214165762080) (lf 286739)) (node (lf 855771900802187414) (lf 1008926172358901850) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 103916332548268) (lf 981883683269722164) (lf 103916332548268) (lf 103916332548268)) (node (lf 68725987057741) (lf 7969930265536739541004) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 13624254603) (lf 3490125) (lf 792724800190939174) (lf 13624254603)) (node (lf 7046766629) (lf 123151745204252) (lf 7046766629) (lf 7046766629)) (node (lf 125907840344261) (lf 8855446063959214129210) (lf 125907840344261) (lf 125907840344261)) (node (lf 1013430876934635680) (lf 7305766415188206534670) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1812111379) (lf 3416479) (lf 8117423179721670639676) (lf 1812111379)) (node (lf 8707709976289488437388) (lf 8264979101420431556638) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 8456552534) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389501029) (lf 936830092662407188) (lf 8389501029) (lf 8389501029))) (node (node (lf 837756402512576650) (lf 94567060717612) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 93091568025198314593337380) (lf 8855419034664868462636) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178579089) (lf 7010438364923710062604) (lf 132505178579089) (lf 132505178579089)) (node (lf 1777849) (lf 1044917583902130198) (lf 1777849) (lf 1777849)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 7969840204539308245024) (lf 7158066364012550996100)) (node (lf 123156108132504) (lf 123153758814215) (lf 123156108132504) (lf 123156108132504)) (node (lf 34638576148511) (lf 1135019264605519926) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690034775) (lf 7674512145478718750734) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 112711552868493) (lf 3277145) (lf 6936804530807277813808) (lf 112711552868493)) (node (lf 3154485291) (lf 981897974504865820) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 1135019264605601868) (lf 1646665) (lf 1646665)) (node (lf 130307497435301) (lf 7969669061156398088212) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 47832447049751) (lf 94560953008133) (lf 882809986878046270) (lf 47832447049751)) (node (lf 131403519221927) (lf 86869875015710) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132676) (lf 9298185957018279116896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 7010483406417541988374) (lf 1957999) (lf 1957999))) (node (node (lf 33537319477269) (lf 1080962874132037637) (lf 33537319477269) (lf 33537319477269)) (node (lf 11437260579666835947542) (lf 837765192095285294) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 14765719748) (lf 6493974566855176880140) (lf 14765719748) (lf 14765719748)) (node (lf 139104060407996) (lf 6789194537325686030362) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 1368199) (lf 3424565) (lf 7674737335355692335136) (lf 1368199)) (node (lf 88255274414894044227608580) (lf 131949851967495) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 516153) (lf 1026943867054456886) (lf 516153) (lf 516153)) (node (lf 69825364418639) (lf 6936669404126758780942) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 113810124972175) (lf 3457381) (lf 8117423173124600873008) (lf 113810124972175)) (node (lf 6862972516324592599178) (lf 1080987063388209180) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564270277) (lf 1080976069211586636) (lf 14564270277) (lf 14564270277)) (node (lf 13282160193960348811304) (lf 7969714097152671875092) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 3825410069) (lf 123154362794012) (lf 972886377472131142) (lf 3825410069)) (node (lf 3288719405) (lf 783720896786710572) (lf 3288719405) (lf 3288719405)) (node (lf 114912858267791) (lf 855766399216762902) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856716849) (lf 7010555464011580047382) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 34636831121435) (lf 1008918475777507404) (lf 34636831121435) (lf 34636831121435)) (node (lf 105016045559963) (lf 1008901980485763118) (lf 105016045559963) (lf 105016045559963)) (node (lf 1549291054346977352) (lf 7969741114352389636108) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3293443) (lf 8560136011600552755226) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1384581) (lf 3440961) (lf 8117360116132747804708) (lf 1384581)) (node (lf 56628540203047) (lf 918828887084204060) (lf 56628540203047) (lf 56628540203047)) (node (lf 4765294659) (lf 9298077849736501100602) (lf 4765294659) (lf 4765294659)) (node (lf 6510338081) (lf 747675609777618958) (lf 6510338081) (lf 6510338081))) (node (node (lf 5435957261) (lf 3457387) (lf 7010609525898806263864) (lf 5435957261)) (node (lf 103915460059277) (lf 8043555122140730982430) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893197963) (lf 1080977168723214414) (lf 13893197963) (lf 13893197963)) (node (lf 811083) (lf 8117396136133673811988) (lf 811083) (lf 811083))) (node (node (lf 1269787) (lf 1134993975837704197) (lf 1269787) (lf 1269787)) (node (lf 797232803100295312) (lf 8855274919476792344620) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62127843434513) (lf 5903624713299868942348) (lf 62127843434513) (lf 62127843434513)) (node (lf 8892402629997261095088) (lf 8560136009401529499670) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 52231030431767) (lf 1135020364855738446) (lf 52231030431767) (lf 52231030431767)) (node (lf 68723570860077) (lf 1135002772065714222) (lf 68723570860077) (lf 68723570860077)) (node (lf 104576584825608357357895706) (lf 828739303558807564) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260687) (lf 990876586725834778) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 7969786161343779700768) (lf 1138821)) (node (lf 1318945) (lf 119855223881733) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 1026919679543509044) (lf 1564735) (lf 1564735)) (node (lf 12839366271999406604316) (lf 8117540246923703418892) (lf 12839366271999406604316) (lf 12839366271999406604316))) (node (node (lf 11476885643) (lf 3440975) (lf 7674692302657953431590) (lf 11476885643)) (node (lf 11342766245) (lf 8456159260) (lf 11342766245) (lf 11342766245)) (node (lf 1630279) (lf 1080966172667330618) (lf 1630279) (lf 1630279)) (node (lf 1013430876934635680) (lf 855762000834707470) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 10403111059) (lf 3539325) (lf 882808887366418492) (lf 10403111059)) (node (lf 34637904994319) (lf 8043699237328807100446) (lf 34637904994319) (lf 34637904994319)) (node (lf 112713566560397) (lf 8412724223781565628506) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389500973) (lf 990873288190951444) (lf 8389500973) (lf 8389500973))) (node (node (lf 981886983751221386) (lf 1008901983103090734) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 101716973625493) (lf 1008900881376870444) (lf 101716973625493) (lf 101716973625493)) (node (lf 8265082710607389065360) (lf 8117243009348296425484) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1040507) (lf 6936696432321592819738) (lf 1040507) (lf 1040507)))) (node (node (node (lf 303109) (lf 3326247) (lf 7305766425083811184672) (lf 303109)) (node (lf 1335331) (lf 1080989262411497479) (lf 1335331) (lf 1335331)) (node (lf 69823216672815) (lf 1135020364117164086) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690001999) (lf 5903633721598635327502) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 918828891447050372) (lf 3391835) (lf 8560118009296671146032) (lf 918828891447050372)) (node (lf 3154468875) (lf 113258154016796) (lf 3154468875) (lf 3154468875)) (node (lf 7047028807) (lf 9298140910026889052236) (lf 7047028807) (lf 7047028807)) (node (lf 127558718357668) (lf 6493947549655459119124) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 87421443301523) (lf 98959536390149) (lf 7969930293024530235454) (lf 87421443301523)) (node (lf 96218744414351) (lf 981871588641816606) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854107422429315212) (lf 123153758863456) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584210991) (lf 7969714098252183502870) (lf 7584210991) (lf 7584210991))) (node (node (lf 51131384602653) (lf 123154362794038) (lf 51131384602653) (lf 51131384602653)) (node (lf 3825655861) (lf 95665967775790) (lf 3825655861) (lf 3825655861)) (node (lf 120960776175764) (lf 7231844329804901122060) (lf 120960776175764) (lf 120960776175764)) (node (lf 8523849841) (lf 8117360110635189665818) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 204817) (lf 3424567) (lf 7969930276531855818784) (lf 204817)) (node (lf 125906229436579) (lf 138546921832455) (lf 125906229436579) (lf 125906229436579)) (node (lf 4094107697) (lf 123153758814262) (lf 4094107697) (lf 4094107697)) (node (lf 105784551419033653416149022) (lf 6493974567954688507918) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 6420178585566483398790) (lf 3408231) (lf 8117450194722365145136) (lf 6420178585566483398790)) (node (lf 33538393350157) (lf 125352782102556) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638143177) (lf 1135020364117229646) (lf 15638143177) (lf 15638143177)) (node (lf 132506789388457) (lf 7674584206371291693076) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5973155865) (lf 9060532252) (lf 972891875030270032) (lf 5973155865)) (node (lf 3288702993) (lf 783720900007936044) (lf 3288702993) (lf 3288702993)) (node (lf 1071971074416656582) (lf 5903597691702104670220) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129454063665) (lf 792716004097916950) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 52229017165847) (lf 1080976068271767557) (lf 52229017165847) (lf 52229017165847)) (node (lf 104466222637210) (lf 8265123225404600696878) (lf 104466222637210) (lf 104466222637210)) (node (lf 12691792317210438467608) (lf 6936768482219049484300) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3178761) (lf 8117423161029972967450) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1646737) (lf 3227973) (lf 8117396144929766834212) (lf 1646737)) (node (lf 96218610196643) (lf 94566456066076) (lf 96218610196643) (lf 96218610196643)) (node (lf 13624729795) (lf 9298086856935755857978) (lf 13624729795) (lf 13624729795)) (node (lf 6510321745) (lf 7674638246268285353998) (lf 6510321745) (lf 6510321745))) (node (node (lf 9731956877) (lf 3482023) (lf 846777891324133432) (lf 9731956877)) (node (lf 103915728511117) (lf 774706005782396958) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 1080983764853276758) (lf 1679437) (lf 1679437)) (node (lf 1958125) (lf 7969840197942238478356) (lf 1958125) (lf 1958125))) (node (node (lf 50031738724379) (lf 918828887084204039) (lf 50031738724379) (lf 50031738724379)) (node (lf 1080961229026295952) (lf 8855355984270085161004) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 101553901350691461298454544) (lf 6936642381429482881036) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958563) (lf 8117423158830949711894) (lf 958563) (lf 958563))) (node (node (lf 88521357615255) (lf 119855693643862) (lf 88521357615255) (lf 88521357615255)) (node (lf 8389107765) (lf 7600896326860307644468) (lf 8389107765) (lf 8389107765)) (node (lf 14765744330) (lf 8117414146134136815628) (lf 14765744330) (lf 14765744330)) (node (lf 3227925) (lf 6936714450018637217824) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 286725) (lf 3227927) (lf 6789149504627947126816) (lf 286725)) (node (lf 105014166282383) (lf 138546787303431) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570810925) (lf 9298086853637220974644) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810525) (lf 8117423153333391573004) (lf 1810525) (lf 1810525))) (node (node (lf 1138699) (lf 3211591) (lf 8117423166527531106340) (lf 1138699)) (node (lf 1384489) (lf 837768490630152220) (lf 1384489) (lf 1384489)) (node (lf 11953940559313576148996) (lf 1135009369000951866) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6510288929) (lf 7305739393590442262542) (lf 6510288929) (lf 6510288929))) (node (node (lf 11879456909) (lf 3539315) (lf 7674737348549831868472) (lf 11879456909)) (node (lf 130303739076749) (lf 810734802801426462) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132458639373) (lf 1080987063388209238) (lf 51132458639373) (lf 51132458639373)) (node (lf 1663147) (lf 8117423157731438084116) (lf 1663147) (lf 1663147))) (node (node (lf 102815008776339) (lf 1080958476085460997) (lf 102815008776339) (lf 102815008776339)) (node (lf 1482805) (lf 927836089694666796) (lf 1482805) (lf 1482805)) (node (lf 123709085573321) (lf 666609716973174796) (lf 123709085573321) (lf 123709085573321)) (node (lf 679987) (lf 891795195900248086) (lf 679987) (lf 679987)))) (node (node (node (lf 1204359) (lf 3277089) (lf 7010591498306157215776) (lf 1204359)) (node (lf 2214830097) (lf 123154362843232) (lf 2214830097) (lf 2214830097)) (node (lf 4228309039) (lf 1008908577555300406) (lf 4228309039) (lf 4228309039)) (node (lf 16980353243) (lf 5682263785514463297550) (lf 16980353243) (lf 16980353243))) (node (node (lf 42333143965709) (lf 3260753) (lf 7969849215037097885734) (lf 42333143965709)) (node (lf 12416524453) (lf 927853678659469340) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821732469624815622) (lf 1135009369135480890) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304280644) (lf 972855591146553358) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10182836929063844724740) (lf 3473791) (lf 7969930291925018607676) (lf 10182836929063844724740)) (node (lf 91277957943850287122169870) (lf 8265069173412979130398) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960662733) (lf 1026940570264436826) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175177901) (lf 8117261029244364079126) (lf 16175177901) (lf 16175177901))) (node (node (lf 15944730714125) (lf 95666438127662) (lf 15944730714125) (lf 15944730714125)) (node (lf 103366241058964) (lf 9298185928430976794668) (lf 103366241058964) (lf 103366241058964)) (node (lf 6107619411) (lf 6936669403027247153164) (lf 6107619411) (lf 6107619411)) (node (lf 8389566525) (lf 8117288053041151606810) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1613957) (lf 3506477) (lf 8560145022098342395936) (lf 1613957)) (node (lf 93469629776035) (lf 138546787434501) (lf 93469629776035) (lf 93469629776035)) (node (lf 105015844126878) (lf 138546787303478) (lf 105015844126878) (lf 105015844126878)) (node (lf 69825498701855) (lf 7305586271203111387150) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 43433863667727) (lf 3195229) (lf 7969840213335401267248) (lf 43433863667727)) (node (lf 12550774955) (lf 8456421404) (lf 12550774955) (lf 12550774955)) (node (lf 7047094345) (lf 9298167931624653324364) (lf 7047094345) (lf 7047094345)) (node (lf 13208364209366475784230) (lf 8117261028144852451348) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 86871553228934) (lf 102258473926661) (lf 7674737355146901635140) (lf 86871553228934)) (node (lf 7010555477762724118670) (lf 1008893186406088734) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232238784527) (lf 9298240002412830916708) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735087) (lf 8117306065240637866006) (lf 8523735087) (lf 8523735087))) (node (node (lf 85835946946058649289785356) (lf 8926511158) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1531963) (lf 837765196658720814) (lf 1531963) (lf 1531963)) (node (lf 47834326425623) (lf 6493992581253686394892) (lf 47834326425623) (lf 47834326425623)) (node (lf 1040481) (lf 828747000140202010) (lf 1040481) (lf 1040481)))) (node (node (node (lf 79791760605869320014184452) (lf 3391803) (lf 972865486751203360) (lf 79791760605869320014184452)) (node (lf 8412526037914533249156) (lf 981871586225405980) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 499745) (lf 131948912361526) (lf 499745) (lf 499745)) (node (lf 6510338141) (lf 7674566188674247294990) (lf 6510338141) (lf 6510338141))) (node (node (lf 1187857) (lf 3178857) (lf 7969930285327948841008) (lf 1187857)) (node (lf 90673421238057828838834188) (lf 131949851967516) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107553867) (lf 8855446074954330406990) (lf 6107553867) (lf 6107553867)) (node (lf 909421) (lf 7674638249566820237332) (lf 909421) (lf 909421))) (node (node (lf 10805780629) (lf 138547525812252) (lf 10805780629) (lf 10805780629)) (node (lf 97318524526761) (lf 810742499382820908) (lf 97318524526761) (lf 97318524526761)) (node (lf 1071970524325265550) (lf 7010402336126691033100) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507191877809) (lf 7010609507207108591638) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 34636696870935) (lf 112158642372613) (lf 34636696870935) (lf 34636696870935)) (node (lf 4094124085) (lf 8855446057362144362542) (lf 4094124085) (lf 4094124085)) (node (lf 1777817) (lf 8117360102938608271372) (lf 1777817) (lf 1777817)) (node (lf 3326217) (lf 891797394923503642) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155659) (lf 3162395) (lf 747685505382268960) (lf 155659)) (node (lf 105014031999119) (lf 8456421383) (lf 105014031999119) (lf 105014031999119)) (node (lf 139100906021045) (lf 1135006070466068532) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725718605901) (lf 7969885229540465754124) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 9597722763) (lf 3375437) (lf 6789194543922755797030) (lf 9597722763)) (node (lf 7046766631) (lf 1135006070465789980) (lf 7046766631) (lf 7046766631)) (node (lf 125907840311491) (lf 9298140900131284402234) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709890896033) (lf 7674692289463813898254) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 14027202705) (lf 3219847) (lf 990893079400251448) (lf 14027202705)) (node (lf 8707655931444491223180) (lf 1080950779504148510) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 125352782102614) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389533805) (lf 8117459186528457113620) (lf 8389533805) (lf 8389533805))) (node (node (lf 120409073901723) (lf 1135001673158066220) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339638464533) (lf 1135001672419557420) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178595473) (lf 6493929530858903093260) (lf 132505178595473) (lf 132505178595473)) (node (lf 7852564533) (lf 972859989193064470) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1335443) (lf 3309861) (lf 8560118000500578123808) (lf 1335443)) (node (lf 123705863954577) (lf 1135030260460388448) (lf 123705863954577) (lf 123705863954577)) (node (lf 8523341871) (lf 1008918473160097846) (lf 8523341871) (lf 8523341871)) (node (lf 139103322218701) (lf 6789068429939049660430) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 81000834017446539126980612) (lf 3178841) (lf 936839988267057190) (lf 81000834017446539126980612)) (node (lf 15637881001) (lf 1135019264605519900) (lf 15637881001) (lf 15637881001)) (node (lf 109964519030918) (lf 927853681880711244) (lf 109964519030918) (lf 109964519030918)) (node (lf 130307766132933) (lf 6789077440436839301140) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 12147957909) (lf 138547525812229) (lf 972880879913992252) (lf 12147957909)) (node (lf 97318524510351) (lf 1008893184392740894) (lf 97318524510351) (lf 97318524510351)) (node (lf 121509793800333) (lf 9298239996915272777818) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484301) (lf 6493974572352735019030) (lf 16980484301) (lf 16980484301))) (node (node (lf 51129237069837) (lf 1008905281503756340) (lf 51129237069837) (lf 51129237069837)) (node (lf 31339772698647) (lf 1080958477025542188) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832836757) (lf 8117261023746805940236) (lf 14832836757) (lf 14832836757)) (node (lf 16980476124) (lf 738675007592628250) (lf 16980476124) (lf 16980476124)))) (node (node (node (lf 581639) (lf 3457327) (lf 8117450185926272122912) (lf 581639)) (node (lf 88253503491431971867082756) (lf 1135039056553410672) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 516157) (lf 1080983764853276726) (lf 516157) (lf 516157)) (node (lf 69825364451407) (lf 8559964868217642598414) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 81605370723245044590043142) (lf 3375461) (lf 7231979457584931782704) (lf 81605370723245044590043142)) (node (lf 11745452171) (lf 119855223881756) (lf 11745452171) (lf 11745452171)) (node (lf 14564270279) (lf 1135019264605732940) (lf 14564270279) (lf 14564270279)) (node (lf 62129454243913) (lf 6936696429023057936404) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3825410071) (lf 113258757996572) (lf 8117504250012521594950) (lf 3825410071)) (node (lf 8781505959783715618958) (lf 9298239963929923944478) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644899552838074382) (lf 131949851967590) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040714415) (lf 8117315072439892623382) (lf 16040714415) (lf 16040714415))) (node (node (lf 1302559) (lf 102263507894330) (lf 1302559) (lf 1302559)) (node (lf 94905178115550791936065562) (lf 918829989951537198) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12617996332616565440534) (lf 738667311011233804) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 925793) (lf 7969840201240773361690) (lf 925793) (lf 925793)))) (node (node (node (lf 1646727) (lf 3522875) (lf 6936768495413189017636) (lf 1646727)) (node (lf 56628003282983) (lf 86869874556956) (lf 56628003282983) (lf 56628003282983)) (node (lf 401441) (lf 138546921832502) (lf 401441) (lf 401441)) (node (lf 53332690018337) (lf 8560009904213916385294) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 5435957263) (lf 3359083) (lf 972874282844225584) (lf 5435957263)) (node (lf 97318390292621) (lf 6862963501421172195358) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980235) (lf 1135020364117360718) (lf 13758980235) (lf 13758980235)) (node (lf 909411) (lf 6936804515414115024916) (lf 909411) (lf 909411))) (node (node (lf 14563942553) (lf 774706006386376734) (lf 14563942553) (lf 14563942553)) (node (lf 132503030849681) (lf 94566456148012) (lf 132503030849681) (lf 132503030849681)) (node (lf 44535523155985) (lf 639588119208902668) (lf 44535523155985) (lf 44535523155985)) (node (lf 132506789224625) (lf 7969840199041750106134) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 52231030431771) (lf 1008919575289135182) (lf 52231030431771) (lf 52231030431771)) (node (lf 33539064504365) (lf 1080959575597563950) (lf 33539064504365) (lf 33539064504365)) (node (lf 52233044189211) (lf 7674674273965792755724) (lf 52233044189211) (lf 52233044189211)) (node (lf 3162383) (lf 8560226083593100328986) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548883) (lf 3490077) (lf 7010555469509138186272) (lf 548883)) (node (lf 855771900802187406) (lf 119853613268997) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 138551150198964) (lf 8855446060660679245876) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332555702301) (lf 8117504218126684389388) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 10403045515) (lf 3539277) (lf 8560081975002093977638) (lf 10403045515)) (node (lf 3825606697) (lf 125351036895260) (lf 3825606697) (lf 3825606697)) (node (lf 15369576645) (lf 9298167921729048674362) (lf 15369576645) (lf 15369576645)) (node (lf 123709823844512) (lf 7674701296663068655630) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 1812127763) (lf 3441021) (lf 855787289602146364) (lf 1812127763)) (node (lf 1433647) (lf 8855274911780210950174) (lf 1433647) (lf 1433647)) (node (lf 121510062301387) (lf 1135039055815114838) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315693645) (lf 8560226080294565445652) (lf 7315693645) (lf 7315693645))) (node (node (lf 981871590588432522) (lf 810743599364210734) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 93091568025198314593337364) (lf 9298140892434703007788) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353737) (lf 7305586270103599759372) (lf 132506252353737) (lf 132506252353737)) (node (lf 15638143161) (lf 6051252716781923729434) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1089541) (lf 3227943) (lf 8117414157129253093408) (lf 1089541)) (node (lf 123156108132496) (lf 123154363039840) (lf 123156108132496) (lf 123156108132496)) (node (lf 69823216705591) (lf 112158642372662) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034767) (lf 8117234003248553295886) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 774698310208405636) (lf 3293529) (lf 7010591507102250238000) (lf 774698310208405636)) (node (lf 3959791659) (lf 1008919572671741980) (lf 3959791659) (lf 3959791659)) (node (lf 4899528773) (lf 112158642454604) (lf 4899528773) (lf 4899528773)) (node (lf 129757943210180) (lf 8117243013746342936596) (lf 129757943210180) (lf 129757943210180))) (node (node (lf 84022336846697872777953286) (lf 94567060045852) (lf 7674737351848366751806) (lf 84022336846697872777953286)) (node (lf 105015240155279) (lf 8265123216608507674654) (lf 105015240155279) (lf 105015240155279)) (node (lf 8117504253868195217548) (lf 1026943868799320160) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211047) (lf 7231844335302459260950) (lf 7584211047) (lf 7584211047))) (node (node (lf 51129505521685) (lf 1080962875541815348) (lf 51129505521685) (lf 51129505521685)) (node (lf 11437233557518980268054) (lf 981880382318624814) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 14765719700) (lf 6789122472035066576908) (lf 14765719700) (lf 14765719700)) (node (lf 8523735135) (lf 6936768489915630878746) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 1630343) (lf 3473717) (lf 8117459193125526880288) (lf 1630343)) (node (lf 99517145063587) (lf 131950456062064) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228259873) (lf 123152148201526) (lf 4228259873) (lf 4228259873)) (node (lf 52232641437727) (lf 7010456380421731205134) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 113811198713999) (lf 3506533) (lf 855780692532379696) (lf 113811198713999)) (node (lf 1417261) (lf 1135030259721961500) (lf 1417261) (lf 1417261)) (node (lf 15638012101) (lf 1135019264740130892) (lf 15638012101) (lf 15638012101)) (node (lf 13282160193960214593576) (lf 8117288049742616723476) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 5972893717) (lf 125353251864604) (lf 990900775981645894) (lf 5972893717)) (node (lf 62125695688749) (lf 6862972516317008347180) (lf 62125695688749) (lf 62125695688749)) (node (lf 131405666967695) (lf 990910671921840216) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722695761) (lf 7231916392896497319958) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 52229017165851) (lf 1026932871938015237) (lf 52229017165851) (lf 52229017165851)) (node (lf 103916399583387) (lf 1080959575597432878) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691792317210438467608) (lf 8117315066942334484492) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3416479) (lf 7305766421785276301338) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646725) (lf 3547567) (lf 792723700679311396) (lf 1646725)) (node (lf 88858040197222780681601030) (lf 1008900880973791260) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5570617411) (lf 918836587021303866) (lf 5570617411) (lf 5570617411)) (node (lf 53332555800657) (lf 6936768483318561112078) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 3288604689) (lf 3539307) (lf 7674692312553558081592) (lf 3288604689)) (node (lf 103915728511141) (lf 8264916051025648255006) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698504387) (lf 1135020364251758670) (lf 14698504387) (lf 14698504387)) (node (lf 811051) (lf 828743701605318676) (lf 811051) (lf 811051))) (node (node (lf 32437673631771) (lf 1134993976576671774) (lf 32437673631771) (lf 32437673631771)) (node (lf 1080961229026328744) (lf 9297996777246626889772) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 62128917192781) (lf 6051198665889813790732) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367919390896) (lf 7305766419586253045782) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 52231030431759) (lf 113258154016773) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723570860061) (lf 1008905279020384308) (lf 68723570860061) (lf 68723570860061)) (node (lf 104576584816600607743361050) (lf 7010609501709550452748) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326223) (lf 8560280126788628873242) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 8117360113933724549152) (lf 1204357)) (node (lf 2214846493) (lf 119855693938778) (lf 2214846493) (lf 2214846493)) (node (lf 4228341815) (lf 98964503052340) (lf 4228341815) (lf 4228341815)) (node (lf 15101305051) (lf 972854491634925580) (lf 15101305051) (lf 15101305051))) (node (node (lf 13624369291) (lf 3457359) (lf 7969840207837843128358) (lf 13624369291)) (node (lf 11879653543) (lf 1008908577555300380) (lf 11879653543) (lf 11879653543)) (node (lf 47834057990211) (lf 1135009369001082938) (lf 47834057990211) (lf 47834057990211)) (node (lf 827491) (lf 8117459183229922230286) (lf 827491) (lf 827491))) (node (node (lf 84672462880915) (lf 3359103) (lf 7674737350748855124028) (lf 84672462880915)) (node (lf 25841409253391) (lf 8265060166213724373022) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793849485) (lf 1008926170144309338) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315497005) (lf 5903651740395191353366) (lf 7315497005) (lf 7315497005))) (node (node (lf 18143888236565) (lf 1026916381478387758) (lf 18143888236565) (lf 18143888236565)) (node (lf 103915996881045) (lf 8855446056262632734764) (lf 103915996881045) (lf 103915996881045)) (node (lf 8855378520966094717072) (lf 675616916227932172) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1007707) (lf 7010483408616565243930) (lf 1007707) (lf 1007707)))) (node (node (node (lf 565253) (lf 3375405) (lf 7674701306558673305632) (lf 565253)) (node (lf 2617548835) (lf 1135032458745249797) (lf 2617548835) (lf 2617548835)) (node (lf 69823216672799) (lf 113258154016822) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825498701911) (lf 6124994650483552600078) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 918828891648401540) (lf 3440987) (lf 7010609521500759752752) (lf 918828891648401540)) (node (lf 3959775267) (lf 119852807929884) (lf 3959775267) (lf 3959775267)) (node (lf 5436416069) (lf 981896877409255500) (lf 5436416069) (lf 5436416069)) (node (lf 129757741613220) (lf 6789095454835348815892) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 711652314142883974) (lf 98964972404764) (lf 936853182406590526) (lf 711652314142883974)) (node (lf 105015105904783) (lf 8412724190796216795166) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898083468) (lf 9298240000213807661152) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735143) (lf 8117288050842128351254) (lf 8523735143) (lf 8523735143))) (node (node (lf 33537050976269) (lf 6845546501) (lf 33537050976269) (lf 33537050976269)) (node (lf 11511025036863824265240) (lf 7527109347266800336942) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 48934106587207) (lf 7674566187574735667212) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523849825) (lf 792718203121172506) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 335889) (lf 3473719) (lf 8117504229121800667168) (lf 335889)) (node (lf 99517413531813) (lf 138547525828732) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094107681) (lf 125351171489846) (lf 4094107681) (lf 4094107681)) (node (lf 105785658228184424395685918) (lf 6789122473134578204686) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 7600770206283894702214) (lf 3424615) (lf 882802290296651824) (lf 7600770206283894702214)) (node (lf 33538124849165) (lf 131948912361500) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443769540) (lf 113258154082382) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241449) (lf 6494001592850987663380) (lf 15638241449) (lf 15638241449))) (node (node (lf 10268893333) (lf 131948911755269) (lf 990906273539784784) (lf 10268893333)) (node (lf 7583703085) (lf 9297942734051098345516) (lf 7583703085) (lf 7583703085)) (node (lf 936862535504150670) (lf 6124958620587021942796) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7583965233) (lf 6936804516513626652694) (lf 7583965233) (lf 7583965233))) (node (node (lf 34636831121423) (lf 1080976069681348684) (lf 34636831121423) (lf 34636831121423)) (node (lf 855787295844155546) (lf 8855419035764380090414) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1549291054346862616) (lf 7010555458514021908492) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3211529) (lf 855768597904474138) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384601) (lf 3260741) (lf 7010609514903689986084) (lf 1384601)) (node (lf 783718705347707014) (lf 1008901980485435420) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 111063963566275) (lf 927843786276061242) (lf 111063963566275) (lf 111063963566275)) (node (lf 53332555735073) (lf 7969786151448175050766) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 10805715087) (lf 3359091) (lf 7674701319752812838968) (lf 10805715087)) (node (lf 130304812916909) (lf 6862972508620426952734) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388921925) (lf 1135026961187029078) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941707) (lf 8117414150532183326740) (lf 1941707) (lf 1941707))) (node (node (lf 32437673615379) (lf 1008900883457245228) (lf 32437673615379) (lf 32437673615379)) (node (lf 1080961228892078224) (lf 9298077842039919706156) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 101553901350691461164236816) (lf 7010429357724455305228) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958547) (lf 855766398881218582) (lf 958547) (lf 958547))) (node (node (lf 88521357615247) (lf 123154228576342) (lf 88521357615247) (lf 88521357615247)) (node (lf 4094009373) (lf 8264979113515059462196) (lf 4094009373) (lf 4094009373)) (node (lf 14765744282) (lf 846753702068322316) (lf 14765744282) (lf 14765744282)) (node (lf 3277077) (lf 7010501426313609642016) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 548869) (lf 3277079) (lf 7010510433512864399392) (lf 548869)) (node (lf 87421577519247) (lf 138547525812310) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570810909) (lf 927840487741177908) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555817037) (lf 855760901323079692) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 1006739467) (lf 3227975) (lf 855774095462613028) (lf 1006739467)) (node (lf 2751782949) (lf 1008905279020367900) (lf 2751782949) (lf 2751782949)) (node (lf 11953940561512800755716) (lf 102263037804602) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 6510223393) (lf 7674674275065304383502) (lf 6510223393) (lf 6510223393))) (node (node (lf 14026940557) (lf 3252619) (lf 891813887597920312) (lf 14026940557)) (node (lf 130304812884109) (lf 837756396002263070) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947140) (lf 1135030259721961558) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130857723052202) (lf 855765299369590804) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 120407194820755) (lf 1080958477495304236) (lf 120407194820755) (lf 120407194820755)) (node (lf 29140480991253) (lf 981879282807259180) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178595529) (lf 5682272791614206427148) (lf 132505178595529) (lf 132505178595529)) (node (lf 13651140117477859147826) (lf 8117504223624242528278) (lf 13651140117477859147826) (lf 13651140117477859147826)))) (node (node (node (lf 1204363) (lf 3195173) (lf 7969822190140798730272) (lf 1204363)) (node (lf 6509830173) (lf 1080987064797626464) (lf 6509830173) (lf 6509830173)) (node (lf 4228309023) (lf 1135009369000722486) (lf 4228309023) (lf 4228309023)) (node (lf 139103053766861) (lf 5903624714399380570126) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 42334217805837) (lf 3293521) (lf 8117423167627042734118) (lf 42334217805837)) (node (lf 15637749925) (lf 981896874993221660) (lf 15637749925) (lf 15637749925)) (node (lf 98531217821735768226848774) (lf 927853679196356684) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076773038304280612) (lf 990869989656068110) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10182836931263069331460) (lf 3506559) (lf 936852082894962748) (lf 10182836931263069331460)) (node (lf 91277957943850287122137102) (lf 9298086841542593069086) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510062301325) (lf 1080983764853375066) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484325) (lf 693636812295585814) (lf 16980484325) (lf 16980484325))) (node (node (lf 33537051025429) (lf 95666572345390) (lf 33537051025429) (lf 33537051025429)) (node (lf 846777897163456660) (lf 1026915281496997932) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6107586627) (lf 7010456379322219577356) (lf 6107586627) (lf 6107586627)) (node (lf 8389369917) (lf 720660609083113498) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 122887) (lf 3522861) (lf 7305793446681575456800) (lf 122887)) (node (lf 1351717) (lf 8456552453) (lf 1351717) (lf 1351717)) (node (lf 12819218590) (lf 8456421430) (lf 12819218590) (lf 12819218590)) (node (lf 52232909938767) (lf 7969669057857863204878) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 81604190059559036492267526) (lf 3318163) (lf 8117414165925346115632) (lf 81604190059559036492267526)) (node (lf 11611234443) (lf 1008926169741606940) (lf 11611234443) (lf 11611234443)) (node (lf 7047159881) (lf 1008918475173527628) (lf 7047159881) (lf 7047159881)) (node (lf 1908841) (lf 693635712783958036) (lf 1908841) (lf 1908841))) (node (node (lf 1253401) (lf 102263507337244) (lf 936856480941473860) (lf 1253401)) (node (lf 8781505959783715651750) (lf 8855464062964560855070) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232104501263) (lf 1080989263351119972) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449731119) (lf 738672808569372694) (lf 7449731119) (lf 7449731119))) (node (node (lf 85837127663781805736280076) (lf 9060728886) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 94905178124558541550665770) (lf 8043699246124900122670) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232641372183) (lf 6789140486433576091660) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389533793) (lf 7010609509406131847194) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1187975) (lf 3440955) (lf 990879885260718112) (lf 1187975)) (node (lf 8412526040113556504708) (lf 1008893184392282140) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 3825606689) (lf 138546787434550) (lf 3825606689) (lf 3825606689)) (node (lf 53332690051105) (lf 7969714093854136991758) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 1140973581) (lf 3211625) (lf 8117504237917893689392) (lf 1140973581)) (node (lf 90673421238059478307602444) (lf 138546921832476) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893214411) (lf 9298167932724164952142) (lf 13893214411) (lf 13893214411)) (node (lf 893027) (lf 8117360107336654782484) (lf 893027) (lf 893027))) (node (node (lf 12416393365) (lf 8455946245) (lf 12416393365) (lf 12416393365)) (node (lf 97318524526737) (lf 837764092583657516) (lf 97318524526737) (lf 97318524526737)) (node (lf 1712209) (lf 7674485122781442850828) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 7231970436092025864214) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 52228882915351) (lf 112159112544332) (lf 52228882915351) (lf 52228882915351)) (node (lf 4094124077) (lf 9298167915131978907694) (lf 4094124077) (lf 4094124077)) (node (lf 15101272265) (lf 792710506539778060) (lf 15101272265) (lf 15101272265)) (node (lf 3195149) (lf 7969930273233320935450) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286731) (lf 3244315) (lf 8560036935707285307424) (lf 286731)) (node (lf 7010483411371519295630) (lf 9060728918) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100906021037) (lf 98964502921268) (lf 139100906021037) (lf 139100906021037)) (node (lf 51133398229021) (lf 8117459182130410602508) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 10403029131) (lf 3440973) (lf 6936768496512700645414) (lf 10403029131)) (node (lf 3288670245) (lf 98964502642716) (lf 3288670245) (lf 3288670245)) (node (lf 15369543875) (lf 981886981804605498) (lf 15369543875) (lf 15369543875)) (node (lf 123709622460577) (lf 8117414147233648443406) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1204243) (lf 3375485) (lf 1044936275599802424) (lf 1204243)) (node (lf 8707709976289488486540) (lf 1134993975837900830) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939107644646129676) (lf 131948912361558) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194637) (lf 891794096388620308) (lf 7584194637) (lf 7584194637))) (node (node (lf 120409073868947) (lf 94566456066053) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538661720085) (lf 94566456410156) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178579145) (lf 6789077436038792790028) (lf 132505178579145) (lf 132505178579145)) (node (lf 1908953) (lf 990874387702579222) (lf 1908953) (lf 1908953)))) (node (node (node (lf 1597587) (lf 3326245) (lf 7010609512704666730528) (lf 1597587)) (node (lf 88521290481808) (lf 123153758814213) (lf 88521290481808) (lf 88521290481808)) (node (lf 8523341855) (lf 1026932871938015286) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 6936642382528994508814) (lf 16980353229) (lf 16980353229))) (node (node (lf 81000834017453136398098436) (lf 3211609) (lf 972868785286086694) (lf 81000834017453136398098436)) (node (lf 8560118009301034123428) (lf 112158642372636) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 113263121064070) (lf 1008918473160179788) (lf 113263121064070) (lf 113263121064070)) (node (lf 130307766132901) (lf 6936651393026784149524) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 810731505810817156) (lf 86863432089605) (lf 990895278423507004) (lf 810731505810817156)) (node (lf 105015240155303) (lf 1080950779504410654) (lf 105015240155303) (lf 105015240155303)) (node (lf 130305886822541) (lf 1080983765792981082) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484269) (lf 6789122477532624715798) (lf 16980484269) (lf 16980484269))) (node (node (lf 51131384569883) (lf 1026919680013271092) (lf 51131384569883) (lf 51131384569883)) (node (lf 34638307581975) (lf 1135001672554086444) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564237461) (lf 693631314737446924) (lf 14564237461) (lf 14564237461)) (node (lf 16980476092) (lf 7010510430214329516058) (lf 16980476092) (lf 16980476092)))) (node (node (node (lf 1171591) (lf 3309873) (lf 882793494203629600) (lf 1171591)) (node (lf 88255274378863047984037892) (lf 131949851967493) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228325425) (lf 1135026961187029046) (lf 4228325425) (lf 4228325425)) (node (lf 52232909873183) (lf 5903651735997144842254) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 81605370723245044522893318) (lf 3391845) (lf 7674701315354766327856) (lf 81605370723245044522893318)) (node (lf 12550758563) (lf 1026943867054456860) (lf 12550758563) (lf 12550758563)) (node (lf 15638012103) (lf 112158642585676) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243881) (lf 7010483405318030360596) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5972893719) (lf 119855827861532) (lf 936857580453101638) (lf 5972893719)) (node (lf 8781505959233624260750) (lf 1080950780444147742) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858300615) (lf 138546921832550) (lf 114912858300615) (lf 114912858300615)) (node (lf 131957436039342) (lf 747680007824130070) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 18144022454295) (lf 102263642112058) (lf 18144022454295) (lf 18144022454295)) (node (lf 94905178124557991190806554) (lf 9298086850338686091310) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777753) (lf 6494001588452941152268) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 8117414153830718210074) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1187973) (lf 3350935) (lf 7010555471708161441828) (lf 1187973)) (node (lf 56628540153895) (lf 810742494416699420) (lf 56628540153895) (lf 56628540153895)) (node (lf 11806195463340117327904) (lf 8265060181606887161914) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 6510338129) (lf 738668410522861582) (lf 6510338129) (lf 6510338129))) (node (node (lf 2214731789) (lf 3391851) (lf 990888681353740336) (lf 2214731789)) (node (lf 103915460059301) (lf 7600833264370896437278) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198019) (lf 113258154213454) (lf 13893198019) (lf 13893198019)) (node (lf 909387) (lf 7010591491709087449108) (lf 909387) (lf 909387))) (node (node (lf 14564139161) (lf 1008893187010068510) (lf 14564139161) (lf 14564139161)) (node (lf 132503030833321) (lf 8043618180232095678508) (lf 132503030833321) (lf 132503030833321)) (node (lf 62127843434569) (lf 5534689831825006821388) (lf 62127843434569) (lf 62127843434569)) (node (lf 1085498367919587536) (lf 8117414151631694954518) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 34636696838159) (lf 1080977167783411717) (lf 34636696838159) (lf 34636696838159)) (node (lf 33539064504349) (lf 9298239972726016966702) (lf 33539064504349) (lf 33539064504349)) (node (lf 104576584825608357357961290) (lf 7969822179145682452492) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211535) (lf 8117540254620284813338) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548899) (lf 3522845) (lf 7231916398394055458848) (lf 548899)) (node (lf 855771900802154638) (lf 1135026961187028997) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 138551150198956) (lf 9298167918430513791028) (lf 138551150198956) (lf 138551150198956)) (node (lf 68725987057693) (lf 936825694615896076) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 11476787339) (lf 3359055) (lf 8560118003799113007142) (lf 11476787339)) (node (lf 7046832169) (lf 131948911968284) (lf 7046832169) (lf 7046832169)) (node (lf 15369609413) (lf 1008908579568877626) (lf 15369609413) (lf 15369609413)) (node (lf 123709823778976) (lf 7969849201842958352398) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 10134659219) (lf 3473789) (lf 8560145037491505184828) (lf 10134659219)) (node (lf 34637904994343) (lf 9297996769550045495326) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724082829) (lf 131949851967574) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693613) (lf 8117540251321749930004) (lf 7315693613) (lf 7315693613))) (node (node (lf 981886983952621714) (lf 837765197128482862) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103916265447589) (lf 981879285223211052) (lf 103916265447589) (lf 103916265447589)) (node (lf 132506252353681) (lf 7674521151578461880332) (lf 132506252353681) (lf 132506252353681)) (node (lf 15571026104) (lf 6493974574551758274586) (lf 15571026104) (lf 15571026104)))) (node (node (node (lf 106501) (lf 3260711) (lf 846764697184600096) (lf 106501)) (node (lf 1008894837821472912) (lf 125351171489797) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 69823216705583) (lf 113255469662262) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701915) (lf 666610816484802574) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 918813498284261508) (lf 3342681) (lf 8117396151526836600880) (lf 918813498284261508)) (node (lf 3154468899) (lf 1080977167783411740) (lf 3154468899) (lf 3154468899)) (node (lf 5436416071) (lf 8265123241897275113548) (lf 5436416071) (lf 5436416071)) (node (lf 129757943210148) (lf 675621314274443284) (lf 129757943210148) (lf 129757943210148))) (node (node (lf 84023517438318590189256710) (lf 95666437472284) (lf 7969885257028256448574) (lf 84023517438318590189256710)) (node (lf 131404458762415) (lf 8855419026968287068190) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707800064226900869260) (lf 1080987063388258400) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523751535) (lf 7305631311597431685142) (lf 8523751535) (lf 8523751535))) (node (node (lf 33537319477261) (lf 98964973010996) (lf 33537319477261) (lf 33537319477261)) (node (lf 11437260579116744491030) (lf 1008901980485500974) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14497120404) (lf 6936696424625011425292) (lf 14497120404) (lf 14497120404)) (node (lf 8523604031) (lf 7010555466210603302938) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 598023) (lf 3522869) (lf 891800693458386976) (lf 598023)) (node (lf 99517413499043) (lf 138546921832453) (lf 99517413499043) (lf 99517413499043)) (node (lf 516145) (lf 1080987063388209206) (lf 516145) (lf 516145)) (node (lf 69825364418591) (lf 8117261024846317568014) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 96217938911371) (lf 3539301) (lf 8560145030894435418160) (lf 96217938911371)) (node (lf 33538393350181) (lf 123153758814236) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564335817) (lf 981897974504931406) (lf 14564335817) (lf 14564335817)) (node (lf 16175145189) (lf 720657310548230164) (lf 16175145189) (lf 16175145189))) (node (node (lf 3825475609) (lf 6845333509) (lf 1044943972181196870) (lf 3825475609)) (node (lf 7583703087) (lf 8043564137036567134252) (lf 7583703087) (lf 7583703087)) (node (lf 113813078204559) (lf 5460875833932270125068) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584161873) (lf 7674638250666331865110) (lf 7584161873) (lf 7584161873))) (node (node (lf 18144022421519) (lf 1026932871938015239) (lf 18144022421519) (lf 18144022421519)) (node (lf 105015911211163) (lf 1135002771931185198) (lf 105015911211163) (lf 105015911211163)) (node (lf 1549291054346977304) (lf 747674510265991180) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3514795) (lf 7674701303260138422298) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253521) (lf 3178821) (lf 7010591500505180471332) (lf 1253521)) (node (lf 88859811084653856798556166) (lf 1080958476085461020) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13356277955) (lf 8265069188806141919290) (lf 13356277955) (lf 13356277955)) (node (lf 6510321753) (lf 7010555459613533536270) (lf 6510321753) (lf 6510321753))) (node (node (lf 5436088337) (lf 3285391) (lf 7969840217733447778360) (lf 5436088337)) (node (lf 97318390243469) (lf 8855211861385427648542) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698504331) (lf 1008926169741606998) (lf 14698504331) (lf 14698504331)) (node (lf 614443) (lf 7010609506107596963860) (lf 614443) (lf 614443))) (node (node (lf 50029859676187) (lf 86870345105438) (lf 50029859676187) (lf 50029859676187)) (node (lf 8855234388183685070992) (lf 837764097147093036) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 62127843418129) (lf 6493920523659648335884) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085498367650955440) (lf 7674701301061115166742) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 86440483642843358226989070) (lf 113258624172110) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4094074925) (lf 1135006070465806388) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825607806998102042) (lf 7674692288364302270476) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178773) (lf 6125057710773940551712) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335429) (lf 3178785) (lf 792721501656055840) (lf 1335429)) (node (lf 53328528793629) (lf 119855828156506) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228341807) (lf 9298239976024551850036) (lf 4228341807) (lf 4228341807)) (node (lf 123709890977997) (lf 8560262104693537964044) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 7453250302387237781643) (lf 3490127) (lf 8117414160427787976742) (lf 7453250302387237781643)) (node (lf 12416524455) (lf 1080966172666970140) (lf 12416524455) (lf 12416524455)) (node (lf 56630687948871) (lf 102263037935674) (lf 56630687948871) (lf 56630687948871)) (node (lf 843875) (lf 891790797853736974) (lf 843875) (lf 843875))) (node (node (lf 1220629) (lf 3383707) (lf 7969885255928744820796) (lf 1220629)) (node (lf 34637770711055) (lf 918821193858514974) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510062301381) (lf 8855446081551400173658) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177957) (lf 6789095455934860443670) (lf 16175177957) (lf 16175177957))) (node (node (lf 18143888236557) (lf 1135002771930857477) (lf 18143888236557) (lf 18143888236557)) (node (lf 103366442524836) (lf 9298167914032467279916) (lf 103366442524836) (lf 103366442524836)) (node (lf 8855446076609906966672) (lf 5903651734897633214476) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1007675) (lf 7231844337501482516506) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1155205) (lf 3391789) (lf 7969849211738563002400) (lf 1155205)) (node (lf 11208532131) (lf 125352782102533) (lf 11208532131) (lf 11208532131)) (node (lf 105015911243935) (lf 123151745466422) (lf 105015911243935) (lf 105015911243935)) (node (lf 53332690001951) (lf 6789077437138304417806) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1171471) (lf 3473755) (lf 7231970450385677025328) (lf 1171471)) (node (lf 3959775243) (lf 123151745466396) (lf 3959775243) (lf 3959775243)) (node (lf 5973286981) (lf 8412724216084984234060) (lf 5973286981) (lf 5973286981)) (node (lf 57731273252903) (lf 6936669407425293664276) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 711652314142883974) (lf 98965106622492) (lf 972881979425620030) (lf 711652314142883974)) (node (lf 105015105872015) (lf 1008893184795475998) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695823) (lf 1080987064327864416) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 720658410059857942) (lf 7449927759) (lf 7449927759))) (node (node (lf 51129237020685) (lf 138546787041285) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416622761) (lf 8264979110216524578862) (lf 12416622761) (lf 12416622761)) (node (lf 52232775721031) (lf 7969714092754625363980) (lf 52232775721031) (lf 52232775721031)) (node (lf 1040509) (lf 8560081968405024210970) (lf 1040509) (lf 1040509)))) (node (node (node (lf 598033) (lf 3522871) (lf 936836689732173856) (lf 598033)) (node (lf 125906229502117) (lf 837756396002066460) (lf 125906229502117) (lf 125906229502117)) (node (lf 499769) (lf 1080989262411497526) (lf 499769) (lf 499769)) (node (lf 1843297) (lf 6936696425724523053070) (lf 1843297) (lf 1843297))) (node (node (lf 7600842263877932630150) (lf 3457383) (lf 7674737344151785357360) (lf 7600842263877932630150)) (node (lf 90671650296583557193433100) (lf 138546787434524) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1663051) (lf 8265123242996786741326) (lf 1663051) (lf 1663051)) (node (lf 16175145161) (lf 7010510426915794632724) (lf 16175145161) (lf 16175145161))) (node (node (lf 10805780631) (lf 131948911755271) (lf 1044949469739335760) (lf 10805780631)) (node (lf 62125695672337) (lf 783720901618548780) (lf 62125695672337) (lf 62125695672337)) (node (lf 8781587041621250719886) (lf 6493893502061884063756) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111225344864161882050265136) (lf 7969822184643240591382) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 52229017165839) (lf 1080976068271767559) (lf 52229017165839) (lf 52229017165839)) (node (lf 103366643761306) (lf 9298140893534214635566) (lf 103366643761306) (lf 103366643761306)) (node (lf 1843417) (lf 7231916387398939181068) (lf 1843417) (lf 1843417)) (node (lf 3227913) (lf 8117450182627737239578) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646745) (lf 3293509) (lf 7674692301558441803812) (lf 1646745)) (node (lf 92370185240710) (lf 1080959575597105180) (lf 92370185240710) (lf 92370185240710)) (node (lf 1613893) (lf 981886979388653626) (lf 1613893) (lf 1613893)) (node (lf 6510321697) (lf 8117360104038119899150) (lf 6510321697) (lf 6510321697))) (node (node (lf 11879456911) (lf 3391859) (lf 7969849224932702535736) (lf 11879456911)) (node (lf 130304007577741) (lf 783713205037154334) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132727140421) (lf 119855223881814) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941675) (lf 846758100114833428) (lf 1941675) (lf 1941675))) (node (node (lf 50031738740763) (lf 1026915281966759980) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691421747) (lf 918828890439909420) (lf 3691421747) (lf 3691421747)) (node (lf 123709085573325) (lf 7674512144379207122956) (lf 123709085573325) (lf 123709085573325)) (node (lf 958515) (lf 8117450180428713984022) (lf 958515) (lf 958515))) (node (node (lf 105014166282395) (lf 123154362794070) (lf 105014166282395) (lf 105014166282395)) (node (lf 8389107757) (lf 9297996781644673400884) (lf 8389107757) (lf 8389107757)) (node (lf 120960977551514) (lf 7305766414088694906892) (lf 120960977551514) (lf 120960977551514)) (node (lf 3326229) (lf 8117306070738196004896) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p39275 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdfc1dd83b0a5d71c0c3ba52e9909a21a28d4d1a90f0d4b069608064a5cf0cb419a83e0a5cb1d242c4876ea5c70da420c52e180de01cc1b948dd91ba242444d4a2b8f8a28aa96fc6d70d694b7647d88d2a5b7177c2db52d98e7a1b023efc9070fbe0192943c57b250e0192947c065251e093296bc8d11212245296ac16101054b4e456880192162002968c5e901054b3e46f88bea53305ac94c52cd88fe18142d948ff922623fc3c349eb8b8627aa950c22925422012965d2c302464b2645787f9921a1fe2963c7bf258b1f2c51a52c3897e1772960d29d0fb94afe02780550ac94af60888136a577127c69d52b9a57218cc31a863719b94ae695c8ce90c8e342295cc6490c9a336295bccdf0ca633da95accff0c76338a959c63d0c82335a958c163027947b66a08d210c92341a3f3d1ed0fcd4abe0cd8210a55b12b42b252ab8bd24aa62cb8082a54f108c20f8bf2a54b10746364bf787020e0c5fb485b9212216a5b1c3f907fa2d8a951c78d12032424480878690a3244c42848b1920e22c23f6c90b0fd94a864838822a5074a849418cfca54319243298ce0a53f108c2148c26a53b24343f3529b82da4a660848082a52f042c04152958f2a1a62949c7bf0f9634d2948c049100604da67cc63719f14a3e41387dca51b460442c528b8bba1f8603287e111654a1e94387dea51322c4943c907114520a60238037010e039c06382510fe2241c41452858202020a460c16f0105066632485a50be22304465886b124e0f2c37887b8832f06640138196a32f1d148cb52838c9a336a940c36924ff1d2c1a5527d879649dc2fb527b88ee16ca93cc227080240d293bc86d10ea230a454c9091151227e465889ea4eb043404151b18f3e05ec30791b0a4e721d4436527190ba237e47d88dea40b1be49028868a4071e7c21a9202a4df1e7c1c18433078d49b68cd890ea4d71e7c20e9202a4d3169431985eea4cf04342d1926581020df28b9c42122e5225e487891f112d482e34f920aa4c703fc06e526182660eda92fc49f0d81497639087aea4b7185438e80a7233149660d181b51d81495e2c0855ea4ab139c299525389aa020a928c4eb0c461802926d24d07bd2036485880ca49f1f84032524d8e0a1802430c8c710c1492e7ad84691ec51f663ec883ca4931c8c3b752478e961dd2479c8f30df1491639284f12459490e3a58346922318843d847d58faa2442920c3fd219148fe1658706a47b03642b0523b892e14ca45cc91f117148e60628e6aa46f1d24801523582663df2919c11b028948c6069837286f30aac1b9437586f201e41ba522f8e4a106213dc27b069d48b63a48706a45713cc27780328d8b1a7c362522989ce4852913c2a105361ada476c7d911da1be2477c6f9064623bc4898848a44b1ea437c890f123e23b2911c29d065e0dca3ebc7d71181488648988baa43f13b427480328b3f167c45d521d805e065290dc40f0e5e0c2a90cd20f1245224647d8890a42f18b48c852158e62400a909c0d9059610fc1a551f78f3647da908c84b241f242446e520d85660d541915177a2ee1be2905c49f0d894826082837aa3ef0acc21683530f7247dc19152078df222fc902c8fb11e5465e3ce82b9086e05ec8cb87b8a4070e0c1e352018c4a1eb28ffc62b0f5947f62f7850d1172247c44651fb8eba1d5c87851f99172247c487484d91f621328fbc84d11f6249209fc0e301c2009c03b813e8fc323dc3f051f588ee12aa8f9c043053608fc13251f1821208e205ac03f05f602d28f7c7f923db243441051eb8e9602f405a872301260b3438351e9a3d2404414c9020a3d30a5414b902ca3cf01040b38082a3cb133c8e751e3847e098a8f0c05508f6139c25451df80a60b04161827ca0b340ec25d9044a0a30a7414d830aa08f411c82c84b520a1411e25d84c1208d400e16287069fef3fdc807828720053fde14682931fed477601f83050a5202e28e7c053239d476e029829f0105476608c812ea3af04640b3812ea3ab46ec05b91d385821cc48e8c4eb0e0d473e13f8031095947360b5822ea39701542678082a0c31d643ae9060a3930bec1be51c7860246ea8e2c3970785470e08c839b025d47068dd80b7237f1cc418551bd87a6064a8ddc03f0169209e4868826a3730a6c029823f04fd46de19791b580a60a74140400180220024000806509421f6c441c90b110521964328913103146ce3cc886310d61f643eb890f118217c42f9877d0dd21ea28d8c3cd0f0a17d28d7c7270f5d46b63cd843d0f7146ae26c80828dcf1b9c3d4890f0fb2218c47e83c70dea1e1a373c6e70dd61e1c1e391a99202242443351a78c3a46962ef8694a34718748c551a1a2fe1bdc287519f8e9a15928cec187031600ca8cdc91f10c5167e3ea89208b33166403d859ea33315a4270850ca2ff1c748bf5197a3060f2a8bdc69d0f1a1c5c8bd519584260cd41085193900a241c3f851918e5a1eca8c7c17f079d07e609981f8a31b1234019518b89e217ea8c4c25f230f125c35e51858f8a35328c1c9212303244c432517f814e0b928bec381078d45ee12586aaa2f31be44909177922623ba8bac383079945ce3ce817f0795247648f891ca2e30ff40538db6a2df0ff411ac0a7038d08ce1198077046945b623d84b0a2d718942fd51698c7613848b3c49f0a91459603b807d06f9) (ReplayFast.packedGroup 6 0x1e5a9bbc60709c623da9bac6230bf54dce3039358846b087c11a53718e52125c35a536f8e5a189c3d649138ad2244a9b5c2b926d54db639391fea6d70fd43d4926d07954da608080e0a6cf227445f53658e5a1eba9b1c7c518d54d86396862f0f594d7e2d2860d26b3138c2f753578c3e17ea912c79905720fd4912534d85561b8a9a4c4e50bdd4cbe08d813ca5f3138c2f952d98e261ea295ec2b9079d4ab644d88a90b914aae07f80e0a5330acc468527d82ee2a5a2aec7010ab949e631f86550c96315c61c9269a3463132906c477095947f68ff87c518ad47de0269358a3d71e7c93e51d58f3a47f2373c7990dcd47260279356a38b0d9c9a451c380464ab28e0c595255546c627191b083331e7c0cc518f807e47aa8bec03f23a945d601f91c0a2d3185c93c51178e8a47da48fc79f231d244e39f9168921b1a7c9a6490b836a4cba484c1b325f1241e3cf917c920b012495e49038d3e4b6247ec2a9253123ee3cd911691ef1e7493448f58e76483209fc051027d09ee164827a91e7059c8e148eb854a471246cc10523910f2e3cf83ca8d4b1a74352412180720482360c69f0d81093e01d824e84a300ec128424d80760932241c03d0905120601e8480890b00f424240ad806e02b2054c037015102ae01b80aa815f00dc0574139809204e209bc049026d04d60248134824b00e409240c7808e031a065c0470195032602380c8819f011c06740cd808e033213bc04b04ed09d60258274824f00e40934487807a121a129c03b04a509e60258278824700e409148cf8f3e45d2251c04d0945129602684a48943013425044a7809a129a361c69f0d8520fe489883e9197244c46747e5923e1f92452c91f11b1006647b801890fb23dc43e483791ee20da415c8f710551fae47b87ea8fe723dc3f9488991ee2292443c8f7111121ee483887a906b241c41a4805920e20123fdc9070ff521d6483888690bf21d442f485790ea215a423c875108d207643a881c902f21d440b48ab919622aa449c8cb1125206e465881a902b232c40a48d191f623ca429c90910a5232648488d090df21bc464488190de2202474c86f11d522de43788b6911721bc44548c7918e23a2427c8c7109d20e64638838905b231c41647cf921a1f3a462c90d118921e648688789063242c4184787920a1e1a478c9030f0d1f9647e87868df323d437c47e391e21be2032c7e500c91f763f180648fb71f7403247d18fb6019200cc7d100311f4e3e980188f9f1f3c00c486d90da21d449487b89177248448988bb0bed0f1e3cf83c6879f1e7c1e743c98f3e0f221e6c79f07991ea63cc87a88f731e6c3dc45f38f3a17ca2fbc79d0bed17be3ce85ee8be31e742f845f58f3a17d2353c69d0d4d1aa634e86a88d571a7435544ab80aa12aa9a3c055268d4d160279344a6771c9499d52b180a24ac2931c04f24c54ca62c09328a62f1c8c98b528185824a0205ac105016947d602a91f4a4370b1490d52138e9a484a919c0512465478e14d91e2a3af01048eb51e5854247928ecc04123b1477608391dca6bb023c8e3427d80a609f213fc05304fd0a0e0298282895b015425644b180aa12c2254c055095112be02a84aea2db01548b6428180a60a02131c04304c502ee01f80ba816f00fc05b412f808204ba06fc04f01bd038e02780e2828301440a0414580a205120a1c0510285038602780e081b7013c06d40dd809e037205cc03f017102f601f80bc827b014409e426180860982134c04304d10996021826484cf010c1334499808a12629a5c04f26954cfe3cc933ea5bf1c7c96f52ef8e4a4bba9adc7bf18d54d6625b9286a6af036c04b935581321c1a5aed35506ae0d745ae535597de0d4c5d55125a24a40c43409032a24b1a1c3429124a597055401e92caa6a7423c85983ad1ea14d469a8902308d2404a9a8c46b08da42ca9a7c02f004e13e29a6c73d0d854d2e080855126894d261608101020e0d248dc830ca68f153c255c47b09554d1604c80dca687013c0298348a6831c5c12582e0a67f1e743cd8d30a67b11ac80e533b86e24c5299cc46908da40aa99bd3370c8218f466d533799ce194c6835335a09a1a8c7ff52ad805613cc95653339c0a3c140d89040a66305b411c52d18bce4b42997c19d036236b2996c16f07854cae2f48698a6531d242738560a64f4c9c0da81b91b094c9e78d81b11c414c968008ed7071a40aa991cdb91d9e06fc8204f0f9e2638dc2a18f0ea6433a6c89e854322714c7e7d28f3d03c639a298ec023004a065298dcf091fbe06947045319a63208741108ad4a6332d0c1138a6aa62f1d242c08774a62b1d242c68774a6271d2436f85870edd4c2e34f874104e61b0a431c041008a4c2a3ecc7d910c54c469088322a61f0114020930d8f964b6c518485590aa210e47d8842a617177c2dd53098e921dc2983c04100860e92982cf971d9206946d953038e9216242b1526b857249aa980c27325d945f615c917ca5ff0bac38352fd8e9216243ba51178b4a19242f85111a222445a44bc8970a91227647d889c932f10b42118996a2231a8c88852fba5f236dc0d28f9aa5f306740d88da4a5ef3ae471381eb1dad4bd62ef869891a7092c46952f3a4e24bb2469c7170d3a1e341fb837f07761a9c1c988d311f62152978c2b507ce49aa977c03f00860da4160830ca5db)) (q (ReplayFast.packedGroup 6 0x53ae395830ea9d3023c1ee54e788fe1a92a72c18d28ad538e1518372a9c31c848ff54df91da20f29cec22d27391e1ea2a837f0f0d53768ff872114fe1f0c54154db913a1522a6cc71f0dae1adc1cd8796a9af0ad41e354d5892e4b7aa69c23f04f949562bf9254a3131cc48c454d189d613d424c54cf854e1b8aa66c43d03f1532e1ce85baa9931ac42db54c782da53160858236a987063492853e78e564f9a8c2d1851a6d53062cc85a302021592a5fc1ad03c65192a5ec08d01f646ec05b945d01b652ee273874d2911005600a800d0a8603243fac4a111161fd2a5cc0fd03fa08baa5bc111024914f637d87010a6d14d629e86fd0a6952d6298851d0e0d52ce16783de910312d4239812311021202a58c341291152be35f8276a95b1cac35b54ab801202aaa54c6bf04ee129c445883aa94f00dc07987d0a94b13542a887070d5a148424c40af836202baa51c4d90b4652863b387610e0d527e089819d024551ce26a872328e552763448774a937222c405456388e612022aec55d0ac5213e02680491f090d8e3ee884f06c55266216841f084a30a2a4bc10d0b45525629385a2a927041c2d0541d80fa5072009c135002609d2a48c16b0471523e154837aa91b133c257537589d64dd2a45c6fb0e0214e2a44c73127fd220644087fea90f05ac4755485810201e42d0548382064cc2a40c4bb0fbd51fe37e8705061551f639787b2a8f7145c2948706a8f30a4401d8049029a493aa3bc55301bd51d6231902ea8e71ab424c5059805e12b281dd03b20b151a60888122a0b3416482284c128d151c62a984aea07740ec3c7903ea8df154c254546d82260694091546b811e02da81dc4b9207612fca34d20d2071519e2f6880ea8cb021c06480ab0fdf4a743f75463824250cc09b5461810e032aa2fd02508d24052407c115030604dc402880ea8bb023407d80dca8b70244a2cc107016d515e2788602a8ab0dfc1dd8392a8a718343088aa8a8a3075c0a5944b022a1fc44028136a4a701149294065a49e0194403888b02720054250544f88820364221544d96e20ffc64a4d1b8c7a192468d544b81160322463c33f088d229e46388a6a29312fc26384c3229151263ee9447918e1b52906c4c92419093611e824ca88b0f941fb83f914e133e66868cf91a01510e19a80ff06e5510619793caa75b0f7c9d683daa87f1f14572543d858a0f72a1dc103017950e60af8142a86f03f40705435824250ce3fc8802a863023c0ca542f812a0652a16c0fb017950ae3a287b8a853078c7305427881a1ebc37f83dea82f109ca0b54258526493aa11c7c51a5d50863f587fca83f0fa41fe8b72a83b01dc1bd541b89c6143aa0ad24f2829506645c8810a82f04cca06541591661762a09c72f2823103c3d7540f8f7e2b92a05d40b1aa14fee3df93faa81b0eec1bf83b2a7bb10ac15993dca8171efc3e28d3ca8131cbc3d746a784961e3435354078dee0f3aa02c6eb0f51500e160830ea8030b041a553ff85821c1a9fec24b07254fee3e58d3ea7f313943a3854ca7ef48ac38353d187ea05ec9e853f58de617ba9f1c78b0e364f8a9f9c6c726154fc63a28bec833305ec0cc53a38f164e8a9f7c74323594fb638c87a8a7d71c6c20482e0a7d31c648fc53e784be1ada9f2c273064549c693883b0a7c710143d453e18866328a94cc74725314f7e16883dca7bb03143a383248fcb1f9448753db85d20e9a9ecc7df0fe149861c19260a7af11dc2db53d58e0a0c3a9e9c38307914f468d983c8a79f058c0a153cd903a230a42bc1030a6d1e1e42b8786a7970a7c14053c984e62fba9e3c5c322a94f1624585b2a78701dc2d153c182ea0f229dfd03720863e9c9dec3d3032d4eee7c681d71d490c0e1818706a7731fe43ed53b78e561af29dac40d0f654ece1f393b1856a0f2a9d7c74d0e0d4eb61658446a757025c07153a9858a0f629d3c09123754e9612b830aa6af13ac9ab53638c1e17ca9adc815038d49f68b586fd240121d643a88a2846b181c0bb823498cb18b49c14c39893216ca618c16707852c366188b0d26c601ec2f38c6b0f7e31a431086910d2a13648e68796961b31345868c3126c6161403f807b0bce08bc34c4b0d98721394586864f18ca1cfc621849f0b4a31ac9ad8c6924fa22fc45e87d7113a22a4493854d0b9a07bc3dc53a3880e1ea29d0c481110201929cfc7270f59124e39484930d694dee165834e91e31f5c4785269812a036a912c4e1244930c69348c30a4f318a43485269961a49e462151fd8236058409e4c31a6c631945868c4318d630c493487bf18d21cf49bd4c3198ca31ac39e8c4326c62c3461c84af093e1efc634842f0f7244e449289231242110c44e88a9244247f461886fd189a244431083d30bfd30c62d284e50a9a17340f18c30a73b162c34c5363a6c6315a9cdc2a9078522ae27285a511b62384910889f115617dc2a681e30b994e6631585b4a72f0d2c1a682c904fd4e562e488a911794e4e0b3812ea7230b2c1ec538fa3f217ca9c6c09501c54e2e314869aa3f347e43d45389892e16ca9c3c139270b20043e8523b8afe139c3948629247549f693e8c318b4a17dc47d84e30c0a30c49c1c72d0f59498e04a9262a703025406e537f8236064a9bec7ad0dfa45aa9bdc42f0b4a1ee4490922123fa1cb461884e30bde183c54b53798bbe) (q (ReplayFast.packedGroup 6 0x9400e96132b0a42fc07280832396136486090c3110203cc27d960eacab0554b2155e9805a596a09dcee12c963d4408d8fb5033a0544b299617021e009400e802d2caa596486184d9010604ecb2d958501de03a4af48ddaacb7012cb065659ac963d4408d8fb51dc2590cb2bc0f7033a05440879656acab3b84b258f5102363ed40ce81512ca6043c072965521861e3c86296578d0647bc0ea90c8acab039408d8fb5033a0544b0b810f020239d40239584aca700bcb22c4b32c8a594625690c0ac9f05b408595dcac9b51bc73a564bac9643042679058ac2700b4358961304c9592e7708149009200e4b0b810f005a00bcb22878f218a592485f84d50d6257241328385024a16d4a7b87fd0a3e376c92780f3218559262e18149009200e4b0b810f004e00b4239964b296e0e1413286a1090a21dc43c8883100259243ed564b8b860124b0b810f004e1fdc3fe88831002493cb24c4a12b4a039429f80c12c8f0734b0a55f58262009400e802d01ca020c0b7816d21664d4c80983ab04fa03a4afa56458972590e3c790c4ac83171c864563f82920124b0b802709b2135486190bf294e158c6ed563d8a8243228c9d193026958ee0b695b6ac2f00b4b0b90b30516423c142827eac730bc4a5a80b6ac2f1e44865802d050a585ab1bc7ff116e1762b1ac1fd297958ce13e908eabd706c4af58ddaac0f0694b035631899e12b2a92c2612a4a0992b17c2292c5b19b4864562b834a376c08196298a5a02dab13c5c121915896012801d09a24a5ab11c4811bb6588627d961f820602dab0ec5bf2191586e0ce9012abeb57d473a5619820646eab0bc28d2c19585606e8e74ac271e441d0561189f61404b07c0b71bb5583613f908eac17075c0e88f5102363ed2b04c0f30a0202aab03c0890155581625b84a0ac07052c0e792a1026d58061568082abff16ac85f486190c22022ac3c1492b36561aafec6fd0ac957ee0fd932eabf3134c04155f7810e039c06455f5867e42f2af9c6d72be31c7c3b855ef8d0e08a2af6c4cd095157ae0e681d72bd352f473a55e7811a03ec05b55e58a4602daaf1c53f0aa6430423985c7094157864bc89770105577e0479174a9030134a4055dd803a009404155db8036008c04155d98a0a02aaaebc04902925612451c4790931228645188a10ff64a74090800d0155575602684732741574e8b282c1283957460ed955eab9f162c968549f82a2527aae6c39923ad572e04880930e0d57263588498aa3b0a6ca8e55c78a860322ae2c1e32895561601c9584ab8700e40aa84c32b09570610094bcab7f11cc35f84a2ab7b082c93440ad810e140405655538e4a554aaddc62b0f6129865308a650c9a29b2adcc0fb237556de01f8103010556d62a895b38aaa1c1aad8c3e5083e241aad7c41128f956b638f92e4ab57155c2ac8706ab530cb419c8706ab4f044c0d488808ac712cc03d88770ac613ec05b55a58b8604daad1c113071a0482173c2d901590b7e16f86eb05cd509601d814f0092131ca1252b182364ac2ad0c4af096201ec01580deab3f00a406d4251850e08f4128559d855a0a9435b559ba866048a003c887249e001c25055998e4614eaacbc097065a037aacac1b523df08a48f78122a35704348d55593866209f401480deab2300f425f924eab1f022c0634909921235c40d08d7aab1b0c2c1888105016d02be07780aeab17316c20e8c96ab130524ac3c1110269561692787fd0245560e07d808d01b556060778089015155fe0b28238aafb149c05b528f847a4a3aabdc0ff066a0deaabcc02300ce02daabbc08d01bd55d640381368fcf03bc04487e6aae7067408992caaae3234443483cc8fc31f84961556f8d1a1eb2ab6c15f040608baab5c81510d555a609b92d30ba9559e0cf9566aacb0574ab2556781de02240e787e781521f9c1145565822e04baab1c72f23fd558601380b6aabf052c09b555d81a61582aadc221044e29a2aacc6f70be9555e0bd95558c6616942f8555386e21dd2aa8c7cd287d4bce1c1841d26160ae446d9181078d24fe212930b04e64bca49cc93d127e020a49bc9371272020aaa7c4d1093155361b782ad0ee1552e39787acaa93134408385230b4552560839494aa8f1f0c569554582de020c15482a50619550e36f876eaa83194c5924cd98cb23362a9fc2a504c954f624c85b687271e343518392a56f4ae495b553b8f86324aa9cc3690ee154de15683c2aa6b48040cb43c9918649cc1e4553389ca17caa98c08d016d54be26c876d2a5b04342d0552b8c9218dc6404c7f98fe18f464455298fc2175243ac8750af1549e37d86ff0695549639586b4aa47058c0a0552189e21582a8fc29f04fd547611f8260aa3704148dd5519859e0f62a8bc165025d545635e82a70d69544e0b491d8aa2337f484182d92191543e082810d0a6d215e0858856aa1b1c8c2c981030a71542e7358f3f03de410aa84c0fd24d1541e3b587650e0d5416028804f043153f6a7e83deaa0713ac30f85feaa030634a7fc3e129fb1c1430154fb82124cc2541c5a50bed1de63bc8a82a9f30a9413454f78b6e14b42da54dd8e422a0620687ae8ef32a043bc53e9a6be18349f44a81a9ba1efc54054f584961e1a3bcc7c514f91dde3bc86fb0eed53ce39185910edd497e34f925ea9e31d5c2a454ef82663cfaa76c1610285) (ReplayFast.packedGroup 6 0x591600090c50b8604ec86584c72c863b84239964920da1a8ca23c48510f222bc2ec48b58276432c00090c5098e590c7709617004e00bcb2290c309a257946ed81bf218e1a3428f85a3093217643a886a1288e22d2b22c13b2196000486296431dc2131cb0b9644ac7f432c86284c72c7d55267a8813b2196000486284c72c863b84b0b95490996430cb139644890f121c1c286a10d4609948365645809200e486486690baa54a445680f301da2004b22563f8072585c013819d036206d4af78fb51bb6431c861963f0d0654a2aa4cf512ca6591c86481cd00024314b21810f004a00742e081db03ce07c40f9813920263ed473a90bd01fa49a419f95490105594e09d90cb000243142639643101622dc86485c10bb1593e33485daac97430c0768e74ac8f3d4400090c52c8658f60879611ac4e04dab05c0f70ce201240ed888ba49e209411440018002222c860532d8a7e12a2445c4cd20b1000600090132c8604ec8658ee10072585c44590c309ae4cb47a8811b02c63ed4aee80e50202520473a87f12c1657d6a2595d78a8e4322996c0271dc20004809888b218657bc26b96430276432cb0b810f004a007401695a7265a039407795f501d2020c6ed81351cea05bc4048803216620e43fc8121070a0e3483691dd04c20bc4ada9577062a58441a095d6ac23135ca3d87710b3956cea2e934b2b654cb600090131116430cad380271dc257bc09d90cb09760134b2180392c2e043c3e88801265957be0d881b51bb6431caf5c1072af9569e0ed90c89117569c445532da65a04d2aebd08f0d7e09e2ad3d6170276432cb218ee10072000480980f72902208c0e695a71ea2046c7da819d2bdd569e0e6804d0276432c25d8ee10072590cb0b8001202603dc3e888012b4d4cb602696170276432c25d96431dc200e492787fd021e04841c283bb265a42ca445c04d2c2e04ec86584bb2c863b84000901301ee043c44580772bae42fcac281b50b56431aaebcee10072013409d90cb0976585cb2180f70fb621e401395d691173b8401c804d0276432c25d96172c86000480980f70fb621e4013888b2bba134c85f95d788e65844241804d2c2e04ec86584bb2c863b8401c80f7249e1ff43e88883021e00b435086a320da09941c281210362376ca5e8e750a8609fcadf908e911701ec44555a7ac822412445c04d2c2e04ec86584bb2c863b84000901301ee043c4458f512c365612445cee12c860004809813b219612ec07b804d0072585c3e88801111604c4016879304fe4d4a445d617021e04d4af595d680034324b1e90c12b4e3d44024813b219657a486184c502da590c77080392c2e171c2a0800109a642fc23984a11106222c3e894a7101603b4b22cddb120a39d40e694bc800315042e380492c2e009400e95b70106376c07280fd294e000473a87ed03e2571ab1ed5a71ea2012409d90cb2bd2430c262816d2c86585c012801d099a56dc0418ddb01ca03f4a538e750fda021c86481f10a8a0322ad3c02f2b4e4304b10c4cd0959569e09d90cb2bd2430c262816d2c863b84b0b810f004a007402695a7217e134cb0d808301ca5612ad3c04d02363ed426280392c2e569c6ed81a5011203cc9609608ab4f046c7da816d0072585c01381032c4258f4ad390c70d1608c4ae081cd1cea03b4a4087f12895590e770815502a658ee8628793216557a626b964e82773b84012963b027605440aa901328b64312aa4c15f02d64d4a09dd63b004a04ec862945b0f2a4d4209dc13b021e3b8409187ff116e00bcaa485dd097258c48605549ac8a42fc26a963b2bd204ec7709617021e00bc32f96432b86430c29195490dae1262b21c5cf2c8658eab22cee10276043c09185cf0ffa58ecaf496172b22590e072802729ee02dab1dcee12caa376c09d8ee1021e009400e802f024658ec072805f01de03cc0739013218639d426c964f010643140af96131ea21ffc45b85c30bb158ee09d810f1dc257a4b0b802f2c8a5612b09d46f21815746ae890c8a8b7136cb1d5459820e149ca2d917482773b8401396132c363d4409d9013033a06c40da8fb51bb6431c3c790c52c7e590c26184bf218642fc28f9458ac87052402480392c2e493c459962dac5a1772b1fc0e501ee51ac29390c286270e34092413b9dc2584cb0d8f5102765774b21810b218603940a480490072585c261924f11661a042ee413b9dc204ecb09961b1ea258fc6ed81bf218e0524024906d0072585c087802d00ee05b40b590c521660e3409287fd10560c4c126960c8627585c01780a3249e564426190bf2186147c34684990dae168a184c3090dfe0c4ab1fc14920da585c0878027004a00b4adb8103237605ac8ba82d521660b041c681250ffa20ac1269632ac37009408d8fb5033a06948098ddb02be56dab09c07b0966133c26c84db09aa430486190c5217e0554b098f5102362204b0d8fb4ac27136c862815509aa42fc26790c108e6136486184b300f6043c01385c32c7e220c40096052b4a14fc2a19646910300e4b0b802702363ed40d28ddb2b8202dc73a84fb2c2504ee77080392c2e009c012964b1ea2046c7da96530276404c0af9655110206940d48ddb218e56dc08195c1016e149cb1584cf1cea13ec86190bf2182584e07695d491033b84b258f512caa57a409d901302be594cb0b810f004e)))) (q (q (ReplayFast.packedGroup 6 0x9d2407c02701be03741098343101b0cf43edd47b016d19f6af190c88cf3430435f90ca8ccf121486180490296043c0e7955f100e04ec0948e7510061fe400080812c2e00bcb018667217e00f492784b52c25199e25290c70cce4322252c5b1293e3b82242c0490296043c0e7955f100e04ecb0b80f72c061a0c33e90c5218e57fc0c0c03d097a493a09dc00100f2585c013802f033e068c6ed90c7101a02dc85f8527007a430c07b813a8253043c0e7955f100e052c024800100f2585c013802f01d204a40cf81a31bb6431c40680b7217e149c01e90c30277060c9274129821e19e48644001ac2e043c0008119022e3ed47a880490276404c0e7814b0302430c2428e7501d2022c09490c5094a041c6ed8037033e1f6c86096412abe203cb018803100e4a7492780ab096a181c85f85b1218d1f6e3ed90588cf3022c074814b039e514440786352c0504a63ed813b2026121473a80e90002045c7a8814b02323ed40e780492c2e00bc09490c10cf2431c2d890bf007a12fc43e467981d2052c0e7802f034619e41148877103d04a609d9013090a39d407481812186000408b8f51029604647da81cf0092585c08795a50972201c9279591006e42fc6ed810702511f6e09d9013090a39d407481812186000408b8f51029604647da81cf0092585c08784cb09ae134486090c5217e5694ac88806890b06048618001020204a485f84a5218a12146ed87db100621e445a90c108e6579c25f84fb090122d6017946e8fb700040c090c30202129486281171ea204ec809814b02323ed40e7963c890b00040c090c3094a431408b8f510276404c0a581191f6a073c077819f090a58ba252c025003a05a426b8082890b04a485f803d0002045c7a8813b2026052c0249617104620943ef9591096643140b495dc82530604861800109a204a4aee41818276404c00081171ea204647da9617021e009c01780f7030606046ed8485007a42fc25280fb0fb64314341880d2c4e580a406c1a32c52431a3edc025003a05a4afc44a5890a00f485f813b2026000408b8f5102323ed40e785b1218e068c108892e890b00bc00081830276404c07b81171ea2052c08c8fb5039e0124b0b810f005a1f443f68801026a121486084a51cea512cac7853f062a12a413e807f26a604ac1e144a58002045c7a8813b2026052c024802f030603dcb0b87d1090a430408781191f6a06046ed8025003a03ec25290c502d2158e2668082894b043cb0b800102323ed408b8f510276404c01781830296012407b87d1039e2004b0844858002045c7a8810f0276404c0a581191f6a073c4009641026d060e25985628303067c044803701ee052c0e780490fa2493c3ed960b10022034412929d026a04dc0c181810452560405585a525e249dc9b9413b8002009401781650276430c24295dd2b6e376c2528563896e5942252c1191f6a045c7a880fd1cea078c044803701ca0124b0b85632182150cae384a50fe2431c3ef814f0b5a43122b1c1191f6a045c7a881e3006e0124b0b802f0ac643140a7887d8fa221de3f6932d2895158e08b8f5102323ed48648545094a16b486344a58a0652fa242c07b0002059411c8485218a01ec012801d25a11216259813b2186000408b8f5102323ed42439627022e3d440a7810f026e202c45b8484890f079c8644485ac9e432209dc00102ca045c7a88025003a57a40859625218a020c85f84b309b2132c86590c10b8611cc2428877027512160168883094904ee000802d090a1a84351906d02560992000d617021e009c012801d1dc200e409d90cb2c86000486284c7116a046c7da856328c2057c24390c30216589404190bf0996430402695d52b0a13ec0d2960e890f51842b188b502363ed409d90cb0002431426396431dc200e4b0b810f004e00b443e961b034a06a403d8ddb218e587cae0962909f639d485f8047249e1f6c3fe8879090e049243ec8b528c2057c2b1813b2196000486284c72c863b84b0b810f004e009400e958502460134023800900161ff48608e750fd621f407e8083099242fcb049622a8c322d408d8fb500024314770901328c2595c86154619dc222d408d8fb5202606742b1813b2196000486284c72c86585c087946109a25614017804d008e59348605461800216da2b1d60d218222d409d90cb0002431426396431dc2043c2b1961b2c3a55222b1c8b50ac6430c07b80f301da404c6ed95c11ce9158eb0690c1116a046c7da813b2196000486284c72c863b84013802d09a242fc239946d1bb6158c4419633094b5184252563380024314b06962dac3a4302a36c0e501de039ca3690131cea1fdc10080dd110614fcb0e84a0ac1b22d408d8fb52c863b84087960d0246527ca36961b2026376cae084cb2c95583607288b50276432c00090c5098e590c012801d0ffe22dcb0690bf0992020c0af962d2025583645a811b1f6a00048628ee1005e5834809965701d2430c73a946f899651bab06c7ff116e22d486480e500024314b21815f2bba132c8618669258522d609d90cb00024314b218ee1021e3d4445a9627098e5526b1b8122a8c31afcb0648b59ea2012409d90cb0002431426396431dc200e4b0b802d2a9243042e1963f2026591485f88b501ca040c07e810b29021f446ed8e7521861fc4441854328c2129c18a86bf2c65) (q (ReplayFast.packedGroup 6 0x4042cd50518e92139c497c7230e0d22d60c780328a0f1c64271860d0a0d22060af929690fb0e0c1db928d078d218639184e7265256a4415c0ff23911f969d1837f0fc9203e4078b331652191c59d480f901e33743278cfe901f19543258ce290130594117434dab8a04548c94345869a1c0c1a247f58d3e1cd447647dd87b219e637f87b28ccf533440e8929235917b607e9380894b040c243c08f23750abe70381bf1e0d02c63dd8ad2813f02c4163809e84a34cdc6a041819d4a456c2a1915282530444ac34017829251a2000c017218a177c00b90c5000204a403c933126a104a60c08017802e04a4b1641838e3e1ada00bc017218204a6000808120b1033e29180b8802f005c25c84bb218a1e3c8654017830604a47a881171dc2046c7da800100f2009c00b908f0536033c0ce81a9034a404c8638ddb2c56516485f88812185033e0948f51022e3b840008017211e0a7c859829b20da01340c1803902363ed403e96172b461fdc3fe8883249e432412884a108e642fc2438e75019e050a128c04d000201e4013853f0a8e39d406780dc802f1294859818302523d4408b8ee10002043c15782a720da0e340928001055e0a9c836823d02523d4408b8ee1094a42cc1c680171cea01e4013804d019e037406d874d062a14fc24d80812c2e00bc3fb87fd110620c441584a104ea094423983a90d4242fc85e8499067a139ca52855a855f129400b8e75000201e4013804d019e037406d874d0a7e09ac86582af0d7e129c44287f90bda04a47a881171dc2046c7da81a5116a376a2f6c18302523d4408b8ee1021e048a252c0171cea009c0008079009a033c06d831501ba14fcb0b82a5055a41b4865823d2951033e0c181291ea2045c770811b1f6a585c08782012026067406795852026000403c802701ee03bc25290c2819f04a47a8811b1f6a045c7709013033a432486385fd0bda2af200bc1291ea2046c7da808b0cf207343ee80e92026080c86490bd0a8e0c7c33380cf002e1fd23eec1cd02523d4408d8fb5009a060c08b8ee10072585c3ef87f12be919e6aeb81291ea201340c181171dc200e4b0b810f0cce005c250888511061fe43e880e901da404c861812302523d4408b8ee102363ed4000807d00f206a4118868d218d199e026818302523d4408b8ee10072046c7da800100f2585c0138667094e128435f8473219642fc15382ad20da42cc243924f0fba1ff441695a310fa06946ed4487800201e401380ed01ce121a333c1291ea2046c7da808b009a060c08b8ee10072000403c9617021e009c44288830f9e1f4423980ed01ce42fc243d0c32bca376a0c1c1291ea2045cb21412982520004040802f095a060a1dec3bd10c204d20c1d641218104ee0438182825304ec862814f0252404c000807d00f2043c243867d026d121e40588b7027643140a78129090e404a2acc729230d121e243865f0bad1296abe8dda827704a4809813b0d1e121e000831380fa01e411c418381ce02aa09dd0c3027605340a7963a83031e4c862413b8092000403c9617021e009c017813b1dc204647da81830626121c2528137100e202c4008181116e529c85f8ddb2c52431c2d790c50cea1752252c00100f2009c0e681e32c29121e189802f02763b840c181191f6a012400080792c2e043c013853f090e42fc2528137100e20043f9924f000e529cae2803b2182376c8dd80b71cea41b42ac85570a5e196e1788706890f0c4c09d8ee102323ed40249617021e06044038487026d0c4e017813b1dc2060c08c8fb5000201e4b0b810f004e03cc0768ddb1cea52f48dd95e7039a432416a873109f604dc4048803101620b443c886f0626423c14d82a120a241b486582c101be14fc32d90c72c5242fc3518483002e093a189c10f01da39d40798ddb02763b840949013297a073409b880b10de22dc4048839040a42f4864802f030604647da83af062614fc32d90c70b5a593c8624313800201e401391bb0102585c0179577062a0b0413c9175054e12a433c413b8252404c00080790102585c087802f02760c4c07980ed1bb639d4a2e9577039a081418a8137219242f44048803100e20e43fc8887101e423c1d78275002e12a486085412c090c4e02486671006201c3fc80392c2e0c4c927467d839a08ba189c001021e1314189413b807201240009617021e19f409d8667249e200c26287f90627432c15382ad062504ee094901301e603b46ed8e75027658d47da413b81da39d40798ddb00be19f441588870a7e000403c810f004e121c09b880310161fe443790c90cb6431cb1490bf0276203c847413b800201e401391bb05aa14fc09d906d054e58e486585592b7e430209dc00100f2585c013823d10fa093c85986a30275196e33185ed0cb522d60008079004e06a48dd9639218d21f61c6824d05aa46ea407c001021e0a7c14d8313a1660c4c836467d900e199e48284a5839a04a48098001090b01f403c822e82770ab486541298092585c087802f029604a47da81191dc200e409d90c301ee060c92788072ba104ee0948fb502323b840a5810f004e569caf7959b2abd04a60a58049021e05cc0e7955f1006201c3fc8887025239d409d84852186199c02f880f0a7e154c33e90c9218242fc25084a50022519c863480f81de376c10d8131000201e44074877847a) (ReplayFast.packedGroup 6 0x58e636382470d6d589680e8ee7033a3eeab0dd6252c362eb2b1bcef31f8606946f8563598da10945f95633853e09f2b17c7010c0558b61519612ac571b246a75629a2ca589e084822eac4b0d741a98bf0ac47024c8dd526580f64992b0ec051009e085ab0dc35716bd489e913827eac2f56fc1f056158a6a14e4022921eac2703fc1be518d84b64632b08c6bd2a2a0982b07c369242548f63a6923cac1b0b2c21f83e0ac17139c3919329299a14e237cc4e30df2234493988bf2361581e3eb85f2ac0b21a44358843102a0b8c23681c6ac07023c05d55ff8e4a1dd2afcc3b10646213442e53a585864e92988c74106ae4c42069c0d30ab953f60c694fcabeb045c09e55ef8d8e0d443bb55e989d617faaf2c4f50bf5578e12b8244abaf1d242b055d58e4a5746162830aab9356fca59531184e64c44acd557185721d043cf9570a6830fdc1a982b32681571e38a869d04960acc20188ed107a45faae0c2c10e4a1c1a91bc72509e248daadfc029005a06529c7c4e30c1a4e3aadcc3550566537c17154e981760244a7455a7908e246aad2c7972b471a3c3bb52a98b2a4aa2acdc6c92615565e1c083ef2781535e1c083ed29ad001e25c8006a3df05448f7554982aa5522a95c4b52ba90ef60a683bc9157193c45551d589c647522ebc4b90bad186e263861a869b078c1a646678cae199a63fd52b18fd1f9e0cf87e6802b03b400a53d18c224f42a52c38329494a5e0a792969103014444051918c4e4642173c0f105cd565626095beab27053cad240ad81da02b2ab3c14b2acd561e07f9592aa9b1c94aa6546581ce5192a57c28d295d514e3049452a7f71f249fd5581899e12a23a7c2a70e9d1f7620687dc813f13b404f557d825616daabbc4d52b91534e150827e849b0a1c126525f8e7e497a9f7c65927dd24160a4890491e7010447948d985522362a66c08d2b710a6e14d94d2a97f03fcacb54a981f655da9a3c4cb268d47d626491f4a3c7010c8f154a78e9a03641a754a5856a10d41e3549f83ae076c744540386d2500aa36c64d0be551a62d291eaa8cf49dc1e6545b8b3e1ee2460c2a91181511e15182608baf053c23985c3288d174e47f8859076101862e980610bad512e08380bca52f170c08a813880cb081c9c04007809a170c03280070006201c09c51878092053c3ef50c18d6a098a7b9c08100f60dcc3a5837c849f0a34351823d049d3d9e3a4837a918b03fc06f959726a921ee3a487730fef1bf42b047eb8e9a157a3a7c6b104c9186e14c815b0fbd12ee3928772801700f443d87df0016120209dc105090d048e07f926881971c0c382856480af032c25d8f67097a3dac25f8f6d0fee1a247b7861b1b2214143478f312182048c7b8865f00ae3c8425a8f6900c2017c94b822910424a7409d874e8c37048c25d8f67097e3db425e8f6b0fee1a3c79886891ede015c79084b51ed201542608f730966041c8c38eaf036a186c3a7ce412702082c22c8f648c37017c03084bb1ece1fdc32f84bd1ed612fc7b686891ede1a3c79884b51ed2015c7908f71020e4a5c25984c11ee601548c38eaf2b2a003408781230452207c41087ed118a031c18a81070cbe51ac27d85910c3617ac3a787eaa30f041c01f816901060a9c1559186824712ec7b384bd1ed61fdc02b8f210afe162c091946b1b21048e25d8f67096a3da425e8f6b00ae3c8425f8f6d0fee1a3c7988f710b164a5c2a98e410a7e1a247b7805f2182048a8c3c107011e0464a3591bb26ea51743f5c08f2376145c3f55175821608e23fbc4bb1ece13047b984bf1eda1e547ae87f708d63cc27a1c1070a4e51aa3fbc4bb1ece12f47b5810b097e4cc47b647eba42a066a091c50528c9015e25d8f67097e3db425a8f6909823dcc02b8eaf008205a406591cb055a0aac7ae84691ea1015e25d8f67097e3db425e8f6b00c2017c08980cb00ae197c344868f28ce3dba065c4bb1ece12f47b5810d0216512a02bc4bb1ece13047b984bd1ed6015c79881230fee1fb406584bb1ece12d47b484bd1ed6017c2a9918701163902091c057293e3cc2065d52f22e9015e25d8f67096a3da425e8f6b096651a47b780571c82154ca36859b0ffa149c6c881a50195015e25d8f67097e3db425a8f6900aa13047b984bd1ed6017c259808b00ae516c6c881a501961fdc3fe87ed0fd6461c05584fb0b35032e08980610245015e08984bb1ece12d47b484c11ee6018415382ad05420aac7a18f5d1e923d441c6823d00ae01663fe812480af022c02c80570fe6006423880caa8d312ec7b384bf1eda05b408984b51ed201542608f73097a3dac030805f096606a409187f70ffa1fb43f5946d1c82022c8c395d92a5e3644a348f50a8db1fac25d8f67097e3db40b684b51ed201542608f73097a3dac02f84b30aa654bc2cd8f5109f6581c6c89469ab6e0ab42348f5ca8cf3cc47b881d52b294dce3479372a8c30cf4383545d8df61c0c18554598eda0aaca28c10d06f9512e798917588da3d4225dd1751ed212e47b684bb0f1e3dca9b9c10b26614d4e08080de819f041c06751878a7e154c7b891871c8146ae15591aaa65b027404d8706a52f07340ef8e410aa64e028c9c1072bc9032e02f84b30632022c99680caa30f07ac064517588ee12cc25651538062098a860c1b103723abc7b785ad1eda12fc2d88f66a17f))) (q (ReplayFast.packedGroup 6 0x46a63a191a8a9cf1b1ca7353f78e924fdaab4c14f2ad115ce2b98548af1316cc2da84912f11501ea0385f6ad631c64b5848e7904e239abcac4990b715e4e380853aaf2305d459b578faf1e070c0dd8db8af1f41040db8e04af1b1c9427887490b124bf4972855b06de472abc5c44104295c16bb9864d2e095e260968082aef71d34bbd57878cae33f2bc2c2c10e960da41a35783a4e624a443587d70b4a19243dc86ef0bed5e063a58348aeff1c141a453b9a7720492bbec17b27a55dee06c8348aef318942fe57778e424bf2bbac17b2c9b183cb26517dab9645f2924c74924915dce3a1864d0f715dc63a186530f715da63a29768aedf0b041a4576d8dfa1c043b8535ba6b621aabb5d5e706910be617482f90e0d5da63a18bceaecf0a9c95457658b221a5aa75c2c529d55d8e0ae8140aec3100c15983552ce95d7e1628372aebb1d2c3b7575b8e9a4a42b40c17b166921863a48860aab30e0c3ce817f1e825a04aac57598e4a1dc2babc3c724db49b43d457558df6522c29d84d10b415d4e15491e6aea31cdc3a18ce4ae9f0fc4a52554d854a5174aa6574d84e6219c42d83b0ae9700b40c9574989b203642cd574780f203449cb53f5922a243c48088b927e949262c09248ae8b579c1865405a3021f54a0283c6ae8713642cd5559aab20f3ab35c79f056a46a6270966a923f1bdc37991a9123d3d06219838302fe3d02ba0c40d07b21bfc540573fa65a066ab3cc3f1056a1c44b3c573d811e587ab9dc7110e1e2de2b9cc0d90e9a5cde91e870506955cd605f834eae67466c466573183be3a2ab56c4e52d595cbe381830e8a97159c2a546b58e3e1ad2b96c72506195cae392830eae5319245965587853a561aab8c69f2ae15c9e14e8376ae4b2b5c10e8b44ae4703a4114571fadea5c7c54e57218e5e10443d7571f87d62b52b8ec0bb2c06024c300571ba89658ec3ba57198e421eb2b8bc429084630929f2c2b306a64f9248ec91d10795c560538df4abeb0574afa571388522a4ab88c429085a2edab86d70d07fe0ff456a570f814e370422c8e04a7bb0d4c9ee48ef8d3e1d0413988eeae1b2e7c2008a74ae1703641a257098cae33dab7ed6e3173a0d4c5f24bfdadfa2ff41fd8c94adeb10041f48c94a89b5bd4a265707831a5832aa0c0d92651336666c86572a81336666c8b2ca3a71d2c8e957058b3e4d22b81c42d177d2c965929701ae0219643288cdeae03348c3278ce8adff085c109809501bd5bf61f583e5182d2c965a28b350c9a2c9291fc74b247d57063a595c0adf7107c5f456f9853a0dcab7bcf730eed21864309316adeb0fac1f38b9eade71cb454056f187ca5bc28f5c17b23d55bc61f48a86addf10041fd8a86ad8b5b141f056ed87aa1c1ab05c5812c155bae21083caadd31c8c2c0967aadcf3a647bd81d720815b962c084e70a6d32fe38c8cbeadc70d741ab8b58adc305d47cd543582220524a1a56dfa70a04dab6ec1bd1b3d5b6e20793a8adb3211c46153ff87d20f9c53a52918e5e4ffa3e7c7cf02924a42b6bc04500861af2b6ac0fd23915b4e20f8afeada308fc18656cf89d614e2b66c69f0e7e139446856cb8e96111ab64c2b306a659d2b63cb7f06a62f32a81c18d2a055b161628418acf359e41e656c38dea1e0c1e356c182fe05d456656bfad2e42da241c6a309055af610e81f8ad7713143ef56b7ad6e4102b5cc1a51b815ade1e99034ad6b1d342b056458afe59121eec2cb087e0f72b59c24728a95ac627088d0ad5f078c75352258e321d1c91256ad8e8e2342b55c3bb072920de382830c84eb09d441b8806ad53020413e56a789c6143247ac42511e95a961599674ad2f5a5c86948f584e623d2b51c72b0d715a862278467208104860898120a86b50d409a569f8d3e2402ab0c0772ac11f4e41c87d2ad3b13c42ff569b89e248f2b4cc17b2d295a5e228901cad2b107c15c83caad271c5c3525691883a4f4ab47c0a71bf55a3637b83caad171d342788706ad1307fc117568785c6071cb42c81510895a0e45c85f4ad03219c2fa86f31201595e0bd8b3aa4230c8c90886c2aabf4e14aaf4f418f3e22f4461890124e61bd41e748ab893e22ac92f4e6da0d639b40f88f40abc70b0caf1546189ce5184b2b567f87d20f9c53c567d805600bc0c9567b89ce14e2b3cc78311a1474639191d0acef216c9765675814e1c74171567380fa01dc1b9567189c2143ab37cee31f6e06946ee566d9dfa37ec0d89034acd71c74468566985520dcab33cf3b03e2399ab32ce5f1e6207c481b5663837a06fc81a447988f213e2b30ce691e7a07c4833549f9cba3dc40ef8e409cbb076c0eb8e909c7f38fc8158f2f03e2397271fd49f1ec6077c71f565f9d563b5c0f88e26acbb0b1420583deacb7102c9d4565989ca17dab2bc57f0ac12be61fe8af8acab0b2c1ee452f9dce3eec0d28de48a37146c29787068ba71a7c13985d2aca7031473d56519f8640a40cf8df0ac9f5074b13564d89c617d2b25d5cb016d5926a2a8a9aac8f56340478310ac8b139c91e563b820a02f2b12c6fb0e0214ca92ac72d24a919e633c83dea6675894b1d81b52665463639486b5231a1adab1fd63f20254876015921cac8710fc9c856419f2e06ac6d9563f9bb6067c7da563d80f601fc1175333ac7606a47cb5323a6664c8c0da81b91af958ee75d81a31d91) (q (ReplayFast.packedGroup 6 0x493a066d61d039a3a6c0669321099a020c01084a8819b03340648315010e20ac1b940af904a222440f87ed02de44f40e682a90a7e02bc74d855d019213340438083007e381a057c53f05525fbc06c913306f612f43a8857a806b086cb0e81cd2fd20aa401a88d906f60df470382c105aa0bf407786b9227e135c8f38f0702a208a4410929d015202bc04384fb1d3656d42ce46b981de07340ac87e704523f7441095cd253a3c1c05480871d36081cbf38f7c806b086cb0e81cd2fd20aa43b5876d0ffe44fc01a816702c24a847834035843658740e680350b0e134489986b92fd63c1a35cc159259655cc08892c31fba3df4458806510465c8c74d4035a286131c0ac8083008a010c01a803f22661ae48438e070d4624ac14980ef0fc11ffe3b691430ed60aa426b88c123ce01140218035007e3c1c89986b9210e381c0a886a3098224ac14980ef11151ff610d81272c3a116423690d508d6440c23291152fd20aa43e286850d0e44fc89e816f09ae04344b48082824f116423690d508d6440c15481270f8a0884342868725c644fc89e84d7021a5782093c45908da4354232911508d6440c1548acf2fd25fb47838151024e01fc03b816102de3df489f804902224b2c89987fd22ca59cc7b3801723de1ffc0eb81cf116e3a6c7ee85dd27020cb4ada84c322793d9e391871f0ed21dac24c9143227a00c4ae182630526421a3fec45908d6440c23690d508ca44541548acf024e05847be82d505f6381cab38fdd05fa5fa497187bf0f863d9c3fe8a6b09a6075c74d4f67881e54d2567c0ef2b6620ae17d8e06824f116423690d508d6440c15481270785134e07f882b1ece0382093c45908d6440c232911508da435415497e92fda3c1c1c28397024e0bf4b9084d3021a22843fe837b0eda1d948a1882b159e5fc474d48a18f861f2457344d3a4a6116489e8465222a11b486a82fb1c0e054423591032fd20aa410d88a1226601148fb8ad715ca25ac34c837109a623028fbc7bf15c62b544b2837125a21a623fec369281e2b8a093c45908ca44542359103072e421c1c2846d21aa0aa4bf497ed1e0e054410d87fd06fa043407f925315a6049c8fb525388b244f423690d508d6440c23291152fd2086c3e1875715ae47de94a91429143140425e88a10afa1f0c3e48ad7155e319457347fd872e421c1c282a92fd25fb4783815123ee043407f81270f22450a093ce9b008e44f401c8293098a493c3fe8126a3ef1d441cb9087070a0aa4bf497ed1e0e054401c8373231e1d2c70391f71d36011c04397f124a6450c1498acf0dfe1c7c3b5834f2fe644f48ed84c50fbe4a1c3f493212c12132489952538ea21db4929913d2266140425e88a10af92b3e84386c70ede1adc56757f180a224c40eb8f7c959f5fcc9548083159e1344bf857f3808a2554bf8c6a3226547de3a88331065a42a402582872fe256a49a59345227a14fcad591f722715fc63a887210ed21dac20b9143227a0f8426293810a7e4a1aad9c0e501ee03bc074837306fa44f47038e9b065a1dacad957ef89a6011402780ff11815fa615497e91e0e5fb60b397eb87320f0abf4c19d03623f7470397e585f604ea950cf7d0436073410b92a106720cb4bf297e92fce06c4a668e06afd303dc077913d1c0e51eca1657e7822247babf2c11105f6381c07781b123dd4a8610d8217039a3df4088814700ee5bfca0e83730e4a0bec17595ab1c0e44e407781b12542564a971c45908d6440c0b7913f0d0a05847be81671e0e01dc23690d50552119488a92e306e60b5417d8e070362559c7ee81231d36075c53652e388b211ac881816f227e1a140b08f7d00ee11b486a8465222a086c971821d03ae073c74d8fdd065a4e0456b86990b1256d417e9164a5c711640b7913f0d0a119488a8b450d2a18ac5a887c9169e0f0497157e3881e51f2bf0c4e30e3a029c28684bd28355f7e0c685fca77305948ec411382aa044c9dc5333817602f4b01963b2876009c03b812f26655f76082837cafb736d40df8ecaafb31d2ca7957d789ce160429957d5881a1ec2be9c0bb2c060b441ef57d1804e5f3e03b812eaf9b1e749bb85a511e14ebe16593aeaf9716943239348af9305ccb0657c780fe08e2be2c61d0bf95ef6434886b11221f5c40a861502f6138cbde85f30ce2071aa99c60b0c6a54caa0dc60f2835532e2ac849729955d163a582c106d25d12bb5c74b05820da4bb5830e800755a40019528af870fa41f38a7aae8b5d141a457c18c8e4fa2bdac7232f69234627188d0aa9b0dbcaa657bf87fa5b22241c4c10905598e0d89662ac2f0b3cb0b567f87d659fa00ac4b700295b9639196e48d4f1c5c35351cba396020c027855c8fcb1e2c3f257bd89c6181c28657bb8e461dc2bdcd6ff01fe085a993d32720ce3b5c0df8dc2ae9b0e0cba6926aaf6f135c2cd57b58b221dd2bd9d4cd241a5b92bd8c5810ab55b5e39396d6af5f029c5c257ad80ee166abb3c0d9233d4f061c18433278155662199558a8ff1c94ae082c125de0da49a187710eea5d9ca3f54638222518abd5c2731a9d5ea61f483eb15cd5e9e53d9721151d5e965cb972118255e8e1b48440af431bf43d9579f8e0a5dea25dc36909755df61f4977caf3b0fa41f28a8caf3711dc24c5407a3024884a0355398e4a1d2ca9c57998e961dc2bcbc7490abd) (ReplayFast.packedGroup 6 0x3e24c53c4cb314b154c2ce5587ab56561ac51c42f08422f12c50c2ed274d627e3df8aa2b13b159c348589b8b8204540f39568b1330594118589787060f3ac4ac4730941624e13a8134b0d703fcc35589186321de2944c5c30ba915e6261857925121752c47c1152ad1623615691e6b117154c8fa54638292518ac44c53f0c822c9295bc53f0c824adac43c7bf158562162e18ab0b1071efc55c588182062022c3fc60b30e1337ec3f8cdf0c22339ac3fc6170c163382654d87f19561844654587f8c1e186467052b3a5664adaafdc15f2bf561e630286908fdf1fbc05458778cbe0182a29d45330f261dac3ec16522e961ee0b291f0b0f3182c3078cc4b0ef514c56a8607155961d6293944a954f2b2c3098aa6b0e7185430b8cbab0e333dc55e861719f961be0b28103047161b604480f1015161ae19a95bcb0d3040cb44c16b2d11619e07e91ccb0cb05acb13586385f60dd2c30c3012999617e16e824c976710a45d9585d809e014c1a75837884e107458c52e7a5ce105ab92d8372e49616e07e8808b0b30f4c20a56c18e1a1c4c6a35657ad82595c5365857856a5d5ac2ac07f01020f0ac29c5c32a5161461549450b0836104669584f8212524257fcbbb084e2bfac26c7cb14b960b69fd982cae671a9cb9994d6b0970414aed91bab09318746985847a5de2642c22c91725ba1a9423f92da8f0713943c1584382be08bab15d62b1a9161063e48cd4b07f01ec03c86e2b07b18cc692583b8546098ac1cc7c915c9152e3a5854ab06f08841138a6cb06b188c92884eb0e4614cc29d8593090d4566c1a86870d0a4562c1ad0630d024172bccc36d2f3160ce37f87030ee160c60849668a50b135c942582f907e2122c16cd410f9a3542b62d6c507b51fde37d87f6b0571f144be49ad936e1f144d64a2194821f14510582992d2102452c582791be2432c12c6df0dc2020aafec6fb2bf9608e8ae8ea70a864552c10c57f0ab9495e3a48055009e139c92b5231a47a48c2c0fc4cd09ae156abf9d23d2fe65d9a35fd06b0d7e415ac0ed5e5233a17f22a5c72506d24a043ba80bf0a95606e2669523005e12a2c0bd8170c7a192468f58179a0a18dc67d581388524bb263ccc793026605c93e8d150c7a194c69e91a319e1605e6a88d173032605c5a75819831a5de2c09d8130f7e2d3c68b98178c7e195469f91a319e560560538cd2b02731e40c69811af8a4fea63ccc79301f328c3df8ca098f3328c6418653105631e2c06c7cb1699602e05b80bd0e4a572a2b1c0550ac560261f880a726b64ec61f893b0b00f09acb9a52cf89ca23dc967920aa6c718acbea432789c64d8a066c0cd0fe10c8619386f106410c8e3a08322b00b086c34a58038de259d2c00c71b08121ea2930c43324c15ffe27297cb26ce1532bfec1b11be94f7e06d926927bd5fbe0e88e9aa80f1d0415c97ee879f19242d29783280e0f3c49097fb8de21ee2bfcc90f2fef22e4b2656598b4a5962b5ac4e72d695fd68e2859aafe7132c25657f18e424802bf7c32308d25d32bf5c6c724bd5a9ea6b91832ee15a3621186490b4a0fa40bd85f72f065a323c1c64f0be514463c0877b0f061b9a284c5110dd21422acbc7190c1a5a9a974c4212b2d0fce1f9871b056a21ac48c861102f61ea43bf83cc864710c4935827325d20c8abf4c2a704c55f9e16783e0af63572c05a56f989c65be2bd4c4e9193d5cde745902f03ae3d92b91c2b306a623bab7cc60f0be650648b7520b8e7e482ab04c77b0f5151b6272946ca9e3186438c93a2a57b1d1421687b890db1e1421b886d257945de21c86590f711f8e39f849f0d3e1f8c8bb920f113253c492f56018426025410b55b3af522a8c2008ca48b07160caae52b5a5724ad2ab9c4e72f6146fe162840b237d049e0258126aacf16940bf85f6a5a31a7496854038e4a500aa9ac5150edd5486176951aa9831dbc3b8810d0b35516e3828532a81f1b1c924537f81fe0cc4b7c45ed83fa17b2971c64319c54b4638b9298a5971d2c950c3692f694a563828557069d4a3e15c96aca50f18e47d352538e921624a9052258e4a51743ba5111a22241f28fbc6c924bd47be30c9224a33f192c9af516b8e9647427b3c7690e0d327e391923e993b1924a2d88fa99371b5c3bb4c91812a4dfa567c095032524ae084837c9163508400b488b8b2214d241ac4d92c01207e30788348ffb13c4bb3457b8ffa324440f91ff193e207c390857a906b1c7405391d4905713c48b5481f903e3272412c6112f95208e30e85fa904318a48d2481f8f7e327a3ffc0d9247a467c2c284ac8ffb1f1464f47ed89a253023f3c16d0106133426b855c8fc303643a6810b02125cda2bdc7c319350ca6014802d033508a614e8243065209f2093c287251d004e4028835002502be04380c6806b11b422c846508d6086c86a9103222a5fa409381cd0ffa00d40728105021a03fc703913d1d36085404395cd1e0e0544114881f10421fb494e80c92c1214fc99091f5226500d60e697e9006a44f407b80af227e130c0ac82291046033645885dc815f086cb0e82a9015e3c1c2f191e6815f05bc89e80f7043658740e697e9055200e40a88229103e208c41287ed015e0334bf79133097a15ec26d84cd228644e4a408293051a421c85483970d730bd4a8e457babb6020c06f80430662421c85482870096))))) (q (q (q (ReplayFast.packedGroup 6 0xc6c18c90a6930f39fc73883171d31184e3098d410c2a2b9a309c6130c322b5a4bfc71105660d5417045c58b8a1b124bec02b005e066a4bbc40b073d25a6080947692bf12fc2404959a6ea066a4aacb45161210d45894951841247f24a3c14f026d25061658346927b1cbc184830f0482099235bc71f0dae1ada49bd77d24ee593223dc47b2c61011600d805125a9010682c9522803b00f428084bd2741006e00e80410036011498648639c563b7418f8ee2803b007400d8a588df30acc1f896750fb249aa27ec54721bd0c8e280913285a716942fa4075ab4e45fa039c41d2e9901c60d8819d1b4101be3d6872f0825010e15c832280431e349fe401d8036218c518801d134a00849b08a1d13ce282c9bb88bf1086010c4db972112be26444e689692f865b22021c01b004228749b089e710c628c45059377118649cc45f88432dae290400e89a52b624d044e69413132100fe139920a803f1e7437c401b808625dc3e1806f003625dcb6b87c50f36007492e83e3003e28844cc89510e8a008450889fb09c6465cae389c9282625f200fc86312ed006e00d803f003e010a01fc9770f86261cb9089b4803f006c4bb801f10c660aa00fc97724ba0f8c39087ad0036007c38a869d0f360074b909413132a26b449e89a90e8a188415c86f91355007e4bb96d7135e5c844bf401b85a625dcb6b801d007e0b54970804300e2006c4ce8955135e0d4c00f404392ee1f0c02189dd18ca2942021c9770f8a010c9b089d0808753844bb401b92ee1f1400e8071003601cc00e82d525c225dc3e2803f0086371405394e112a1006e03882d300ea006a169c977003a10b44cb895f132901d600e89770f8a01ce1a994e1133101c64bb87c300df218c528401b803a0b54970897700e201bc01f807300ea006c49b8995003f029ca6e84411bb9006e4bb925d07c601c4037807300ea006c49c895929ba251ca03894080370acc3a289770e421c5c34e801d05aa4b843cd803f0036007c02297bf014e20f46ef8ddd11da13f435184df1bc237a43b0870707a20b4a8f5c437057247aa8cccee31bba06c480a50d98a064362515c5f90335289ea9a94c093fb09ccc0949b986fe467a00ec01d14565b5c9b0802110c628844fd87c50f8626e44fe89d11422289c2d284e325de60ac4a880a70c1e46642f789ad1186537493992f1139128ae00e897792ee1efc515519980e200fc0218073070a092c1dd83c31b8d29463e28a2690c718ac43149fb94a227f431b89fa94a318f43248a1093ef09fc1a249c58c3a18024c4c049270d0e4e1c9917a804301040229334803b01040108045003a271496d85b914621814312862314b225a44f387191312611c96f80a7305229043c487a9122e22448cc89f709e25fca4c4c9c5008a01042dc862514b24b6c4c48a30938b27144f3930f26c229624e2ca1d008a0104505897714624ddc3eb8919117a13ec4e285a50f3a25a495189b70b7218c446192730f9a5c84528899129ba4bc44e652a386fe53c452c96d71482467e34e92a292ef011402092da803b282c4bb801d10c61874314862b12d228744f38a5902ee192c8cf88c3103a27149c7c4272d7908de16d9074803b28c44bb822100e201bc11b8a0b003a04f44ef89c4a66b18942dc53079da636fc0d28fa2a4971c649c7506983d6078c79f4f819cd6079c71d4f4f87d65e7251dcf9d28523cca4efc63f29dd0f261e485f093af3b54b5c8fa493131f1c52849818e620c324bdd33520d1257e2069306909f35ec766819f1d7d1fbe38d98568ed7021c07387ef015d1abe029804f0e0a1c041a746ad8e4218843d6429f8096011c4278f4f1c960a7cc5596a91b3a629435687230e52478cc588f471f261abc7ad82d91312260492586a31f1214847c046af81fe5c9a356c29f109e1ab438f95870d5e3e240258f4f314a0a7c356871f23c63d1cb548d9d0a0225ec4eb82d90d463d6c3b48f928d5f012c7a798a5053e1ab438f91e31e8e5aa46ce884f09961dac3b3979b1eb63e4c7c082d90d462602356c0471c96213c3568f890202629a356c6ad1f26492c4af46ad94766294b548d9d31560a7c0238e4b00963d3c15086ad0d5e3e047a3850112f60b647ad80ff06ed257ec5296a91b3a26244ef80a712bd28eec5296a91b3a012c7a7884f23c662c47a38f93249628ec4ef86a3315a5e6c7c058a5ad52367414f804b1e9e213c39887250e5662c47c998a5099662b47c4924b13bd629614f872b0e4a1cc40238e4b109e5e6c7c098af1f120404c5258af909e012c7a7829f0e4a1cacc588f930e625aa46ce924b0a02277ab54d8ab053e011c725804b1e9e213ca5485531f1262bc39883050e4a1cac7a398b11f26492cb548a3ab1630a8426786e2b15f011ca668e4ab15b132c2648f890a023e02c55c0471c96012c7a7833f1efa0cc422b8f5aad531a8cac3cf8109571324bcd429f808e392c0258f4f109e0a7c03d958706760d0406a84ab0e0d561e14f807900960a047a7524bab0e1d6c7ad429f909e012c7a798ab008e392cb5495ab048609f414e829f24955aa606f802b00525aa425458ab808e392c0258f4f109e0cec1a095ab0e0e45b442758a9830a5832ac3c751008e392c0258f4f109e03fc14e833106ee62a48ef9586b1531d440258f4f008e392c198829d01fe0ddc42787310eae) (q (ReplayFast.packedGroup 6 0x51da455c50913e21cfc01e803b0d8e276451e8a1512e6280c24f865524be22ac46d88e1142e232c44f86a90dd21c2c38a87170a9a292c4f0898b018a474c4cf4a23807600f496e88df0d524c2c38587150e2e267c52589e12596262a50ac9d9147a1b1c4f88509142a2334452925f14052856363892d007600f4354870b0e2a292c4f086e10dbe1644314869b140308ac116808293b31b5c52587c314ad26f608283768fd75dfc3f549b18d8e1b024c1c6d72b59255e21d94ee912b195c8d64811806e00f4271860d0a1d1bb601d803d0d921aa2284d6a1148a1bb450a8a470a12288c31097190f86290a284d6a1148a255c2848615102114263768a152d422914284936f13b1142652396a1148a1424409898307c649743e08a428a131bb450a96a1148a00dc01e88910a1215d444a498392ae00dc01c822703952256bf88a428ddb5a8452286ed12ae183c408d36113b11bb64ab86ed10220ff44c14811ad422914376972107f226c2376c03700721bb437586e9112a15ec0bd81c9102222e48cd85f50f0a0f3244ac6ed112a260c38e89bd13b1225637687092d42504452246ed8dda1df4b508a45006e00f401c89bd13b2138c287888d112a22e440b88470bea5dd40e581730af628044d8878d146e1c9c8ff822714452806b508a4500761034b2e898307be0ac48bf49bdad424d845224787806e00f401c84970ab238247848301073a5844014802d2f9e471a376d6a1148a00dc01d803d00721bb40e4881325ba2244355941b146e27649b2862f092e15647048f091fbe0e748ec807726b91bb65238a0102e605ec2bd89bd08521e74b508a450076169432496ad0f721bb43c3942713615ab60bd857b2d42291401b803b007a5ab2b58c42d0b4a5c12b56c92512462244429941b28aa2764b7989b0ad531e2ca2a5671806e00f4b3856a18f7e291ab4bc03b007a1e2435553d9a7b20322b3cc3ad2869594e0b0820302854b060788289258261b2956c49f0e7e191c27285a5255a1522942d45326f6348200dc01b250958c600d98248ac7006c2b15605803660723f3c01b0fcd573e00d9788a397006c8e553f780364fdaae3c01b2f19467600d919ca31b006c8c652a980364aa2440c01b1101230600d88c0ab73006cae751ab803646aaaa2c01b2a894a6e00d929a91fb006c47e51c180364702915c01b2455487e00d921ea3b7006c8ed4033803600ca041c01b0105569e329880eaaeb053cc2950db8e8a327286cc1ff2aea20240b282332c4e01ec03c80fd0216177ca6c96cb2f6a1dd437f95a704fe0d242234ddf9bbe4364873850121b5436628290d89bbf37946f084ff1bbd569e01895bf093218742d9557583fe55d407e81092d96110c22383d707a6561e1d291b9069155d6aba9689074155d60ff83d3088554d6034822eaa5733743de8cdaa9df09cca775509afd21e5a27cc09d09f14b663c492d8a9df482ca3bd2192ee1518614093cb05421e5aa14c69d0f1a0dfc47f532b84564caa93ac01b09ae49d2a03c14d0269486e39d921a9c57077c71553fd8c8e5ffa093c03b024d4ad632f92b4a51f1e7494753f58e4a5d129c3c7252ed522d604d88b4933b15ac4ce537b8c1661ca9b3c429306d21b63a2886ca2ef1d0c8bb458389ce160a94ac74d252922ae39f88aaa66b183cbf049b7820226da988c4b531290106266804090ef0a1c43b530f8206524292ac62d24a94c3630e97de815f039c057429f80920a7a977c1fd2a114b860b381690f2d4b561fe9604a58b1e7cb3c52a38e9a518290dc7112b711f963cc87e4a3fb1c04baa47398f3a4fd22b9c7390ae546a63cc96b0a1bf1e6c8d450598f3a5ab27c2d6a12d2d3b8e2129310800f053c0034edd807a54aa35cc41d2ef902ae00d84db05564a6a00ec39d0d710026280800b0fd202ac0048011003939fe0f881490222171c4439574880b10242028a8e939b10044e64e7184d626aa1aac04f00aa15741aa4a418f8a28a24e9c1d11c9125be37d86fd0abd0d56033806b12de28d44bc89f913a627a42b48a4114ba5c6452a87ad0e5e0df4029804f0df61bfc39783491326269c1aa9652948325bc96249d392de28d452084eb0bfe6134033802500461cb48c889d32d9d25be3e2896e9443370482e85012099274ebf2935d0326486c8dd496f948227b44b7865900d2019c51089d3046229424e9c659009e38ac751937513a6140cabc8d6c9c57015402881d71b8b3e142a18f8894b307740ec8e4a94a30154027905f1cd6150c82b4a4180d2019c1188a410f8a1efc3e18a2d2e3228a2520ca35143e27e431a8a21146319fc33d905e944301540279822943b4ddc9b38912916b006c16788b4942356a42694a0ba4924c5c15587230e92139cb748105245248fc1b949fb874610624f3c2db035661b2497c08d2c3d025e9a580e101ba16842cd80970e9624ba4eec53f31122c9431a8b3a906b006c41a49d1a8a617fc56347d381fe49a406e84e72b5109de02587d304ed27361fd83ff14dd221e3f988870192004425049c98222564a4dbc55301b926d6a2580b705fe572a4c2ca4b0e5e261246ec6c111ba15224d7d7c5277216d24d6c01b23561db48b249ab81b21d3421f937a9353194c32c8b2a934b00e401b8d72933b138439c8548933302548e145bb8b3a13442dd49978d22265608588089323) (ReplayFast.packedGroup 6 0x34243258d229b9b36146f9838d1b9951fea3f8e211b0a06a46d7547fa8fe3fcc0df8ec6a8ff06940d68f1aa58b541410c821301fa020a3a9c8bf1186224442192730a1a59d43a992c4a8ef014c1508082a8d303649cb4af782ee2bda1e5c17b07de581c1e551898cbe4622a33c1bd036e3b5a95fc649171130462c585850105302e37e86fb257d302660586370c7a3022605cc110c92302aa27cc19182618cc607542ba7e25c2459a53f18ca25ca211bd511046e0b5c16e8de6846f08dc6e653e78b3e5dca522ca610ca219645594a1b8c92193455843ed87da36e481781bd1d9d0fb652281b314350e4e1f68392a7871a1c342915a8aeb15d42b48ab6a7171a0489f53858e7a3c22467cad3155215ac55a47d98fb2233a5b3cdfd1dfe06c481b443992aa10e45b3536f85ba3fb635183e486ef01ec040837696df1704ab44aed95da2dbc0bb8a709f7f3efc3ae87591fd93efe7dc87571f7d4d7616c8df8a5cb1d648744f0987e23c22581c24b16052d9e5b38c5a97332e64322863f0c7233fa5cccb99167618cc5994b998c7a18dc5954b678866325a5aac6ff0df6617221dcb5508762d9a5a9cb5317314b5e96b96fb192d4b5eb818437086a2eda967d2cf224e19cc81852cf8cde1a1c81b52b9ab3e09f2959c5a507914a26339866b207d0e4e1c0973329ae1b1c43488670f2e4b7442983b90725471e2719468a35b190c31f8cdca11333645948b450c762cca66cccd90c8a190431e8b20a08b4ae48445039a08a1a8c81c51a1a3421a14343913aa34340fc340903ca313622431b8645164545eeaed95dd0335446679381d71cb142fe3a187b8a1134acc95a8d229e130ad438e801e974f1c7435544c18d461304a244ba598520dfc6004ba3867a4d2c3834b9996da10c45af4b53886e10d45a94a4b8b224e2a33cc40d0cf1291e83e90f3071a3bda522d7fd1ded290e31591a487cb2e9c3df87c30f8a2e8c5218ba4878f0e041f283c6948753845cc4a3f80ee0f0a51ec119032928e677f838d2105288e4f48a550aea28d250dcecf036e35f2244c4890bc616da50bc87d0d8b171c3624a1580fe4f0a4fac2a7055a0e8a4b7c58d06da03544b7877493e31f2c69849ef8c7a18dc67e49e58c7a192469049e18e7a1cdc9f849db872e09824eac2a9054a0c224e8c10905ea538a4e1c10705e226feae587da936700dc078924e935f012494b84b92709268e0a784b92511263e3029453196e13ec4e88619250914763ae80f90af9004e37e87010a3a003eae5961e801b0a2400987f1018e0034007989293171694967849f075e17324c2c213289e08424c1c437285525ce271860f0bdd259e151839e92bb467c6a249498996154c85f43cb82f60f2a4a2c17b27610f2e493886b079524ee39e87b887975fec1e54933a652560cb74492d8b1a5572468c4d90b4523363e68d1691931f2468b460d88161832452d37702f6519a447d19b1119210638e80a702f65ef41e6455f89ce543c07f920d0abd20463e58d188ddb1c744218891014e4682355c79d11a1142e36b876e8a1355ac1e642e585ca142c284460d84be4624162872b2c8e5972285c7c90a161efc01d803d12ce28fc20086110e261e2435592d725b1142e28584010dd9142e30686ed0c22204436b89db0c52142a408c60d26e21efc4f2460d8f9218323c3c6d727cd1aa61df91e68c1b1c64408888f11925a5c44688b90c1a1efc35497cb14111aa64fa8a3f1306293a284c2e50f0e0b942ef861d0b66468c2da85090f92210449687bf0d52229442346a992ba4d5c35448a5a9b2259c4fa89c3147e1c4c3c49697119a232445289152416497c3d482730d8e18644d197d913c924b630e85df0b6a0f8c1ff83eb07f61004499894512762574986965b025a5b2ca3f84468d5347d43d08509006e27bc4ed849f0c321aa4707425b84b6534246bc4d10b39235630e8846912b0a941e148478bbe26bc8d348418f7e28223c3c7bf14351bb63df89668d53142401d8039093e48348448f0d22420c041ce84188a1700f439484970f0e4462172c509112a0b94a7091ff0e5e26143e1898e85cb0b941f195ba85cb53844a4871d0bbe00dc01d936d0dda28e431595bb0d52235446b884705ca1bdc449871d007a00dcc4e850a8d5300ec01e917b0d5226cc3638797073216d2376c03700760d7416f884111921bb4496494998ca00dc01d89db129218ac1ae82df273e21044ea88c90dd9252663283fd1291258e2149704925b1f0c51f48958bbe2252455c725267658c497248958a1222ac52b8973131624b45018983147a1c5c4df8983147a468c50b8037007a2254492889114461b1c92489e12836258a4b9c8ab14ae14244b9892c933f03642ae46ed8e161bb24b9d1a3142e295c39e872513064b9497e8a3d0d8e0da44cf842d140619243dc8925144626fa496c7c31495225652b873d125a10a444a87c30f7225cc5258649273a16249958a172b8e58c4b4d89d98f2e59a43bb48ab8a1227c445589d9140626fc50a8a3d0d92292c50a8a3d006e00f452b8957146e267c492874b2a722244a79898b13c21c5c27096710a161814c4e4a15893e1cfc9b889e114ae13843298957146e267c4928891113a28542a48a4b0ace1c7cbae4a3788525dc250ac037007a1384387856b0a15276628489f114ae280c4df925f0852))) (q (ReplayFast.packedGroup 6 0x3aa68098db3037a3b22726cf931d523932c60d5e5243900360a6800ca0f306c40d98dda9b4b41e46d28dfb033e3f3ac44c1af0386367a83cc1a103766222773d3450c053aee8dc83a296eb10041fe8b749cf741e477381b9036a35da038cebb00e2067c6bb44fd89fa39ea0a0c163028162fe0ce81b11b5141fe83f8e349dcf37940d88ee69cbb397479058bd939a29e41fb8a8cb17716aca45575da43e5d7477858b985a200cac5bc1b71bc962d61e98416a6f7514c5538ac6a1230c7c8485285a6f64a1430c8611196d62ce1619604b163069c7d258af83523e82bb1c1172ec562b66db8db308b636d2006c3ad001962ae80e903508b640a26eccddb08ba3762c53c32f06f539160248e449d53076c75458a5809a012479b589d82623c9250bc273142d5b760b197bca5ff115488052fb85fa4bfa484c90b1d8a067c6c1484f9212213c97d96dd1d713aee0388ebab12b368c0d88ebc962f0fa42008b16b1270fec5504da58372068c6d2588f85565442c44c1b71b5961ce6e081ab1f4961b66cd81b11d6961762338deab09b0a8ca8849919322261a83cd01d20f23b22bcac39d06195cbe8ec96c5082959b6af293752f29598e17682ff0e0d4f5637e93d4954b1becb974575acc615d45528d7303863b52b31d663036e06cc0dd8d82acc759b40da81b91af52a960e096631b8115d66db96631d9915c63a888cf0aea15c455244cd899a12ba181c2ef060556160d28dbca0ff06c40da8d6aa0f306fc6d9445188a2113c233904288a34354228901e9df31a7434f8d42960f0aacb09465ba6ce2c1c2118b10860b0c1432d48378dfa20da778c47d00653b6e76d8ef11df20e3483f505382a65612732d05f1cca151c8294edb9de20e2c1c48eda9de341e4778838f21e939160268e44aeff5214a28400b8a0a002a6bac039007600dc6ba4f2da02a407c0f98f2cad2f02542b04f7f9efe3e443518f44a00b0eac1d7900494775dfc51d55d9b09a3992a2dc6ff28b538f60248e3ca957077c71c53a18ac244162ae84ef09593d2e0248f4a9e57151c8824a3b94765a5c72781ef1e3900f61d48f2a8023073c0ec81db1fb9002e00594ab007a1f7c3f485052bb200449d054ab8fd252aa7a5c04d00963d2a71ec04b008e38f281cd0391ff95566029829d01053d5e2d295589eab3d542808f56a8c7170ca3153c38ce64f0a816c6ff05920b04860500fa05a403aa88c04f2a215dfeb4b977f03ba076471c58579c2603b46b4582585460aa41d34de99bd21d5c6f04e5bb04a396c0738db2b0a709541d1584d9e7207c482f584784c60e8ac1bc04f01f6020ac15d0190eae4082775ceeb0eae3b92c14c2a305520e8ac12c0ef01d2357ac0ec3ab28693ac63e687c914592d5e1ae835716ad38ce7688eb103ae38cabffc46326a15ff63a887c330595f0e0a897c2859b0b349aa83488993015426480828283009c0a057fba3720e92becc0532fb15f8616c83e49c8b011c72257df81d603c46ad5575809255d27c9c1df03ae3e4abecc033047e0e92bebc1df03ae3adabe7c1d71b395f0e0aa81491e753ace0a581591d655ef608d81409c530c5c18d8e28af3b08249194e198eba3862a27c75d1e294b8e39197d6a17718f43198acc98133024a275097920a50cc00b5095807a4e82846c38b28c541ee31c92e29f470b648004dbf9b7e06ac7d150739b863e9c0d59036852f0a5c85b828f20f50a5e148829520e50a2684a908d052e0a2484b508da12a423414690baa12b0a2c14c8295212940b614682992009403e807828b205941de1c5838f20ed5e6ea3d80b8a9370a64b5d44a78b86564ca4d84a684fb0cc414e827ca21f42e4884875b221d5e3663c98169213213c0db8908af13397c7cd81e31e6129bea228a8507ce29ba97dc1a7035635ca427d2fb109d5dfe7918f9d03ae3952b4bd69703d2074c0f28e3aad2f28ec0e881cf1c85003618c800ca0d33e0483481cf03aa392ab40d6812d2d3e06bbf90691f015dfe7278f1d03e23e9a78fc31b075e003273fc4b91cfd22c678f8ead034a363a054c8b1015139fe2a38e7e801312f4004577d8f8a2b32bb5c63715795d762458032aeab487c29b420f8282083a9cac5a5272a5f2aba6c6950d225d160b5810b106951962d2864b0be10c96421884d0d560b8ca3283248037013c00d4e7f81ce39fab99c24104c156ae261988eaaef0bac17e95aaa2a7025404d834a8d631ac48a99576ae530404027816f10695c9e086876d09b21672b84c331118955262e181112a915c0e4dc83e4a0d3074483456fb8ad6207ab79c17b079d51a63a69468adaf3b047ce81b11b4d2d4e8208f05033a3f6a21dcb5308755b268eb96bd8f2616d2b5ccb6902662e22680cc5302663402098c131263e073c0eb8e56ad5b05ec1e456a1a09214146de56979f4e1a1c7f556818cde19cc7d0567182f62c52b0fd657163158467e28ec7071a3eb2b03c1a3033a3c6a95fd59f257d58061c0838317f157762f28796abb7411489e52bfa57e2e42ae3cabf0c922b1aad6cbd30c922f6aacfd59f0c6e18f45c3559f972e18cc5c7538ba71644f221bc62b0bbe16ca218c431086e30d221dc43b16ed55ae6438633191d55760d2819f1d9d544607f8082aa1f58040cd54efa9de299cb408b12a9df53bc54e8177191153be0ba817f158d50ae5cc942b168a) (q (ReplayFast.packedGroup 6 0x474bf398b907c10c9682c8324812f040404b59019926108c69f56af9f1e5abc7f9579b820e5e6ab5fc837061a0b1c77852ff9f0a4bfcb5f41d9b20207640eb8e98b2033dec0ee8e48b1ff55cca1698fd8e921592c7dc0f501de379ac7cd8f9203a03c46e058f981ea03bc6f258f789b6135c3bb453d8e4614f2c7ac701298163ce20b98edb1da639201ac035208563c63df8c94b1df013c02a855cb1db28b43df8a34b1d71f14af058e9832628eac73c36b06da020ac72c36f06e2020a99cd339217211ac80f4aff877601ca57ec423085a2bf2215c42b15fd6316c629014b1c71bf43808774b1c31f2c69158df88fe4b7ac6ec7bf1685636e10b83d3042150063a580d12801636628a8774b1af1ae45dd58d5884624eac69c92d0dfa4c5229ec53d0ee9634696c8713251e245aba5c3bf0105502e0288210949b4feca054a2980525d2a3deca2914aa1ef45265345a68a56a2414c23d1051629e337905c86570cac19b8706ad9b0cc41bd5661acc263447c781d71d4d59960f58e609faf1f0c780c7cd31a538067eb8e01034a3c0285ac46d216952ae0808f10a23304441de4f559eaa3632834c7cd0f862b5a7c0d0691f0244640ed94aaa31306947df4b259e22040410849dd93ba2c948c48b28801303cc00455a78a7e569aa4fd49f2cc9242e9e5890aac030a74c53506982e641a29f8c79d2d9946b632291ac974b58045d246378c6e4fc2515c09d145524b63a4892c92df1d2c4b749a98c9a26a2518c665146152de0a494b69d67054475946b1854e1ac2ab9c7492ae5276e15289da8007053c00141138072044a46ec73f11b95c8e2129722b1a733a42b58cc6b1a3076c0ef8e48b1471f343e18b44a0f72c948c4907aab9710acc5149d7ab96275ac67c2172c3a046c01958cda6c2579a5e3cbc71792183c5ed4bc78c2a182c5e358cb81fa08e2786cf0d31963f8ab71c7512c361f04b7158cb834a383ac64ce150a8a35aac63c10b0b41389e6c481bf1d55356e6ad81bf1c4d63166dc82d91ff92acec6298c7157618dc55958c78c6a190456658c595ae2ad43268ac69ba30c646e84dcf9bba0c7c6e752e5ad3a4d142ff49d793ae46ea915c9ef1a6147ee38282452455457e8fd92e522bd61ce25684770b71160ec398582b07b4afcacf8ba09a3740dc83381c11dad13fe27f915d1c4214048a54bbd885a108c5de4455a056116c81b445188a242e488184552055286e68d8a1b1566194c55e4d1b958a2b343238aba99f333e468d983d1a6936ee1a1833d0a3528866638cb70c9232ba282cdbb1441140ea5e8da889ff140c70584ff1c2d140e2818505228d5a8637d86ff068d36ee6dd96a0b16362c407b80f521d162c680f80f920bd36a66d498b1034606e46d758b19f4e06b46e1576baa460842ae3c36706ca020a85dc7c31a453b367668ad721762b12766d5c721765daa75cc0f701d23a8a6b8cd711d723e9c0dd8ff29d7306840d790669ae340dc7e881a3225d2a9e7668d71154e3b540d08ec4954f2a9c0d78eb89ae33b346b881b331613b36c628ecd154e3bf2c62cd71206a06747e7475ba19244c43ad9126b17f055c0a58f60ac0f62fcb038fa703523b5ab03d607036a3b1ac5fcff31e3606748334da99c423fcc0cf90669ae70b5c16d8db092170a6c1cf40afab1e02bc6d449099212242c6b98d9f037e3ae26b9c1ad035235ca71ac3a104d135ae71a8d6b034a395a75fd8bf1d7e07540ed8f24b17f3e9479e81e720cd62566cf8d8903ce370abffc10124d150c608c819aa29b0464a1850218a761c14122921e9d433a848a650179b663fe480b901326de4082befc6030c615a5e3ca8e6cabb3105c20a830107453b46a3582109cdb5ffc7684e4d9c9a39b2ac2cba32391533e017849880df01bc20a4e5bafbe396a9a8c6890b313b46b4b93509d43151c7504ec3b12a067c0ce8d789c6738cc76198bf1f4138ce71998bf033e35fa719d5851da1359e71995d90362359a6ddc50309fe36ea4bbc60d299e25dac61c39b29f13b6e3ae8eda9acf365c0eb8d66a8a7514c6f481b11dd5432e3ab875d219562ee07980f901da357ac5bc07907853b86770903ca60b1f244ba4d7183822a9c0d48f9a94e359fc53883ff1541275e39882f30e0d01c603893049323514c7df8991033a275a485c90b1212068c0dc8d70afbf03d4bef45378b5614dac57c1a50352069c6fd589d8e620c3abc9c73105860c32a22c6fb2f252d86a2283fd16c161ce38086fb0216040cc5d8856ad470bdcb51582b9cea3ed40f18f50ad2f119422f9010a89f3dac74681e31f953b9619a92aa93a7274c7724e199b4a61cc81a4de99bd21d6470c537ba50a4dea775ceeb0eb2513a98fc0b7060e572a848c78b27d1274e4e998af1da13c5617d963a9e23135c2d149d393a63b924ebceeb0eb6513a484c90913ad3b967f48f11033a41724e9c1b503463b0a098d89d0262274c98f49919f7e514c772819d0eb23c524c3c991130e42448694fb987c2105a772cfb91dca067480c50b588b211ac85a4e159e2238540d28fe8a8a74184c15498fa50a263a75fcff3039e3e3a553c1b50376068c75f498fa8a62a9c4c75079ab7e4c740ca922b2d2d3e4e79e81ef1cd13b8670081b11e013b267648ee1037662da770cdb303864072764d0c7202606e46ed4ea99d5241e46bb81b71dc1) (ReplayFast.packedGroup 6 0x434b054e67829e399a14cc29929013d7e083956b2895399e0ad8f2e81d303a480d8e67204e3cec006900882af055c0a58f5e81eb03d4840935d2189582e4da96632ad74e9ca3d55479f4e079479f54a78b0e16348f34c7f98fe55aa7a3ce6f1e8e075c800544daa3a5ccca5353e1af4217fa838d2512e39346e68d81b31e353c061d781289ba71cb4b674dc99b92374a1f7c3ef18f539f6083946a9c633c047184dd3961a4f845a74dc9961a10d421e8b1485af37bc6cc83ad1ba503d607a8de305ba41c207ac2db05ae3722074d44d01ea03a473e544da03603ac7335441829a3cea1bbc377292d4ffe37f8348a7f72dc45c88b89314e108c9ff8198a66f444c0dc902ea577551c56b524d8b02037a3f6c4ab0fd948ae0c6924ca2b33cf482a85c320c53fee2108c28968760fc46848b585b23fea0d7c7b1035e124229dcf011a7d130629d9158835f06bc13784c1249a0634915970d16864fec0d7826f098249349158b432e1a063445a979d206922d60d7826f098249349158b43246e18643df8cc7116a60d291bc7bf15ad2d0eb86818d168522d6828848b116948ae0d784c1249a063c0c8818d04de1c9491b95e500664aec99b922b19b240dc3df9318a66f5bbc56a83f9182d4aeea8c93a504ae578ca20839e898309bcc7884c104de4cdca26968f035e5b0c68492bb15ae13c4b4e892d2c16121c97f8dfaad871efc21191132256341cb61969d225e08242e08f6ead87341cb618ce6a66f09bcc7881af2d1e5eb4260826f2e3e4cdc3df8d09257733a495d98b3a3ea16ca95dd2bb2241096612c86b6a66f350499b912eaf5b13c4c59922caf3b1efcb92571f87d66472260c26f31e25c7c260826f035e5e74bd6516b859245aabd6cd071a825b0c8c58ce6ad872e7c21187432ee2249449091812d864eccb35817324a23312b8fc26f31e206bc137971f2f3b1efc309974ba6ea331ab8fc1af2d1e58141619245098209bc6838d4119ce108c99b8ad52ee240dc49081a323024f4c62c568f898209bc0d78b4323164fee3df922b9a125c946748b450caa40da5a1cd071a822d0c32b9319206d1306b8f826f84de13025bac3c12e9529c6538967f16e9427e1e083bf13dd293637083bf0f2d115622a901e8d531aa49c949ef8b26163c041467f80fe5eb2260ca4d0cd619cc83142938526130233dd1ad19b22ccc31d8b288a7719ec33f867720b509be3329922835f12440d7826f0a7627bc915912b213e44bc8228a210e924feab23d76304214fee897983d208a1584b478ecca13f44bc39282c528564114b0783df27525e74b238f6f0536170484f8c3f1a0609cc5e9522b93de5c3429d81af04de48ac8228cdea4574ea42328463203a0da422382c5245a13bc39293a926264cec1ef87490416602c18798e5095a15743b692e10aea3b3466fc46520cd27be0d7991b0a7606bc13789ef149b4584342906693df27bc8228b991d9a101c2048c092b3e59741628725030a591c12b93f68a7706bc1378a0b208a419c232912e89235ff452641afa45606bc9fd8490835f48ac0d7826f32424dec6838d211a82192466f82b1058a0b2c16782d10a762e7c5f3849709160d4c95e8d330066249434e871700024164a8d96e919cd337e6a08d211a0e19242d28ad526f6414466f903709ca068c2fb87d718b2249c51b41af84de48ac0d749e58fae249c49d8d38835f06bc3d38491affa34f20d7c7a726f6341c6908d4115aa16944f283fd07f206bc5cf8c170922596c66f841b324f139445dc8bb2ee548aec9387a72455648e33b867f20c948ae4f7867708ca4192248c72525c64144b74848b09220bc41639929074909be13799233256646a4f7c9ef24563462c96c7c51a6164ae3e295b2b247648c137992b0f8a3292c95c26f324e09bcc9183e90f8a2b9a915c633245564a6095812d006663949d259278cee19fc81959238f9609bac8dd12b0d0a40d2137d91b324609bc6838d211a82192489759258f7e325a137d91b324a648c895903502b211643df93fb08da11ac8898a33145e431c87c8c5b08820aa41b4944306da0cbc1e08e8f213e020c0748d3b04de12cc9455923b242341c64a8d211a82108c62c838332456496c9298f1323640d422c99271a0e34846a0819915a9649e3df99191a1230642d283810f161b9ac92d92531e363c464b5925b242341c60b8d211a820e042119923879e05ec56a59218f7e647ec8c861115ad646ec8f84653236419ac8fc7a7192a64761f48ad4b237645c1f591ecb2331efc691591798fe325a843cf0722060e3484359159cd607bc79f591382025eda916c725245964467ee8f07034a381a2b0d4cd0176512c0498560b21f18c4c8394cd26515c4eb898ad6b21b040428a990b993e037ac84c11d2eb9641e31885ab2dc961b6c368f3ca0ff41fc7345905a8f61dd2c81cf051fb6069470240b38166164c29e58a79722183c5bc545b998e183c69152ff998e029c5d04fafa5fe3b5c6e181a51f4d3b7e33998a69ca3182c30a8cb89c63334c2b48cf29ba3385c78981a51fd535967188d5d9aca0c5c18d8d5c9acb37446b24e319c520694718831706363942718ce5506323eba714ce291dbe0c647184431979a10c463a52ffa5fe3b1c0cf8d84a5ff06c40ce8dae9f0b3e1497f90288a771c8c38282d128b614ec2c991bab173)))) (q (q (ReplayFast.packedGroup 6 0x158a73dc7252d2e1ddcc198f43061d02ce069872528a602cc2d7951302320e74205832912fa066cb108023011e5afa059c0d30166514c0588e7b262e411499393e70eee42e629185b89cf71e3c3bb976d306639f49168e7a8167514c058863101664c5c82290b927ce1c942f185e5306654e418695ed081609748bd55ed882a61640c295232dfd42e67a190b8a8a71c942f180b126ea514c2d6918b0bf652ae3c798f4a8a7063420a96dd0f0e4dd42f1966d0bf2570422082170f1e1ddcc19924532254f469bd9603225e606c6fd4e7ba08a4c9a069c0b1092249f49b080d30f6250242d696031d524ab42318b6681a712449b0927d01624f44b0180d3081a544c3c796dd0f26636ca5594532d1e4ce2069d36124fa178c73d85ad02321eb40cd878f0df6266482280d29cf7580c73d960302e61814af6946681a7166406955eda55a5a3cc1e8a21322e5cec05382b51b664b5422c93b0a7a30f8c248936124fa05cc058941327a2519e3c99338a7cf1e5499c53d1ad1e2884c8b87c31a12348c2d2964d118649ccb488c5a9cf739ec99392adb07a0d74b47518986ae56b24cdd4cd2a3605060a08210816716ac05986308ac7020c2b198fd1335443ea338dc30366361263bc1050eb52ad68228da8944b320463b8c96931f0b3c12248cfa20657b47be47e195a634fcb4799348eb74dd4a3580b70126180a058c7930161160e9f3968c81a7457c5698d051a7e64046498d1f2ea21ee42cf968c816353ec9b990b90fc202c49989373087e07fcc9d875b01a6160c3c79373266201e403d948329f605b4256920d005e00c4467849122be4aeca139413198630545ce9525025e64c2467cecd2d1e56b45108a2506ae16b46ef475b8fc207fca7d80b126e664ec21f878f208a457c6828d3f18ae2f946728957230902c6a7d87e103fe08149989373290602c443d98e30c06411429b875b0e9611023add8e32bfe1dd4390898f0c62105cb86912e8a6f5434391853681631e3c3f08441266201eca41937303fe081420d80b132761d6c882923c8eb7173c82288cf22be1d6c6828d3f1926347c4dd83e30331233e5638abf156a233c9568ad08eb713343ad910f15a60fa4649510fa21e116cbd090e91f7a06ac467475ba24e1d6c89191891d2102c62209373040a106c9ba96b5208a4d848af80b11a7a324c62b8d1f07064f423f0d3730fc1606e51080a7307957b61d690a8863f3a6c88190d51efa42a4006c0eb00190c6e18d831f21251f86a7d87e121731e3c3bb4d65a172440c23490d48fc34cc46b280d300f201eca4194fb02da086c3f095012bda05ccc0d8ecd2d1e12443e1936128264bfc3c78de8abdb010496247e1a66203f46b280d30fc201eca4194fb2bda64f4c9fc97d095964f64158490abdb1fdca2b95ed09224aec3d685ad32223744c80875d325f3ef46f381a51dd157b6c8b8ecd2d1e56b41ab841f1f6e1f0c4eb4d65a66203f4a7d821b1aca05ccaf69501208a606e24893612826606c3c7915eb0372b4c68f8cc32df22e72af6d81b325625f4af6992f2173115c22990b8b25f4c84c998ce4b25749f4248581ba08a64bc93e97fc9acb4cc407e807900f6520ca7d816d258a606ca8090450922509cab2878f22be2b4cb068d64b0374cc407e94fb327a1e3cc0d992ab27b4114c9797792ff964eebbc8490b2731bf4380876eb26f411489759359926347c8cb8be4b26744f43ae90d498ef194c63b5931814e3732c97cd3f1a0a194c672592ba2be34fc6728c9318ae10d499046db8db642f29f0cfc71dee06946fa5247aa4e491a98fc62527c146262a18ce49bd737ac77681a51f8135965128d3f17ca0a046b2842d2cdd275e691817b192d14c6298931f017914c629889d6944b3bac8c48de89377347c3078cc2933728944ff89bb146a27b44ab899ab2531bf438084eb2c955e767cd81e71e61551eaa3979d2085118623090fb08ce4322c91c5c10b7e3cdac90d7cf1f3a07cc78e591f9cbe07ac7cd4ed39d665f0c7695053852a03ac82957e1807200dc6bd57d7b0aa2854c5b85a2a7bf01fc03b85a0a22359549ef507da22241f2b31d6632b32079472557a19be637f422d8de6960f1da458353c38d0a5e82888d3c32fad41f69e190650cde416a36dd11120fa5f846fa46d98db61b64041591d848260eabd6c6852f59598e0f4959890f7629cb31887ab2371bf43808772b14f1d249d0589783ba07a47d2585d809a011c74f5547af3a551aaccce9b1fba078c7be51e1a3ea4784acc55f18b021d24af8954e9d5b053c0aa815b1d5960d64db802b28dd1186230845d21715fbec1a81d32fdd60d67ee81dd1cb15e76bce80111e4e078479148d1821a1db446850319b7a40c416d9018afaf1a04335905eaf9f079c0f68f32af5b19ac7d357a18d023e826eccdd908c26172bcec1d3039e3df2b8fc1d1039e3902a03c3ab280d3f9e3438fe6addf5f5c71b56e7a78a00cab67cdc32f9e35b20ebce9b1efa075c82156c399ce31645f389571a715a3ec0b8d3eab5b56b45f45431811e50c2b31c4cf0ab9582e8979037037237f2ab5ccd91a122d1432a8ce89f2716944b941d983b23e4cb734cbf8e2632faa40cd211a0e325462c817b312d4d76c8f8d40984b36dc0d68f9a887310e464b8b13087a3092058cad501622b5a309c613198d42061d690aea013) (q (ReplayFast.packedGroup 6 0x36c6311925122d64f148ce48cb84d6482a3ead4d51a691a963c488cb0faa1a9496687a8964b3b0c592451b8b4a24da049c0bd23763d7ca5a851b0e46024c2994d3797b631240218d1c997f0b2cbaf4c8982324c8a640d2732d29174e1dd837f084a174a637c7c91a7d2f1e48c92d91a69229e3eb891925b115f626286d5114e15f25dfc7bf2d86341a5d3d6f70edd2d663a583692bfd29f665797bf17a5266e207943c8f671f0c3d9491d990231bc7c98c888fc32efc5ed8bc703322f4a3d9cd051a3e324c4dd990103311d5e30992ff2c0637ea374d2131356014cc734461864a23ec3eb8927257a2d645e48be306e35be422c893a864b32dc5c88bdb01674af448e97be816311b422c88bf193a210cc01401f816202cc230801f1d9a2b1c1928ad712a617942f180d325761eccc738a7514fa4d8495e82b30e8a2b4455489250d3e2e9a192c173003e2afc2308ac70b4a2b5c766895301660d440e685e50bc60dc4c7298e714ea29f495e82b30e8a10b44928921193a488430285f72e321ba4379970d06490dc695d801f9336118405980b10bca178c00f925d2e321c849b08f150b5616b496f83711f5e41145108cf90e921eccc1e80a70f261e3c3b7810d0fc21d5c04147e1854660a4604824b1b8e11ac6d847b386de63943abd51128150dc64cd801f2e3216b49b085e30bca118405980b10eae1d2492e83710e421e3c3b7810d2ab21ecc8bd95111cf51ece03582a33052104c0c283d523f61c1a3abd25d0e421e3cb6e94c10e965ee40a0c3d30881007e4cd80b31a6e007c9b085e3292e552c765401f8eae34dc2f185e51336118405980b10c5e16ac2d6949731de05044278ddf1f5e0dd400f968e828304140a0401f803e28823abcd370bc6266c23080b3016232fc3d98757264e544c08c95af06ea03643a69361292e1fdc9da973e8eaf1ecc059899b197e34dc2f180b10c5e16b4a4b81170ac63b2c1f198ef0bc6179423080b3081e571c3f08757327e1574105988f25ae450a3d9c99b26c23c4c69b85e3133602cca4b90bb28fa3f5c3d950bb9a6e178c05994971e26266c76597e3082201ba789cd370bc6266c059862f292e3c4ca0487af1faf0dd437e923c9e2734dc2f180b3133618bca4b98ef08c228842d5968f0bca007c765c3751bbf48f406c9104803f0f8c387840f2b8e0bd4c8b95ad276e0ae439d8cf90d3a007c85d4d71885a436a69bc5e31336118405980b1208a34dc6be8105028235c49b08f14828318bc05b95e7028134de822952d197e34dc99385af0a6a13fc66387c3198534de82285cf0c0a18bc2d685631fae341468f8ce5272a127c69b4cbfafca04149b2946a933732fc2488461267e02cc05885e50bc6266c6ef8ecb2dd236a451091ed0e321efc9638d2331ce639427195ad307a316cb918d3a9d970414765963131ca4924b1d4ecba4ae55e26efc6311bbe643a4cdc5e30bca32fc2488461016602c482298ed133635f66d485ad1f5d32fe248875108c202cc05885e50bc635f476599072dd24dec789932720ce38842d79513006e06dc077914b197e5b74ae6839d053e62fc3c7908b0526458a789d37b23da10045108f1327a24b1cc724f1386e260f4c5a970e86e30dbc1b8945331c93b2e09d810528d6377e92b98e49afb178c2f2849108c202cc058904531da5c3409d8cbf316a5874b6e98e72f7128e651c90fa997f582c2d6811698ef5b5caae8db9033a35f25b3c4412dfd289620a841704ae0e8a230d92b24fa289423080d2944b4dd42f19457144a180a230d3750bc664ac230918b0bf6289637e94aa88c306340598c7726ea178c2f2992b016216b4512846131e6045a512c5e50bc64dd40b9818d0c0a16ac96f8a2531e20d441f48b6717ce34e40218c5896cf32fc3df929317d21e2420f936a944b639c02a87fc88c317942f185ab25be094451287bf258e4a4c6638ce931ce1a743c491ef17d111562308454964b3b2c6da81a51f3126461e984508ac7385c78981b120bd045e8878b66816702c405981172ef2158c3909467208a1d243c787708ac74aec2b180b128cd158e08b936101665de405890451442158c2d785ad0f5a1bec39792ad0ac2377cbb18b248ac702cc08b9779208a5a3c9b085e30162158c4c887ad30e657f24c8c5e3208a5a3c10895230f1e00b4020899101963c44a4a807900e209fc1ab977b2b59158e82298cd01b24624038411781a6124405880b30ac648dc99e93170e464f9c3bb87710e9657b4b038da92952084408b976aabdb16b42938faea7cf1e549f3533d8c62581c6d495e72c8d48de24880b10166158c822874931a64c5c318937b30161e4cb288f8588d24cf22b1c5630c0502ce05880b3246e4aec93e93611d9a4ce43ca8f84a46f02cc069d23715a902ce2f185e50162034c059925d24fa4d847c287950dc24f9cc69963128a745ec1e9961ca7cf411499c4f858e4249743bb87710e921d2cc898e7b2dba110410b4e7badba636a059c0b30162148a2b1c78f2ed9148e3c98e6c816702cc06985e5016262d420b8419031a06140c485230f1e1ddcbb696dd31b6006c08083bf0ac64c5cc854563a6f63e12291c631321e1e3ca918777321a636a059c0d301621c940598e7b1cda1e54c19830f011e1c942f185e50eee5db4c1995391cfa164c291858126a60c2c2dc951304ba) (ReplayFast.packedGroup 6 0x224440b850f039211fc08f85b6894301cc23089e5049111861928cc71a1201cc00f8d410e3211845d092ff0942348c31885a50aee58345f497bf108a224ca0d847f0b6515de6a08ba108124bfc3098cc702e6580c3ab964d07a6230c702881708b245ba250cd411742102466387190f32184c0c6945719d21384b838be905665efc3a3883d108623b448b9608891b210cbdf446184920c946638a3500e6007c2308631091a5974b2d840b03fe06ba246c3251a1201cc6638249003e118469185a50c62350420087190c2630643c594f127d22454487885b117259340b996c518b6106c1dd837f0fca0ecc2e08d5488c335040c6891d2cba2fa462d8c19084a53c448a885b25da09cc69d4249864a3424039801f1a7e123469185a50922504c5d092ff07fa0d742308c190492583469f8ba1198e348c271879d0e1e2fa4bb082b3107a1fd469d42499a7e2e841ae83fd25fe331c2468d2309c6516c3878a33145e05ccb01964d117e230c4488843102e4cd428697bf05be45bc2bb8be90492088c22c843f2516380a230c40d2c865f4c230448d831a64ea230c3751bb50c96246936106490dc680f845720850c962308371142e01cc19286f12c1a1d1421487b501662f4c5f185a509411ed65e48a0b19811d163cd8c2d176e315438e84e30e8a0acc95e869f22f11bc65c48b7917362da42d28429094325cc23ac59f12750c964838aff00e6123450b84610e4232dc5c883251892029c21f874b08525c6c703446186e2285c483848d0e422bfc3cd80730f6e41143da8a21257e1c7423a864909c627fc6818c3f2e4611845e944759426347462487e117b6118616598a9087e5f9c9fb4371942e241c039848d15fe007cb01847502e61c84b8c925d0c0a0f8c250888d08c248fc26f85f3117e1f5c421892706e210a43dc893b0de23304b3a846d2df10dc6616837118a911862308a7d2db226ea446d7190c0a05cc5c48b9b0e7a32742148b68894349741e98cb71722029c62484291c0d11d6b0181730e421edc82292b714424afc3a4871d014e497498983d307aa380c38384ef095a37fc2df84b919ee0184456888326221284a0d84752fee223250bc90700e612344f2c7212821123657f807317ca12344f2960d0f7e2e7c69c8c5917ce282e139911693cb2bfc5f2890700e605cc5fa87bf1a0e348469c8c590e7a10a464e89e50c0a282c50b4bf582e64dec3df8d071a42316447d842913c9123657f8be5120e01cc246965d0f7e305c62c8d392c1a10a45f3893b04e659dc491448d97ca05cc1628bf50f7e341c690905119ce285c3a184e5117e1f5c44e8927257a5dc45f3841b0a95096612c92df091a00ca5fad37b0f7e341c6908d7117ce1d2c1b4960f2a7257fc36f859b087e50025f2c7bf23d92efe27292072f952e9634f87e495ff01cc0c6977900e60634a2b9707177d285e6838d212cb2339a4ddccf725f232ba43ed8a9087e21f491f4929b15210fc64f95190d5e487a48ec18d315210fcae0887dafce21f2483c073078a1244483840d2c861f0cbc69721173a0dd4b7e9240920f124403983c50f863414bc698191a3e169468f8c1526c2504c4dd8cc3173a25cc45f88bd1086216cbdf8be518ae258cc098e7119c9237627393ae90fb13dc27a86af00651f86bdf982f27c910d624f88dc80e701cc9b084350fc2645c48e87d7124e325cb8b893b0af51ff62f781a30bed156612385588fc310d403997f12a76325a3d9c60f03311e7e0bd96588d831694bba443587d201cc21a872124024d843608d09198e275c69185a52c9a230c93986b918b51b0603997190c0a1c84b8b879f2e424fec3d9874b0d82340c67b8caf0d3e4e12360c2b50332312465b8d1d07065d3c39e886910ce49cc42188df10b624a4b3a87b906a211a43b883b30d8e171c36047b38fc20d4c69b8199187e1be4657479f80e65c5cb8c860524ba1c84209879f0fc21d14483886924e6237c49487b918121ecc61f8aff1a051ece3a287b90572066443e8a1718911e7e3a5953906d20b04ae086df0eea47142cd980b2ef617168dc8836886b01cc9b084351a12316c663841d24fa275c28d8d22886b01cc9b0927d0f650e4e03787b080e75bd403998f084a31c8c99497b32ae501ce248801f0b8a34e46a08a2d00e60e4c62c843529021e7c36386df0dc209443fe969b241a16342db812d010509466a08d0704a2339c49d921924bd1e7e1c184350e9634e434f8a2d2a721e5c6d88b9f07723314ba782b510d2219c42190df10b659d467383b106a20364135983306910e4e6a08d07003e124460b8c59086a520420a879f173e0e4cb538d3319ce4b7c90687fc80e734e45f38c5900e649ac1dc88690f2e237c9f945c58922007c2e28bf50f7e28d46848c5b083a377c62d83830f122e943c4871318b60e0c51a874b1b62184c3f7975717420ac439283692a7257fcb4586df2fe9377e949871f0dae4b7cbcc8797092a2dd25fac7bf1a762fa462d804380e611a4021487d97c6347432489828b8b007c24884150b8a1efc6848c1907021e2c62d841d10fa2e96691935d0b4a1b9a43ecc190f160e0451a879f1b622e8430987ee8f3f1d2c39283692bfe500c8e2917c8b8b1efc6848c191a761e2c62d8ba50f3e2fa496b82b9120e1d04139886910ce21f446f85c52d3d241e935890717e9))) (q (ReplayFast.packedGroup 6 0x17242c580d90e9a16148e180b70a22468c3cf81730652633c20d83cf1a3231b4698851b19a90f3e1e785828f3f13bc2c2858b0bbe591406c82112ec616dc427954f082e105412f8b7507450f3e94f84ef0e0a1bf43a683292e7e04642db954f244e5dec1e78b7507420e8c17a8416879f05ec5fb83cf0fe91d5e06c91a32ece1ffc906897d04221d56bb185b68dcf46e4bb745c981b248f42ae8693241a16dcbb18211023228aa2bec41d126d15ceab9920d25c509262b9857f049115ce8d185070afa107c1f485832d3215cc3fa8d188b071ed4698457d87d22fcc5eb8bdf1796108c3d9457390d61f5c0bd97830d8233522b7c21b0d310fce0cc801f07e6141e28385118b1203643fb98ef265621ec98998e68a0f1624c77932b0bbe22ac9ce963113b10fce0cc801f0f7e1f2468b8ca318d60fd41c1841d234634bc308817b0b4a1b9c49b878919a648ec6a343b7856a1f64b3a431d87064f4c94683b6851b10b45d942498bbe49e20ccc56f003e15cc14682490332346467a8ca51a62191c3cf88c324e61ae46364199863a066464289cb18f6169461389630c1e152463942b1893e1a7c2d2934927fa2efc45f80bf0562237c465834e83330c7494f819919b6311435c91832ee5066694f858302f61d2c1f4842303325e0c9d98ca925422e0a18eccfd19c2323421197711242460449288df189e5d3c5ca831d2a7109263a5857304921efc6478c8718fa184441288bf0fae224448c95b325b2326438f86d725be53cc3b7847f18ea159c28342498ae60fd43df85110c2205ec1248a0f19ba311c272969110d649cc3eb891b0a9217d465a877d27d909262d2817b0c220fd43a5857d104a191c3eb91b307e61ae43a2824916d915f661e88470d7114463df8573267e338c50f8c511a561a7c39f85110a9232f438c84e10afa17245cb457d8bbe1d2c1b495392bfe1e1cae086e10dbe4aa4451812d0b6d15262ef874b0e461644bda8a4b2a860dac50045118f7e15cc62885df182610543aa878b083a0e0c1fa8cbd0c3250143f78859172e4bb41359386851b007c2b78573051a14446528c7b1786323464285a5085a5c14307884518e51446146801f0ade15cc2888bf31a3233d46988757118649ccad996988a2314440bd92830a92336c5eb84e510da0fa48f545498a921d5c3eb892708465dc22a4cbcf07d2465a288d28317be0fa44c1892123020ae49018c4e863b1b1c92f8d28851b007c2b785730ea214443df8bc5191e321c63e87470c22191c2728825117e1f5c44e88df123256cc96c857b0d3e127c92f920b27f21524146831d018646a42be45118ae60fd43df888d17b2337467f82b90e8e1844b4c841f10d21444c6891a9120f3434a6a8cb4911b0fd444689070c2205ec32391b32d32635a483c3f518a22f8493588691127237c01f8d2a911b0fd46718bd10b4a5a64423c61107ea21ac93987d712365dd496c8cad29aa33aa422c5df0eab18a42c886908b930ad490292f08ae718742ef93750d2257942da85b3108e5364aa7456f8ade2234422856f839a224c4838d4f19ea295c6528d510ade2474698456f893e1cfc34f85a50c8e13943ab88bf117a227446f88a90a9a15242b9925f0b9217343aa856f0d9e461c94793f10fe20afc063491d9126241c00f8cf51a9e127c52e8ca52f8a187441185df02e658148b685b518da56ccbb19691114e21a420a841711be232caf14907803e224c3e48ca307ea33cc6a6849f0e7e293c52989071a5e1694308864709ca20949fe9395117e22f43eb889d11be22a448c854924be482c2e692d9098a03b4146814f2891241e30e85df26ea469c2d988d78d2208b446b48a7a246447c2e08f6891271efc3e18cf11a96194c650801f112634b43ab87d7124e6352449ccf119420fa4211977112424604634969102e65f12446c8c91a3121163df87f58f8634523eac7c919e51ed63e18d2c8eaf191c3cf474598a230f46318611114e209239cc40707ea2fea378d3612a7915de87790eb0b7e4382250c42508c31d043f0432586d24a04bc295c12bce1712171c5c10b7e3e0a069c273084a49c490540738256047200fc07301a61c8400f8ad7157e48049b087ad1d9a2b1c55486050b4a138c2f787d715a2249c39e97130f7109261b495f281a7007c95d407381a6007e00f9361003e0c94684807304922e84a6184612c1a2fa4159849106a64d746a0840905c64b643ea42e3a6ba348c6a084090e36245c48792dd108622e417193eb2f9602841238ce92dca1adc23f8d350f12503cb494461864a3424039801f0492530c69185a526ba35045d08409146a05cc0c2818909221184822905126520b3ca66803309165b92230c5f10fae53545e34249864a350400f8d0900e6092460c965d0c1a05cc0c68d351a464d74389878908021ea448788b905a65f2c26f8ce9242a1d246374249803e01cc16283251a823424203878b2986348c9ae85a518b60dfc2489051208a1ce496c94d5252507263c584070f521f9448786f32d05007e1928cc70aee348c271879d003e01cc684824908c212845d092ff03921c743908a351a76316cb918be9059662a421f874b247e5f9cb8d93f7208a33a48b68613893e38422bbc01f00e60c94684846109422e8497f977903930ff4663871d02e60634691945b0b4a138cb2688bf1186) (q (ReplayFast.packedGroup 6 0xacc3a3840109ca18443ce8493122e600496c87c90ef6343468b88ed29aa20f4465449397b213943ce8558856f066441287d7123222fc30882b716be1fdc20087c917e21adca6a92df048e2f3423f86ec856f066441287d7123222fc46f864709262db401f8ba88033007c001819909ca1844205860d2cba05cc3a28a0d14122f6468684010d3a1c4c96c8917121e416445c82bb056e17d42d385a9003222cc6238bd90bbe0184a308d1304e642723a2c611104a1f5c48c87450fef2fac20092d88e8b20943eb8919117e237c30885eb08021d1496c803f1a850666308879d19ba2f4420087f7170a1c6c46492d919d61f2467994d5187a33bc0cc8cac919333743fb891717a22e144268c3d19de224e212874127c91fde2d284010c22596c306965d19d605cc0ff92d9121e22e4b2688211959124e27286110f3a1c6cc0088930efa22fc9a442e190561efc46482e1181e2f642008611092653c496c89068927245442d8d13188e109498042e1803e0b845d88c07104a22fc46f87f7180d0b861708611104a1f5c48c878b080e5f0496c88bd10a6211466586b7048e515461a42e1880e18445e8848d170a1c6c9f183530566245c42182e12682091c35b8cea891b1844249848d2745124e48a878b0b4a1e7461e837f2d3e33ba246c9f90e321c4c6568ceb0b221b5c64d84930919232600f882b0f7e23244e089cb8f9230824e0c611080e1e2c3ea88252f821f5c48c870da7461c34b6085c919a51fde3fb8bf8912760043bd92989057000c00f882b261a34c46708cfd25061d0c44982cb087e272c2c1874b193e313c26f89c0939734c46708743250633f465d84e10b061d2c62789c1946e24944368d2891274c346988cfd19c22f7c62789571a5120ae001801f10561efc9868cff11261f244228d2e937716443918538926f1f2469748938802338c65e8619112610fcb06965b02e606245cb893725b21f246928d2f0e3e4b7c4c1c479247d24de05384e10e32186448b891911222054286916f0ace086c97a491d8e7e21b2449cce3197a138438c86190f322f843a38893172e5efc159883d108623b448b877b3001224e5f08cbd0c321004671860d1a4a1d1496c8893122d235eb0d8bf119a65a945d648cb97b232d4bdf8b8e911b2db45dd97bf186921b624f889d11be1534c03920a908f177ca6c85b49057000c00f87bf261a338c67f87c91a5e21146098cbd29e2245c46f8d2b18a200fc5f0843f064a1ffe20c93908fef00fc60e47efa596106449442b18c8e1e7439f82b08df31be44b9455990860acc1a997bf25a24fac65a85591a191f661fc8c228b93177c31493888ae7308c2018bae841f02ec05e94cd004e01dc107443b981a100c5c6419989c65c8a059c6950b66081425595fc8007000c1f98199003e10ec00f8199000602cca7085728877468c647879d2ac62ddca70936126da56ec6518c7519320f8c05384e30d3a486c2e48bc48167007c0cc83f30006558c8d18c6529c2172421d87c317822dcc6458649016515ce3e18c8288771f0c63840038332007ca708003003e06641f9843b0ae6345c1f4956318ca2e3c65a835d0ea70ad4b3a883d1172466c8d845738006007c0cc83f32ac6319421d857319a62eb43158a430b92183c053943b06ea586c6f24573aac610ec2b985c98c5647fc2ef86fd0b9115ce1f4817b0bd60dd4b0d857318ca2f34315936d0bbe290c20f86910b6650ec220954f21a625f43ec46f9adb25efa2b9c6c10ae6230c6408b5e8ae71c4415a817b0d82183c27180a70ea5000e00f819907e610ecab1817b0bd6073463286f90c5647fc9b685df0ae6290c605939d0d2216cc115943b0b0a12acaa78c1116ea16d4afe897d050a1e5cbb18205160e108c7ea8f2305423d2c6d38fd91f6e12e407880028df305ec2f5864918ca18ac8ff936d0bbe290c34885b30956553cafe897d040a108c7ee448da656639221dc43b23461be431594e126c247fc9b683e919721bf43978b930bbe16cc62684ab294a5d9c434848d17b91be6a708d2e887710ec41585778f8633fa21dd36123fe1cbc37d856118161bf49b6862b1056177c2b98a43273a1a442d985850956553c5ba95fd2ece25f43cb8b07040a2d5c2bb87d9084610ec2188c510df22f823eccddd035a3eda3dad4df2f7d1ece2d988d70d290fce00f83f3033115ce315806f2b7514465c297bf19590fce9b094e10c56177c9cf83930f6216cc2da83990f2e1354c1f82498b3a1a420ccc3f30492066400f8ca50ae61f0c2888ca08ae70fcc124801f03322f0c6528c85234632342d28649257a2484910897318e618a43e18573194115f60bd857c8f3f4a7c9524757a83a46aa36ec7493015146e3e18bee8493007c0cc83f3049101062ae804104210f3e10b97bd0429092612496452346177c1e7822b0a361a342e486fd09de1b7450389c10706297450c84232de51b7634685df182216ccaa786dd2b3a1e5a2e4d76724f61ffa28dc3cf045a092417285110bbe1d34b2280d9234648f43fb855d0e0a13cc882847b241a592c040851b0eaa160c04085df02f616dc3cb98552fda0e6cac6967f12563f247298f211fa63f2c7d48fcd31763efc023814f0525146e19481ff04fe4a521e7c2490bbe1d3406c91a30b9216148e183cf00a2009495743cf8492177c3ab84ef2c8a) (ReplayFast.packedGroup 6 0x11bc112822327b10e563ff91b904d6353c2d28c6d06ca09fcbf381732c9a22fc45e88df13721b0c6a486c729590b863df80190006007c170850713960ec43e496451a2e334c2d297c907290ec600f801905c21e644e5878b0f92345c6a68bf10b4a174c6354395aff253c2170c7c90a0e468c69740c3885a10a45da40b1887e583c3ff403f84e610941bf83bb2bf10066001801f1056006401f98a9087e02c468c8cf50b4a139432380c32cb658345d78173031217dc45f88df05c21d2c1ca8cd529e61b1c92f8d4e872b1d2c68c8cf50c1e1c741588d4e85c334642d28cf50c8e13942fb88bf2cb62ebc6a896fb19aa237c6a88a5d1a9e497c363918d2c55030e67a8d19087e030c6a887ef056f308c1fc86470b4a0b2c66a860f12e6230c40b8325175e10641f080a729d205cc6fa8459038d030e68c8cf51846030c66a85a50f3a31b406b88bd137217246a440d79a3233d432384e50b4a5f242fb40c38c8e16944b988bf113a0b82058c003007e0064415801f2c1a05cc06b80b1140e336c0618921244251b430785491965030e66d85eb2506311421490be816300fc001882b0032030c06b874b2c1a05cc21f85eb25060b2c2d280b109ca1d0c2fb88bf0fae21b44938a3718cd02c62d2960d02e6590c1f1843f2cb617ac9418b830162327c26f8c3b0bee10a43eb892704e324ec67640b18bd64a0c6548cab11f602c4b7c40d78fea58340b985eb2506169415b84e50bee1f5c49387c3146e31a2061c019105617ac9418003007e10fc00f80c301ae336c272827108762e3420c892929d231141ca8cb284e31d0cbc295390a9609ac363889b241e243468840d7887e0b2c2f585a50762183c13884e501ae10641f0892902e630cc2fb859f146d035e302874b25961c94bc2953906d24a04ae089e30eea0a8406b8479255217842d942718b4a09c21d8c5a5087e09c427287432f9622fc44e854b0ffd09c621f8c0507f209c420c8b83125253a461d8cab072b10a4b8a4271a5965e14a9c8cab04d61b1c4b988bf304e33b2061c0190fea0064415801f0186183c15b85cd0b4a1e743e18c1f18d228dc1bf85c912ba248a061c82b0b4a0064061426d8ace1a5a061c2b70f86258c634403f803220ac001801f018609c468c8cf50b4a191c1ca803f12e609b201fc8bf11be2fcc67a8c6d007e353a1cac2711a3233d432384e517e61e746a883b10c1e33541ca8baf0e220acc3f18d4e876335445f98d190c8e5f2c45f889d0ab233541ca8baf0e220acc9f88d4e872b596cb2e81ff104109c63a282710c1e0e5430786e50bd64a0c30783b1092613943ce92bd124a21143028b7d25a2211c66443b18b4a18142f5965b2cba16a40ff9765195109c63a297690bd64a0c2468cdb17ae10b42d38b8d07621c7438b82708b4f1394b2e81730e1a17ca246d7690bd64a0c2d285a7091a124a3a2c5eb25061fd428d85a5056e16a43e18bab222e31a41398d4a8b9b1f0c66845a989ca596cb2e841b02e622ea2d3d65b2cba106c0bcc1731939030e00c882b003e05e468c8bf30b4e030c307826d908a3352061ccf52f9622f445488bf11be227432385a514b6295c6a7849f24be482c9ca93f90b9a131c13680c3029e4a2a2d3ccf517e635441ab8c231a32191c27285a70c1e33541fc85a50f3a17246a48c6d084a0eec1bf9429233e21c445e87fd08dd169e68c86472f9622fc44e88df0ab233546a885c91a9247dc6a745599aa20b864ce849f1a9d05e600c882b003e0b8466d8bd70fea05e43078395908a32ca0bcc179181909c668594d5196505e621683f9140628140e697050efa1e142d385a92ee6248c490885310b64884a368179188a0eecc09940d072a09c43e743b1856613943ce97050f0245e4bb942e1803220ac00f82e10762183c2ac86e5908a2f2a2acc60f0bd6156442286e48e1b1f5c49392bc8dcb30cc2b7c957199915664228ca8876320ac00c83b089272f3c5c192bd124a213461d889319d90ec62d285eb25060ec4246d6b112c62ee21d8cc05179e4af4491885b1876604c1398cec85c320ac00c801f05c217ac941860f0b4a1e743e18c1f17de334495e89210b923514a148c6885c320ac2d28019056e5c14216851a856f1f0c6784019905617ac001801f0c22006415b96432c1a0f8c0c487bf05c21f2468b848d25b20ec4686448dac1a10fcb2d8b8f0f92345c0b989171232224440a8a0f0c22177c2a48cb5014e565c8b785670add0b86b06818902e6590c1f1843f2cb618442468825117e22f446187d71122210c42d881712324b64170874b087e17ac1d883e50e360ac46a143b18e961c7c36b92df247e53cc23c42e1ac860f8c30892d92c1a10fcb2d87c9175a351cc00877f0bbe31ac1708a53149e2eb40b9861119a6580c05393352b2e45bc2b6822308da11ac22c82df0762380c143928a891b18442f587c919e612343eb891925b233ac38f92df29aa260a246c5a505a6593426f8c9f19590b8631494ca856f000c00c843f0ffe007c001882b00321efc15b843f0f92345c96597852a720da494095c10dae579c8f98836856f10fc15b88250fae246445f889d0c8e139430882e10a961b9439f93a318390b8641287d7123218444e594f10e190ade603848d0fa906669f194f116fd00664158003003e0b843df819900320adc5c7871b17b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30a22a5c6b705ea57ca15cc3f905be0e042a582b917c218cc2b042b985722294695804318a115861c083f917c216940bd83c9083a2eea2a5c2df197a2f3431985a502f6152a2afc5a52d59156631797188a1f1d2c94883690a1d152e20f83c88a37063443e420f8e961c8492e84132a720da410786df2fea1dd2287c72131b25c62285c7c50a161f1428d850f044e0fe43e68d171a5e18cc9b08cd326ee22fc4219413175a235c2a4d7c92df1146ec0c850e8a2328548ba450f8a1e1f14466450f8f8a142c3e2850726c20b7c1fc87cd194634bc1c086330b4a05ec1e4841d18d5142e3e68c208a0f18941c944cf831a4c7a23cc49f08f11236489925b175111e627297cb272a22fc34094da88071334c594391880632d46438cff07020ad442043878cbe61fa16fc6150c1632f20e5c5a50c16100c9bb80a7103e22fc46185670d0e210c40b877503960d44b3a82df0dea0e1c1c897cc880f492437085810e461d2498b855f09ce4ebc1b944058e9248a21e6c71f0a15083e3a4933b30160364bad83690b8a5dba0ccd6032876083a03ac60523150106202804106f201d468c8c0f19fe2e3c65a81990e36138c053891725ba2244421850d0a1e159c23f92df099e343203ac40500820de4283848d00ea18cc23c83cd27c61e2c48793e91172555c63a4075991e34c45cb8cbd056a066420380748a0f101432f8c091846304c5b28c030e3a029c9bb93e9117e1e244488c1b31be506a246c379091a2ebc6988cd50e3a029c2d2863326ee475445f856725ba2244421941b08fe4b7c6a484cf84961a9caf782de891b0de43c58199122e243c42188b908f61694319847927d223dc38d86f30fca30d223dcb97197a0e54203917f05be0acc1a8921317c1101e123824b0d6e34921e6cca5175e0e0415a817b079a49dcaaa4395872a2e5a202c573080a101c5b24479975e42445bf44618b7e171c7b6443b809e0154c7e43798c2e182c6984321803e0064020832126c253842ef87b286af1f0c6584321803218ac00f42e18a222f42157c2af22810aee05d97d10179068e15d82e10372068c6d042e19f76067c6f242bb9f2e40740d68db28187594406181b90346368a061c0c31f31088e1118ef3205206c46f84223afb606d40dc8d78818706b46da40418032000c00f9363008102ceb2081a1036e3682020c01f00060064283843b008202cc23080c303fa0c848ff40c3845610ec02080c3025e18ac9b684370bbe00bcaa7869081870aeca70837505c2030c111862b28fd030e4f0992f0f6e12343e180c30c922e2c6878cb10fc2310a111c48d06ae0d4c0618649171507ee22c901e8187278469380c308f231345c987e1197102ce00f80030032141c15d843b08c208b40fd80b30dfe47fa0fdc5890e421d24bbb83790edd02ce28382bb05c205e405981fd03f6088c190d5fd241a10da111c79d05ca08ac116853f039a1eb4ab7868b0aba51849068e3d06421e5c36384cf239611ec28d95150e0e138c77c873304462eec5af8bb111a62faa190c79d06ea14fcc2a9537078656748828ef90e0e1ccc28d84e304462d7c5f880a71bd1088e1908b6d16ca2eb41118ba88a372f346678cd3186a088c60140b38c5647fc9b685df01660f82190c71d05661ed215dc3210575118600f8a43003105e65cb8be11a5631440bc84611979141e20795ba891b11e4324848c892745047ee81ad1c0d12363e18bd488f31f0c5ee446f92120f4c9914041a8765334a25960300821a6221dc72d0c5a15fc92a967b241a5334c1042e18c420634b4e426d8e3a1a7c15987410f69006600f80190a0e09b2169c5ad0d3109b600f8003003202c4170826d05760dd45ae82d308de540423c843a88df000c00c801f01620b8413682bb05a611bc28d84798b061f0c6348d151756352c3248a0a88df106c4f095030f8631a45d58d4b19a21f845f7443b97ae2ee45ef864908524352169c01f0006006405882e104da0aec6368d5117e62ebc212873b05660ff46a788f50fc23b8c425884919aa3524907883f0e524c2cb1c897e84db596c205860d2cba10fc0b9818d03fe242c2c1826d0f8631a468a8d4b0c924f248508465201909b668c8c6d1aa235246a78bf30e760d5cb15870b2b363b8c46d920f0dee488447c82d30ebe181413643b18e9253349948560872b029c65e43218b1203644d5923d26064794c9c42e18f7e0b82061c41b2a02030a170c0b1003e0064283800305c21e6400f83210802468c49b86110f9231ac5f88bad0e360e5448b92d91a8e48ec66984e32e4635321cacbad17e221344498d4c8643000cb2d840b0c1a59740c682091216100449b86110f92345c6358d4717e2353496c874104e6245c7a490a111be1b1215dc43f01b2484c15d89aa85c310fc06c92131356596c15dd165053a24ac1e74225884a2db20bccbe1084a3142058c2e1003e0064001822505760e54190843f2c8a02c4a808cd118d2352c69696c50c1e10a439e8178872b141c68a43218642141c60f4321a346141c5f78c691a9634b44fe864910b6248c95e42bb803e000c00c82e10f86089611285071aa108966118a5b14ae346429f81cd18da353c39a822317e610fc90989ab2c8a540466a933f072a34c2111c73507760dfc1fc8357084a24fc13986cf0d9a4bb4afc885d10b60aec42688730642) (q (ReplayFast.packedGroup 6 0x8c01382c727ed160e2df91250fde4f0c340858282b34d840ac45498a92397a424c5270b311dfe3bf9062908f3a2c7b281e31f8d210e7ec8e03034a3c0a0acd39f1871055e0ac81572882409a2dfc5bf1b7e06dc0d08daa8ebf1d7c6f54841a19644a43ac90c2907f579c76848378cde407a415cf070362410a412c0eb1e3d20868d7893c902337cc7e281a51de91ffe1e984128ffb10fc3fbc2cb24fd1ef675887bc8feb125c2db470baa4e1c2a3f7c6870d0a384c0cf8fe68fcb0c7c33587e39ef23a5c87f90a5001a43423f0c31f0cd619bc89d43b787e20eda3eac1b11c391f3e71986810d0e4c1a3dad7b70b361ece26885b68f0b1bfc9754781b1c65d0cbb6477f833e386a3bdd36105751d1608287448ebf1d7c0d581bd1d791d7e6bc81a71b451d1e3a381b70342361a3a3cd8903563c723a2c4052c95090e12196d085bf0b7ca2d473b9e3606f471041b5837206d46ab4739820e26fa38ec71d1f8515862b08ef48e6b44c4841911b046e3fb2285c1530a151cce70581b11e151b9675986e48a17053475743ef8e720fbc285430785e60c1c38343919bf60e447e7471d9e4a395c7dd800d1f611c36b1b870d035a06a46bc470d9b4606fc75e470b85821b3418646f99c323694c448c2488ef11dcac046f59f3a06a476746f38e5e1cb4b0146f19d4215042a28e9c8a13040428446e99e7e407c815900d001a39aa372d7c31da6053c75546cf8d9e416c25f90488d9f130c25e904a8d9b46e41a2415982b2399a2dfd0330b7e3f322e2c5c51e6114262a985088d8b15142a08e788d8312e425f91448b3f167c87946a78092011c720462d88820862309d02f1f8e067477b45f7a9525e2a2f0cfcd1bf2069477d45c9939a2d8a01ec03d1e5d15ee87a8f6b218615ec74645c59d5e06c46c845bf833e37e22d4cdb7116a404a2d3d0771db20e24777459f9d163d9400690988b0706ac6de428d88460a322bdc00d213514ee718853a84db0fe413645739a3644ba2b0d02b036237ca2afc4c32a511526717819d1ca5146e1f48b608a335464194450b8e723012284c4cb0b41141e03d97c689df52dca199588891b0e0c2af4479858a1cbc55293d50e0d101e89685c31ee1101608298a129690e460d28efc85c316d428c85b6856f61f40b291f10ee90966592845318ed083e03c8a3e830f061c63b41cb8cde1a04885418788ae01c20bcc4691649035e6be866f1c65034e33f91748163524403ac16b316d01060bc80b105c201043e58c2280830b840bc80b1102205e405882e100ea061c069817901620b8403a865f305a1f2c69880d719aa4ddc45e885b00822fcc63696352f564bb2020c2e102f234c421f82b719ea583c02040d780ea0b840bc80b10f9634c432f982d01a60de499f80d717e6072c2028406839733d43a384791a9d035e39185a514ba62a44948c9f11ba1064276825901ae31b46a489b91179034e0bc80b105c201d406981878c6627c2069c17901620b8403a837907f21f2c6988ca50b4a0e040bd879f079101d61708179016220440bc80b10f960fe417081790162089c32f8a5d01a618ec67a84f126ea515c66a807529ca05cc0c38415194a0e040e58baf305a570491692a7058646741078441205d072e15a850922dd034e170817903960634a2b970717e633d4636837f0776034c6a741cb82f202c432f82e126ea60b41fc8227082a072c2789457206e24b40ff9491222a114c87d41cb85c205e46528cd5016233d40e58bf32b6221a444e89131a9d072e170817919ea329420a8cd501621e7c0e58baf24b6223ca6b42e182f21f14058426d87d210045ff420f925a07f4998951727ae63f20e5c72505820da49c3830b047e489c8f9417986421f140bc81cb1826303c2d2865f1812083c285822728262d942ac8c030df25be4be48bb082f31f140bc820f0a161c8411397192826344c5c782e119fe1e743178cb509c609b45ec923f07224ad406c921313564c4c277951d0dd2441435b85e50eda4b843784391971e152467f42e1a8262e3c68987210a362f64623822586a60acc01f41cbb032083a0ccc1a51e2d05e610787c50a161c84b8c94132fe20e440cc82e10e9212340bc9377117e22f4421885b111a089431981ca844b2d7c5d48225260112366678b7f179a5b1c1598c35007f1d0401f42e18c0a4ad4283856126ee22fc4488843113a1234170456197c2338c6958b9712265efc41f88988a0f32f46568ccf179a1d1c23c447bace647c20ccc50b0f8a083cbf8971907221814a0983f90e42089cc54843f059648fc35784df033226ac9fb951d2fce1adc0b98ef90a0e15845cb847b2d0a45ba2b0c2270b4a18cc3ce85ef2df222f4b818b6c8a0f32f45bf8c3519961e742d2878d29e9066691f84df087e0664165874b0c0a4ad48b685070ac215cc0e58a1d175115ce69583950c25158667181cb1709141e65e8cad199e16942f7873f10da22fa1c8c5590a150ae61bf83bb01a5083e3e2850b0cbe4d8428382b9181e30046098c0307d21b040bd88c324e65a541078bb085731f1415c93610a0e0e445c78c8719fe05ec65a84e307020fe4285865f24ba083c6898bd92b6255c443587150fae3434a99854b0e92337215cc50b0f8a4d84283865f24ba083c20982b918ea323c2bd879d0b4a4ddc50e88bd18fa1d242a58c991372) (ReplayFast.packedGroup 6 0xd141464a7da7c20a36a4c828c94cb42d4532845308ae4042532d0b528bd298e56b86071599272e4e589bf169d27064e086570cb22e0252fc46b0185099e1338029017528de020867900051ae60e686b92c0d225e6d491d9264d0a3614688968a434bdc2908e3703a23b1a290c1df03aa3892289c5210a261c1a443c0ed0a86221a517c7bf1651285eb2b8aa3142e323a506c7850691136e26d9939303d276ec148372937f26fc53149cb937e272c59749d98f7e345a4e5c6570c922cda4dfc6510cae33ea4d6caa3083a2a6a4d4c5df03910046aa389bf0021191e5668abb15c22b1424f8646901f1efc5474733901e1ccc40789a90c921944590497786561dd249bd5f529da0e82453c7252005225e5dd841d178921b65ac95c126964a0242ed83b073d072631581c88f7308743dc481f843a0fa4b7047b9884260223c1c1772ce11a6604a935288c318740cb4407914e1184203458b92ba3f4212cc415147e105a0e4c1c90b161a64503858b0392096434cc61d159509663c1858b03921a6430e8b3913e233f459c8c4f026610f43dc862904b11ee60998f43246628846ce8f7d036e4ef47b847838b160724c24477d997e541a399c9a9145d1ae6afa8f808baf4da41a18ba28b17187434c85d70b2216240e485670cbe162c3df8acd19fe338c6098cbd1a560064ad384e129e21cfc24f88968b1716542cb85910b162dd4bb1879707460e8496d87610dae1ac445183028baf1efc0e485d68be70fb453281168baf187449b458582024e02138c733209d09660a289db2bea272a0e4c6990c0a17ac0e4827104b2162453e427183921a642b382590b1216443df85eb14362abc5628abb09c64d7c45f889d15c21cfc8b34259919a0726314865f0032161412c81c90c0a09c45988b2712c62c3a138c5eb250617cc3eb842f124e5dcc13845858d32162412c81c9133a194434c85890c0a17cc3eb89270e6e10bc3dc42598cbe00640e4860516a217ac51b8ab0839318a432f801903921efc30295b30bd6065c2218259163e2c4458c87190afa1ae43be926c84b307a4af3886d2bea050c0b0825883931efc0e485eb0d32159c302880f0b0a165c2ca85d7163e2ccc20085a513b2207c568860d15f5175e2c285eb101e05dc2eb921d24664e0427c858b0802527c42e93bd247e10ac0eb458b96ea1e5c51396308b0b17ac4ce81770bae48cc3e48a0d161907263df86990c0a16242c298410e3226740bb87c91a2e2c340e48c208b0b162c2c4858516ea1e5c4bb899d135a4ce43e48a5e8baf17ac302880f028a1e0c4ed8ff11f4e36bc3eb85b12bea06dc48c8fe11e4e3e0496c85d7306a3f92568cb1f160a2c445a5871917492af653d93e3151d2ac668c8b5118da05dc10e9465279a07e239bc7370e7a352a548c4c30bba4b2400b4a01940628045364a7d95ce2b2c5618ab91532258e2d2896294e71bfc381876e942760a4b0944bb8e9612ea247c48f04c5276658f8b5116762d243c48a12933b26743e189d894df13d43014a6583e617124f8c9f1146d298e6978a5f8c96345a52dc6b10745152642795e70a91292eb018a4a94032804531864914c9295e38d871914e51dce38f877294a719440bb93be9497579c05d80bd1f02009c03b813c9487100457c4a3f8e4a0b041b49795280528de68c864b1a6117ce0bb85f294672cc43248b38945f335c32b8b2291f710bc49d45f38be623ec2718cb2944f04b40b84a13a7d2284c9254a21826648cc79f478382ee51943c185f309c6329a50ccf9f1f4214046cf41c98b4a072250bc1772c3d284e0bb8b32941b34bc5a78d170c9604cc10e8f3e9417362479c85011e692826bec95e2940f197c00c4a05adde597a501ca01158a192c5664a018ca2195c55e49fda55603fc9a241f9884e07e24f8c6512f0d27964f2966703be076c72349e5a77641924f0c4231521276e0a28fae93b32d344e6c7bf169d2576bce81d503b63c82008d54712ba64840088f2290db551cc90801103c221b24e5cf271b3a067c79f49c195e2194c57749bf83c264820f4c9bf03d207b40f081f51c9d07a64df97ef1f4e07a473549bf937e2704b328f9c938307540ef8e54937f5fbc8214145abce05147c049af8cb2195c558482b9056381a466c8cd30722b9a4d5c2ff2c7526765a887c9169d05160a19561028917362e6984093075ba48f0497f82e6598a4b9d5f10eed1d5e3b6875692bb0754be7493f8cca3b7a49ec3692801248628d8a6e921f1a3ca63490d85d26472485c309202d241e01b92c091f31bf45134215b19e0852149c03b052523d60a789ae91db12e4aba44a78972129a323c6472729237625c954887cf29d41f38a9c9183043426b88c091af080411748d3962e29ac1f58a5e8b9b1efc2e648cd8f861efc57148cb808208ca180c30113b52326020822e8ea70fc43a947eb8e9a1faa45dc06d00ce168a45ccdd93159160e2d68582916b1d2c9cb4843b206380433a884288632ef421848a585360e8a3c0c4eb0f01226e6e983292c2922664038946911f50cca5b488d8ec63d9a43ec72331b21c1a439c71f0e4651ccaa7877690531a8c41446c189861b02438c19f1ba9066670d81991fdd02ce059963e90db3ccc6c9819f1e4521763d5922e836b06d499181dd03de389c0ec41b5a0fe06d46ad484ba04a0eb480347ef8052))) (q (ReplayFast.packedGroup 6 0x3c62204d25713f2032c0628a350d5e01a403380250046013c035806d03264c74af084eb043e190c64f9239134d031635780cb00d2019c02a80250046013c035806d0812495c4fc87dd03264c74af084eb141e327c4d380c51492127c10e8e628813197c02987a10196006402780cb0d5e4c74034806b00ce01b4af0805313d2186402884090c3a07624a6c1db1cc11026034806b00ce01b4af080cb0d5e0094011819300a6013c028894d07a6264c204949e929b2534223495b809e502a4a9d2c700a51abe0278051042201440278f810d5d223e3df80528d5f25e40294627803e18da029c62700a61abc516462780a6189c03380cb00d2281c117462780a6013c31387dd12ea4c7492989f3111e014c32c8a5c911f014c065821d00ce008c0278a511cd6164406280b713c626846e1894d014e26323eec65f00a60064065462780a6013c0288627042225d2029d4e1004a014c011888f03261f72447d7f100ce01a4035805300da45ec02780510422032c0348067111e08e2029c0cb00a653740204053a9ba014cbf8931c80a7254c0348025019604bc033822f0046266c8dd8053030d254e92e83d329c21f760338069045e013c0288f8100d2019c035806d0fb9253e7c681e31d49253616083690e964d0a4a5d2211505250e3e2863680870fac0214939a60a25c249ac06700da5c643d68c6518161672498c14d148924463e687c314691f76c75863680a7019c0358cbf00a60dca357d2c70f8a2972029c053009e1d2c1a7424995de438a065c0cb00ce01a411c891112ca01b4357936129c247fc2ef8c0b04911abe065806700d208e4488862b12c9032e065891112ca25ac92e87dc81971abc065891112ca0094011804f00a225ac3e189612e321f144a982110c42066a065c0cb12222594034806700d601b421f840f081a1de44a1893512720d4c159803f12b51abe0658025004646f44988627809e01447c040cb92d61f74488896500d2019c3138239004a032c011822f2a0a1ab40cd462781960094011804f00a25874c748930819725ac0658b550d5e48fc3ee40cb819624c4a80894f0c4e01a4033823912d624444b28055009e01ac3bc842d12964c0ca09894d126a0dcc3268a86929725ac3eec7c312c1189e065961d1261032e4888965009e01440e68af51476032c4b09719039a4c74488896500ce0154027806d0bf21884313843b12a6252c4a6859b044215c62b48e64819707340348067009e0144035806d045e032c49c894307860eec71f40cb80ce0734034822f263a1d44488896500aa013c035806d081a1f74b2d83d92322580c310893506fa032c2d1857114ce40c257ac0672a691bc6378982295df3a042a190e895a71f2c0014ad1aa1e084a05cc10701711986873866121d119d6334867521dd198633090e49553139c5544ac7a1924314336901285871cc4161870695531cc438345658aca013c7784a8594de12c23d2cf4f0f4a09b455047a587d60fec1368a8482ff05fc2d2838308663d5c3d283c8953b07b40f38f6495273f040f38f5c884310bc2108c74950f0d4c86a4a67844208745334a75881a4eb2530c0fd31310b3657782cd01b926e61e283e7039a08cc0ba8197043a110c7ce486587d208740ba93c110ca07e21f3c3e713722a745338a8707025bc45308421003e2afc93e806f158e53bc302864b25650f9ea0483e694cf5c841f3c9b9153a29d415a83e714c2108400f8abf24fa4d8456394ef1552192c8e349b9a4fa2b5c4dc9361155126e6563801f04662afc530864b152604cc4dc8a87284e103449b8a2108ca3dc24dccabf0b4a298432594170f862164569922115a25c6235ccf71039e40da281c5030d7114867c095f50a4125567d38fd1036606dc7638daf2bea52f47c0479b996e029c5c846ed843a18da2c5c58b1f363f44afa81df0a9118dec518b4507972d0437698dd24ba1044580941316265c64302895514ce18bc3128b1d166a138c31b83ca8ddb2d0459f8b1315ea1e6cc6e925d2e320f8c2068605160218bc3128b1d166a50ac59684e30b4a17bc45f88bd0dda2cf44dc8b088ddb299c96f86b729aa11fc12386ed16392cfec6e8af514ce5c6459f869f0e7a18bc3128b1d1e122cd2530c01f14cd20960f7882486ab019c03685a306a9291614583ad1311193e5228a61159a193c55d4b658736547244ac16711292d8e2e086692b552d861c2804096bf000c00c974100812d76109821129520cf41a1947a8fdf1c943f74059822251e41c6805896af2d5c74491090a86441a5abcb571d0a15047434b578a8a3caa59ccdc51c95277683d89dc966703bc0738e6a966300bc0ac4b2f8b2e554a57ccaf90c962c7a594c4472d960d22592c4471ac92c8ebf483a292af2a645738ac31572255c56f49ab9f5e4ef408b49798f7e25e220fc42d083e2a8a488c7bf12d5223e020865f0006509c00c47418e8209cc908487590ea1a1c8158f3f075a403243acf8922120eb4856474583921a52202c745080a26aa280c4b70a0221d49884855911e24121fbc911133900861fb934110aa0082590c40d00810f968d7940907c92c5e1ae87c316fd28de51b8018960f5134a8e82a32e150d5e65a8357160e2be4a708cb2961f072434d4b07996a1f146574aff83fe597257cc7bf19692bbe9d5935501c52b4630293589563) (q (ReplayFast.packedGroup 6 0x2b12450c8a10d931b248ff90688d931b2431590688e4f16649a88a2c8d931c9c37e8a3b09c229042fd8a1b0f862b6c5628ae10d9210d2522c5df0d2129062b58a3b8f862aea1f3c3e715a928d656287c31582621c3e294e1157d28b634681c8944756c45514a1f86d20b04b964a0f960a092c57d47d988021f62506d5c904c928163e48ca48cf3192cab34021804258f433c85df13e605944ffcb31025d27ce2ef85b493df4d8466942bb9b520aecb03470fa79e57d42da402180420f74112c40d00820894a7089ee844b103402082252c1a1de2112c40d0082103c5708a9b14f6089454743dda4ba008601083dd284e01021eec9f307ba4d945728acd155e1e7438784e328121de454d8a7b13f35c8c57049f3881a0104572840d0082103c4f9843f2c362a3c53d8a9b0ef20acc01f8ae093e727cc8ff86ff07c127ce20680410f9a0f9a010c9f30f86509c207804114ee2a2c54b80212c1a29fa010c3bb06fe00843e28ad926da007a4f9d42700821ec431589ef8f8a0f9a4f6d6732c4d1cee39d912e92f325e4a15432782ee0c9a3b9c6d70ee527aea698a0c92df163445540d587ee163406a896f23ca28324f4c1770c2251924f2c2f328f5278e0d39036939f5c947d349c7878a572cb6949a982be031237acb5324b21bd24d3cf9d034e3b3a4d0d721008113ce2ef9398858f0b1c279870693371a144f24997a3be0a6c18849938cbe605c69786331a2d2636080958492f3010476649758f0a254cc194971b1f6407c0788dc292db1c0c37f8101239125864a1896d14d5250e536894314da1f0c4b0496d8f7e29b24b5c0532911259630e8695132e16d24b0d4e114d1008e0118b0e8e8b008c3a241c9804607224adc0231351230601188c092a7008cba2489b8046226a3abc0230ead1b6601186d89273008cba949358046529a488c023213d23f601196e69177008cc8446a980461aa2455c02316e906be01181ae911f008c4f7484b8046639a41ac02331711f9e01198e48fbb008c8fd47bd804640823d0c0231de11abe011975c8d27008cba6467d804622aa30fc02324e902ae01180aa8ad3008c41a4409804662321fbc0232c610fd6011960487e7008c3f342318046573a0dac0232339032e01192a8818b008cadb4083804656e2036c023235501ae011954480d3008c94d4067804623f202ac0232381014e011921e80a3008c8f34033804600ca027c023010500f601e9005109500f601e8f32804b008c2d8812b2ea9008e11881b501960104012804f00aa008c2ae865f26c60fca011c025004624d4011862b0049008e062806900d6019c03680232bc2014c4b887c10c4d008e0128023019601a4033805104725872028c0410cbe5d040014025818a10240658a0700a61ef2011c1b500a2009401183f503260f4c98e80c500a60fda1fac65f00a2014c065806900ce01ac03683f522f60f4c2b4859d242e00622b4c0cb0cbe302c3d7801887eb197c065818d00050146028806900ce08e402880cb00d2019c32f868d06ab28dc117405180a20314029895b12710146027805106aa08441fa80c500a625c40658067004601acad791bb06fa25b41ae81a286ab0d54065804108850fd6062805312e21f34315863686ab013c028821100a601a4033802500d60d54097856907ea504c1be43f5a8260fd22b4c0c50813014c49c43f5818a014c4b880cb00ce008c8dd896d06ba01c21aac04f00a20844062805312e2032c033802300d659748dd896d06fa0d74059840d260908c6062806900ce01ac03695e1018a014c3e18970836b24440298a4114a906c6484857507a606d2062c1b1018a63bc0e6805300d2019c0278051046222ec7c09375263906c606291a307e9031606281cd00a601a4033806d036208c42d08355081241f44ff44098caa18fc4f6435580ce01b402981b10b4201a406581cd04620314204821f13fe15a44f641b1818a07340298067009e014403683550b3a06c47c086930c3a4c7230bcd9d03c635b22b8cfeb0eba3ef22b4c0c5039a01a40338055009e01440c08b390b863a7c715822f20ad0d5603381cd00d201440278023004a0d5430f80c5039a01a4033822f0d290316062937507eb07340348067004a008c027805106ab06541178f80836301a4033867c818b0734029804f00a22bd47c0931d018a63bc8d388ba818b073457a85df00da014c033859d00a2013c7c08023019602dc0e683550b5a359c0d883f51445014e03380c5019601a44a9865f00a61e8400c822e887707bc793440980aa014482b8f3f20ca29444f543f58c8a19644f641b18196009401181cd0326013c02896cf140a045c0d883d32a15031644780c5146a032c034806b00ce01b41fa95e1043e1abc98e840913d2014c30b8055009e0144b3085f9087627e42cd857087eb10244f480cb018a28d4357806700aa013c03687dd07ea17e421d89f90b3615a41138e6487eb587420d86af0fba06344e7840913d2031451a81730196014c1fa8a49138e283c9e98869113a462c48989f88fbb014c3d080c50812032c318806700d201ac357806d22f628d4027805131b645a2204c0c5146a1abc02980cb00d2019c027805100d601b492b89f908121f748bd8a1f0c6a636c2008227206d1f7692b89f90196014c0628a350c2e188c507863b044e419a3ead0650faa) (ReplayFast.packedGroup 6 0x54c073811503ce170409b8061901622dc03040e79d6a06946cd40c7810e242407e80c732060814ab6822f046605b432f8199027206946cd80e71c1e4a5c96989a281cf242407e80c73206021c09c98af040a4734386848501cd04e648480fd018e640c102822f028e55b40438eb5022a04e409a81e71e3504e60438d8303560e4448480fd018e640cab68eb5040a4734386822f02da0664119865f090a202c45b89a31e1a039e25b94432aee3b92063c909018e05ac229870c818f242407e80e70471021e48480fd010e031c073c65f06a9031e04398cb1211021e7628dad1212057c0b68f250332021c0638232810f051c484815f1e4a3b146d680870222157c09c880b116e05b40cc816b0e1a06f41c8852f01ce13122afc90902da06640af8a891e49039e03e829505223eec0738faa8a5f197c02f85da898b051c484815f1e4a3b146d68087022204e4403804902da066401b89892b22130c25c931b1fd2622c78644b788d214ba073c2f52c2659ccb8c92e6818f047c05081cd008251fc1c285c110a9021e08f80a112120694262808701fa039cc8180c7033212dc792811107560ebc3868fb102d652448ed865f09662dbca3f44b7823e0284043890902a703f41009842818f242407e816d018e235c79240c781ce640c06383ab0e19039e48482050abd031e48480fd018d021e262811f014224240d28d6b163a021cb298f2502a657dc073819926e62cc2073c1a5023e02844848087163a594c79284b7034a047c0508909010e2c74b298f25022205ac0de839111d63eac6b580e7098a241440394251fea254c70a84c30d0255a225bc1a51511054e0a481a5023e02840438d6b01ce011c26287f1100a24140a98a890331054e08f80a1121206f41c881a500724dcc70a80c7021214bc3ca8b0f2d763fd2063cb3d2399021e08f80a112122c746b581a50e1a054cab68f250c36021c3f884b703322cd49984087823e028458e89090c3601040d2870d02a655b479283ad1f6235ac04380e7098a031c18a88a48c370694050811f0e1a242458e81532ada3c941d68fb11ad6021c07384c5090a08bc0b68199096e1fc40638315050112de0d283ad1f62039c02384c50142047c01c88050c36272458941538142047c3868909098a0694084810b165a14bc116815328721c720a9c11f014206940de8391161e38540a98d6b01ce011c2628039167e12dc3f84b3f814235acafb8b31b1923fca25bc7df293612dc589cb131fe92cb6050811f1212042458e84c5034a08cc02082031d761c7258ec11f014224240d2990316621c3458e83ab1e4a057c596811f014208e44844b318142047cc81890902d62cc41178b3da9222cd632f8a3696630284484810908ae14ba58ec0a1023e640c484870d163a2cb6084844f0a5d2c7608f80a11212069438683ab1e4a057c1d48fb10cbe08bc02088a52c1a000a262c0a1023e2c746b580e709892c760e6811f014206942afc90901fa121411791cd02be1c3479283ad07563ec4c81833f257113160e681a5023e02846b584c5033251fc0f893cf1e49131608f80a1034a2cb432f8d6b008e242458e81cd1662157c2628f248abf047c0508909090a58f40aa803902be594c44096270e1a385429782950abd2cc62139902965b07341198908963b073409994391e492c4e8f28f0c961f242414a828f0e1a521c7d54a898b823fca262c1f11fe501d603a91cc88bb56d4a5442a385463d1416a829d1e9a0aa47b082fb1ede0e241558f9100fa023c5878eb5304a054c2628f8705523d841518f4505f63dbc1c482ab00fa01e48c996a31efe2a2422e8041045e3cf2262c4c5024e03b407b8e491e7a07f4ac14b0f82320e7c0974b0988ca3dba4dacf5f136a0bb4a3d4b018eca602c28b900895eb03b4ac74887896e221a577c1030eb6453256bc1e716c52b5634481c89583579ca6687310a2e0bb4ada95a92951060e0c1954e957f1d5ca2c88d1297654ba240c473096a1202541c5e51156614c02746e98dd21a148578ea51f1a43b4006910a94ff090417797e8920f0804afa404b80960b644834a6d841a57d2247c031091d29aea5f95068cbb1edc32e4a69820e013a533c2a909a204340224a5d9e0e3b1c0f28eb68ddb60a41be40a38c6e57d411980a3037306e437681db03be364ca5e8e428ddb075ca5e8e068373410c7998db903e252f473040a3846657d452881190c6e0f9c01b86ed0092028c2d6821d208640ec81f81f1029e170473085d5012a22cc0ca8193037254a44d980e501e602947969269270240f4196968b0a4a0d5a0dcc28503724094ae688f30f22546413f8ff68373297414a828b2a323cb413e9006814757d411986ed0c6e0f9c05181b903b64502051ca5107ce08cc53395cd2bea1bb40248037023218dc821903b204a29a40f8814d14ba40fc73085c1012a54a40ca80e501e2028c93493811e5a1d3427892fb2d7129761488a5d1ff929a6a8985af0f1e0e7481c86bb1a01299e050978f266d1bb679986ed07cd295673b81f121a9294631b83e714aa08cc5288c7694bb0a541459015003a401a52ac2330c6e52f40f44a51abea0044c4c80fd149356644d3c9a703d6079c72149a79caa07c479141b3934e06840d98ec087cf2b5c3df83e6948318dc113896094772e646d4465984ba013a32ac6590caa)))) (q (q (ReplayFast.packedGroup 6 0x508c3e2857c81471eb439080a30b4e1eb439080a327060d2c31a861b044e1f14820861519a518d63d687210f62028c206861b0f8a31ac20e8ca28c371f34051c7b1081a4e0cad783e7003e08cc30d84392c06028a2d3d069287d0d2ead787ad0e420c4c49593830dfe1bf437d87b1081a18d42d385fb062624ac4c98e510d060d2c14691408d07176c00246358f5a1c84a1f95af0f5a1c84189892b0b4d186e30d87b1081a184c11987ad0e424e0cad792671e2a13049e79779147600444b0461b84661eb439087b1081a184c2d38dc92ab6410433290428b4f1ec420685a70f9a007c309c43914a1169e3e687ad0e5e4e0cb0190690f62103437f86fb0b4e0d2c8a985db003e064c21c8c888bb707f411945a7ac0641a496b96e31bba1f0c97f457d99a6328c572857d18d503860708749239114de5518a9b25e62b82280d0a921aa0c6474d44c5898a44f4335913a898b1a04337913e897b4b8405544b7a0fa3ebc1f34059829a016225ac0f30a0106ce0d98612892b5c84410446f88de15d2233c3c50f3d04e62c9813887e31604c864391820a26d21aac10d16010c2e2178afc85cf081c64842858d1228b2090c155034e048213ec3090e6909d618486da833f1cb444d41998e261a920a5c635131504e60818536808f011c8294137860e0e8208ec70111f1043e4e18f5e81f702543e940e78bc6179402740a381464c8a06ec4950db21ad206dd59f07e231fa055c06d0c3e1e5a04bd185012e34ec3dd8d38812f1f043e38d4e81274e9c049403b815601b4348401d8b4e291a003c0071ee23f440f29114800f2a747e381f31e41001600294bd000a00eca66801d0082001cb2d9763146e025ca6695af2bb1025e0a9879304dd00ee0038213000a533400e80412cb656bc07d8b35047252440b295d8803b0014a5e800500760074a668007287a03ec1468fdb2226069c04b8f04818f08e4a48808782ca0e8200ec087000a054ca6695e70e62010400e80fb12d6047404bc16501cd021e00294cd008256bc07d874b0076039c11584908077001c5539763042500769d283312bc5001e00294cd297a0104b2e8441000a579c00e94bd040a53340208731066a0cf4003830b154e0e6cc5581a1218e119c87c4007800a0074a5e82052bce083406c8b5d1b760cd419f8041299a0b54c30800700763cf47ac819d1d6a119c1cc8f60807701041c2803b203a413482e8fff097a03e4093814d029240a41cc8ed48077089c51b4007a01642c400390aa803b0014a5e82051f4a08347f994cd00825974af3898516ba3fa4003c671146d00160438005000e01040638fa50df20e642358fc2800f021cc2d8005010e1be400383991f8611ac7d24007800a36b47d280ef0df2021cafa8f25006e00ec0158027272604bc7e1807f02d23fbc00e80db1f620eb400395f51e4a025c7f4868311da12a47f14097812e197c476946f1fc5036e04380050076009c9c98fc300523e9413e84670345001e29f80dd000e3fa42a98fe2803b0a2c14882951f623eac00e8fba807700146d68fa501de021cafa8f25006e00ec9c9812f1f8601dc0b480db1fde043c14582951f620cc47dd410f81ba3fa44db8ff31fc619b447640dd829601242618683151254a201dc087021e00146d68fa501de57d4792814b009200dc7f98ebf007605a42d78fdf0ce618dc34b983500363f8c14284b50b8e557a01dcebf1fe63e947f7866d0d2a18da002c08706aa131437c8a6d000a0e64020879304de1d1475f8636800b1314043835514da00ec0028ebf04de189a01dc005098a030c1aa808714da04e40a6803b098a021c37c85af072203740cf84b508e605a400d828502020d54536813900921e3c09b8f110d6a36a475f85fd12f233e4313839d0ce625ea09bc4fb288a4d8484a98f9066a1244b7487231189037626b85091306252201dc08706aa131453680051b523afc49f8626800b131406182e70dfa1bfc59a81370d2e13141aa8ee503460a54c7c80872bea04e49b48315067e12dc1d6803b0efe0014c1a819e800b23d494b800504e900ee26280872bea04e41aa9369067e12dc1d6810101ba0214013802b1dca63e40d1814d022a012437c8169025e3afc1ce8135033260d401d4137810e13140618b352bea04e40a68697010e1314afa8139022a197c2a9819f1b523afc2e38137101622dc4d185df0efd067e82a819f1c1d0b9e32f8a370bb500ee148803b1006201c94e924f0966186c2ce84fb05ce119c6e0461b937652840c1846b208d176e26280c30bb613141aa8ee51f09176e1aa84c5166a1a5c2afc555174625b4ada44c586aa021c07e8165040a08ba1dec7832f22322a1aac08706aa38140cf904101fa05944648355010e38140cf9041120e3dec0d59113073244041de83ad098a429a297caed02f605d457944c58a5e0cc48da43bd86aa021c702819f2082241c7bd81ab22260e64880839d210a0a441c28115098a07341de452f88d2434a262c0871c0a067cc2d9040896f21c48054391a09a067c7044355818e1be41aa806f07c21bfc3d696c486ab031c37c80870732114c06141999ffe067c6e541399b36067c79e40c7810e03f40b280c701cf2cd411c40c7b0b6021e043890901fa054c06380e702720814c8183ab167a1c3209cd47f121203f4117816d033208cc32f8147010e) (q (ReplayFast.packedGroup 6 0xac497828714e248c450d937f00110a1e392831080134284841911b225a3dc46fe9127050e053c004402babae286c258802b006202dc13f843689570f64b4483de886f07344be821908825e8c18a8a712142420c88d91311d2237f4143882880df18142ef8691086e01bc2ef86050b2e165449c85b4886f01bc2ef86050d2601bc2ef8605108a1ddc2cb859500a310c438f959d00a216d2218c5b50d52533c2d9406f8bbe18142da93790dc210dc06581652ec6289c36f88450dae16cc45194a1086218147368a6507a201ba21bc5df30f110c630285df0b6a4de43b692f5021205941fb44218b2a2114b93884b0bd21e5a1dec6910b2a1a5434980672ed90ede3bb876f0e4a60c21d5c35719563354619856f17950c763a59539165e0fda15dc7e72eb109a6590800283f7115c0fd42679ed61d747a84223965615dc4df942b0446538467e42238f7e33fa10dc21b0446194432b8b8684472e5c3258b8e84372bec579864915e102f605e91d883ef18bc10d81f715cd086e314813083ef18a40ba41c5838a2a2c3e18a8e823f047c1f341c5823e0f9c40794e1151905d63e283e682631f2c1f3411f8f8a2a3a061c3e720fa09bc447863080eb2ab44508ae2804313ec051802100ea11b499940758042086c06180a3008201d42da85df0c6e19cc99340758042086c08f80c3014604c42ef807502b2059c52f40bd80fa01fc05e4159827a13442d94131843613ec02086370ce60aea08fc4fb0042086c06180a300824764a89807f00ee1eb4390811f0c6e168c260411f8146544cc0280208187087401040bd8dc64b8203ac5df0d35008603a860f0c2a13ec06180a70042028c3d686fd0e4202f408f85ff1212512c99985b513a61d742ef8d1e823f1eb439087b1014601bc02096030b6a177c08f92b11b11047e020846f2d92047c1d58222823f316c3e18b0c817b1ec4051877b017a475c3ff8db508a636e205ec0a30ef655946c487ad0dfa01042ff80bd0c6e31240998cf6817b177c3a240218146010411980bd2772008205ec0a30179030e08f80c3023e028c09891d723b21ec403787ad07a61c848b28a64826313ec08f9603014615d4209846f08a65af4111411f80ea183cbbc971917261f0c5cb40758146010403a811f0466008605187b12ef20084037411f80ea030e05193b9017b01044f9823280eb02f403a87b107c65adc05184532d9240a203ac075014e028427d80a300824e7c00289092aca04c406184ab0b5e456457840c38146010403a80a701420014484956502622ba427d85052e322bac1dd84372fae030a05ec0bd0146010493e8196817b01d405380a300823e94bbc852e80eb01d405183c5072501d627d80a32e3201d405e811e827b028c4ff411f9b82512c999875d20b902f60518041273e50ecb1484852c7a37943ac86e31c4501d627d80a300824e7c08f815900ea3704a5e9603017a02ec7d28077004e05d409e8b03168d04f609e813082eb2bdc5c9407581460104a1d96291bca010403a84691be105660208159287612141348dca82b337041338ffe823f13ec63c811f2e3a370208fd43b1c41028e3d895af270610343d687210a6e05d40518b7318e2029c2be8b15043a047c1de8c8b032e183c6d6943b1f49047e2be8158814715f40518537023e108c0fb894502f65e0c2f587b1081a4e0cad78197038a0d5a0fbc11f084614dc051817b0bd605d43d687210f6210349c195af16f6183c2be819708863f6a08fc1750f5a1c84ad78bad014605d429b87ad0e424e0c2be811e838b05ec053860f0ea636b405e810308da3e9208fc17b19a62d3c30787b8814705d429b80a30cbe1eb439087b1081a56bc0fb8bad000605d429b80a30f5a1c843d883e3081a4e0c15a815919722cdc1de80a7043a5bac4358815038a177c08f85b483ef1ec420680a30cbe14dc00181750f5a1c840ac8b3719f6195c4328b0c82eb1f0c0ba4159814657949c1939f0bbe16cc0ac954f2c7a1a6a0bac7ad0dfa17ec0fb857d0a6e1ec420695af032e14bc18e81f702ea14dc1c2860f2f490c7629b800503ee15f43d687210f621034ad78e57063a3eec8b2962708862becc4b8fda863b1d643ae846908da3fd47f48fc312a63e920fbc35d0afa05d429b87b107c610349be81970886285c0fb8c8f1852183c9b38fda83ef0ad41db9675162220f48cd96ea82eb15f49c1835708624e0cad785370f5a1bfc37d87b107c6103422187c318ea2dfc58f8c35084208740ba92f1026621ac18e881b04d65cd40fb4431a70656bc58b85370f5a1c843d8840d06ea10c43e18c750afa2c7c222821d02ea40547db8c352bf63d4c09983568afb14dc051865f0f621034001453781461eb439087b1081a4e0cad7939f0a6e2aac54f8ad914ee2a5c97888690afa2adc2d391a31591169e29b87ad0e421ec4206939f15b256bc53b8a970e124e0c5558a9f25e221a457282b50d3a1aac39e8adc8afb0ad434e90df15c914de05193830f862abc364853723462b3229bc7b127062abc36483852f4e10341f1857d1286028c3d686fd0f620f8c2069383273e177c2da85b3073212ac3cb97670d8e14dc3bc457d89c62a8c15a917310d61f5c33c8a348697169c1f340a381461ec4206834b003e110a1a5c7ad0e421bf43d8840d27061f342fd942306961f142d28d168697) (ReplayFast.packedGroup 6 0xa5408a80490b82007c6c2851b0ba2011c0758041070a044a285c85516c2425a23cc4790456142c2bd857d07ce19ac710457d8af6057c6cd850b0afa1704710457d88f205942bd815f1b361254020838510aa360a2bdc4790456007c33b850a8a3735b41028e068a1711e4115816502da386c6c081a907ce199470e4479892a05cc0b2847928fe258223cc49502ca05b42858479092a146c2a0c66b0c6d146e24a81150b82251c40588b730ed11e624a815f02ca11e44b0450b9c3636040d48960892b057c28581cd02be05ac03e851b1b1e35646ce81ed1b26134c24a451b83ce079428d44d389a6510a28dc1cd02d601f46f98d6d1c0e1504a21851a8a8301f4269851b88d2379a269d57b066a1c94269450b83c607ac6ce449588d23632244c4c3313511e66cd81a91add0f162298810863b15142a08e9285cb5ebc656415b934e07cc0fa81ed1c7104f60fa81f31c91018e29f84a90de1015e72b81f11e4900be020822f021603f4072963d090a0314119865f0786589c0a9805727725594097802f005a018c25682e504fe04f420a84192e5e0b1422385730fd60c7418697c50e6639143cb874f0ade06045ab815b0d821224945413d8c5604f2031c02d00824eb42218063000209fc55888470b3d018e13684950a35015e0a98041045e042c07e80e52c7a121406283c32c4e0f143cb805709e646bc92e983e80af010411987970cbe50e4285805700c615ec2be847921f63d7477685c1022207c4ab4457d852a0a44145906d211e08fca69457ba18a0a5487b450b8a163ab487b4057808208cca1c97e10f2e15f430084c30972015c8938e8d223a07c48f2857a8c03197c353928a8afb431423490f689e7172417f826c878b0f0c0a980412c4e58f41198485045e031407e810b078a13cc3cb841508320b142be8601307e1cac18691b9164a1b341a498592c5d18065ac8b248afb0b142be8c9b16b25cb413284472c2d15f63cb983f0e5653241864437b25e11a440843c5808208cc2be86010c560104117841508320f14399818f26761f2421b460180822354119457d82a615f22d3c73b1dfe06fc6fe459593822e3a2bec041045e042c3488232878701041e14577ab96271c58c45738df64ffa2b7c56f19e21f0c67a456f8f921efc679456da28207c474c45378082065c20a8621072514be5d687bf1755148673a875d1d1906f67758de9037a21021e1c485078514660cb918b0bd914162b990ef2162624475344c98eee2332263c2c507be0bfc9d481ff02060b14119822f02da61a4aef8965020608bc0b68aef07425cf43fa84c683971a040e590811f190bfe25585df05fd12ae25582a7058a0f641ef968901fa07fc1078aa50612095c223951f2edd12ae255802305fd0a9e9d482a71cd9131e2428a0c854f0b14184972b29d61e5c15383df03fe58f437144ab898e1e5c16284c9021612aa264c4c70f2e132426ec695035d132616294eb06122754b95989d27aa2a940e487ed076e16da263c2c52e5653ac18482a709b21b8a25ac5c30969122614a828b212500ae0158af9197911e66b08e2d037a3a0a21bcc79139510c6b21829a877b43ec7ae81f11d050ede1cd8c3086332a4c87d42ff858a5cac23c8490854705a48ec851910b906760e689550a4206744f1418f93e228cc5a84155831e17f49158f6f077a055475a82a30276366c0de831930ca10c2151c3bd02aa17f49158f6f16123cf4b138109046605ac18c83b71b360bfca3599290656211408282a306f505562fe815508632c2479e43bd9eb2118c7b743b7837a06dc75a81551e79063e2fe8191031e5464af2803286333d847b78eb506230e841c581c484d34ee408c84a52e7a023cb2d895882ab4ee40b281ff2c4e3d640aa8f6f073211a47b0415582ca07fcb1384631eb1054e2ef88ca81bb1efc55d402b86ae195c3248b1a80131d1400485890056012e08480fd10f500ae3a4858902d60fdc1179939247a0eda004c74502d600ac346804b07ee08bc3bb806700a2002406e815300de1874c4387bf1532258c565415382d608bc028988281bb0fdc3bb87210ede3dccb90985480131d140b5804b045e014455d8745005605ac025822f00a22b144228aaf0d1a0fdc3bb8067327200240aa85ed02a608143018acd1436538406e848915ce2b6c3c493e9106a56ca0aac745005605ac025868d07ee1ddc154800902aa132496d41558e8a00ac0b5804b045e0144562868d07ee1ddc03384b332720024422865f05ca2b844118a1b01ba0604787815530ba2b6c557849f22ae453c365856d2515014632f8a0704d24972025c74500561a3408487910eed00ae01585970d2100aeb8c874502d621141178a070056012cc0580b70e021d2c01486010ef258cc50d88452bce01bc34890b11d4e0d5418c90ee809700ac3a2816b045e5c6450383f7001201bc34883bd0bf616540658a1b00ce476c1528f1b22c243bc8b18e211fe642c48458155098e012a015c74502d608bcb8c8a07001201bc0ff86912bf617b41de85fb0b2a286c03391db1e363e3c8b08ea7228243bc85881551049002642281670012008c2cb859501960a940e486b70861002600488450f221ddc2cb8595050a0142004d4e102ce2114154810900ce032c1fb993914e65fb49cd9763070a0e6cb1e8823140e1a442d884dd0956))) (q (ReplayFast.packedGroup 6 0x9543c885b73066123c26883d912e621ccb6594c084bb09540d793ad1e8612aca76925d074a1adc49a85850b621e4412e956b054e19ac07a42a7aad633642ca8b6d2e4a277c57d425d84fa5c3408996cf1e8e39344cd936f209d0906065888f24ba0954a7e8241074a18c4c3e81ae848353f408380cb111e497412a839b04821ecc0274241821618c40d741078196223c92e825507420e7c12e810b020e04040d782a7048253f43184241848216c496f4241a3c6098c1208b292a31097612a83f70f2d095612e825507420e940b788c1054a006c3ca983323722ca41ec42a3891e11f212ac16904aa0cbc30f42558f260e7c8dc878f054605a412e98332eda0f7c08c96cb088e0d2404a8585136e006c12a85af0ac90a8eb2d83d927221e4c3c7839f05ae60ca12ec25d2cb60f641ed818d05a216bc3c792df30661e4c15142d184ba0f6438195192cb60df212ed64309ae0d349b982d1031a082c12e83a1074a0c9c4608431020e16342c9925d0c624dec2ba8ab30a09097616883d709ae05a418887250fce5744187825d14d10c46b21879306220b5c1cf42d1a6e6590cb2e83df29661c0c38282d106fa04ac2d795230f4225a4108437d87420e9446082a52be6098a1a6c4d70b2e0c9c0b480cb06220cbe1548966864f22ac1d04311a6e6148a17ec74520fa007a16bc10d29c50a6e4d6842913c108d63bc8235084a2a6a11ac42d0ef108961fb8776826b0fe42008c16801712fc00540bd808208cc8d787af24ba1bcca1580bd022d049631c8327283208d2089ca4312c103e60b583c2819b00243cb404782da057c023822b044a007a030c0410389011e0b5815f1b1e011c22f8d90808f011c119816b02be363c00b8d8702ca01dc03e806101160df406683d30af503360cb86ad082d022e17a83a280c305ac0af8d8f002e361c03098590af501860b5815f1b1e005c6c3823300c20714045840f0a6d022e3ff857a80c3011c0b5815f1b1e05946b780171b0e01dc03e838507160e346c88d8b05ea0dcc1be94470ffe1064a8e97330e961c841a781fd0bda5a2cadf404782be17446c6401788f2005c346823302ca05ac030804707420102023c165008e05b46c08479002e1a341f3866b1b09011e0238061092a05ac0b680cd011637e43008dfc8117069c1c5808b038903366f786011be5022e0b58086808f01840af816b02ca35bc6c78d9101160c4200bc06102be05940b680cd0456005c045813507cd005e066822b092a05940b680171b02183c6bf401780c205940b680f9002e051c0b6816502d6057c24a8061019a08ac0238077024a044c703834d05fa37f200bc14702da05940b5815f092a0184066822b008e01dc20d834d01f2049408980171c2e37f428d87f107162bd4b3c81c5062a22946eb40f982e603e2023c17305ae0cbc20d804701f3069c2f08df715ae37f2023c2d7069a045414d81131c2e379c26180f9008e15f21a6c17306990cbe16b8173065e0d366f7875f022637ca197c32f089e116c6fa432f9bb637740d382fd8716607216bcd791aee116c6bd40178ff6005a092cdef1b0237e41c5981d286a380c09282d6819b0334119429b9bde378c22d8df8826b36646cb86691b390496b00832f244608a414d828682272b5c2e08ded211a37da066c061092a057c0b2816d0cbe258404580cd1b0235fc2448d84819b05cc0d385e11bee12246fe408b9ade069c6c8406188f212540af816b02da051c03e81130a9e197c115868d0b3e01846cc8d8f1b2e367426181251ab2022c0768545019a0322092c4d30af501860b6816b02be044c2a7865f08f21a342cf822b00fa12540b2814700c2360470e8039024a171c70682fd026a28442ab89fc826b384c6f780491ad2615c09a85450fe20d34a4d82d723ca387a17ec07d02d605b403b86fd0dfe0bf41be888d0f2d04960b98905100e202c3f9886f026a134c09286ff05fa1eac7dc41359c2635a4c2b85452b89049626989fd1c0614fc32e406182d6153c32f84790d1a01846f684891be5018608a816d02d6057c089854f0cbe11e4346859f092a05940a380611c2e361426185dd115a22bc40087f9280e04d40928e07075a37344e8832f1bad018608a854f0cbe12542e08061128d167e6c68de31bc212246f3454f822612540af81650b3e153c6c68d770466379c300c5c10a1515ee2298d928a9f167c24a816d0a9e05ac0b6857a8a9f183c2a7459f892a167c0b68e1302da387433786268b3f05b40b581131bc615ee55f8796822705ac0b6859f022611e40b586010d1a15ea300c5d108d208cc0b2816b1af21254285816b0b8237ca2e8c16b02be11a46c741138226174430084950c1f1a043134601898603e40b28d75092a05cc0af816b028e08ac4b08469116237cc6e38049022a170414796de8ba305ac0b6859f88d237ba2bec0491be6361414a80392dbd044e089815f02d605b42348def1b1e130c340989b1be5044e0b581130af711a46f6454f9c2608cc70b84138cd6007a089c4790d1a08cc23c868d06a205ac0b681130826124428a851f25be1e5c53f94a088270d449b08112844b36643358d9c822705cc23c868d142a19fc08987210e921dc431282250af61a340af816d0082104c181854f12f228d470e8d9d0b8638422bdc16502da104435885b6822719fca2b8630808f) (q (ReplayFast.packedGroup 6 0x3cc82f805f050a469204bc4532085017e02d8dc3166603cc82f809900be14240b0900d0d7e25c48c280970e5e5024b90906905d60104ada89fc812f026402f805b1b862ccc079905f0a12058480686bf012d05866e18b330132017c4b880e5053a5b3202fcdc301e6417c599897100b61d441b783690e4a1d9446295b50aa6161c17482eb0576400481b816700be265c806405f80b641ac02f805d0d7e617c47386d28133370c079905f166625c407281610dfa1c0404c85512e12037c8068315066a410c0c1875106d64d1c6e180f320be25c402d906b00be017482b86bf0da6239441894af04f208ec11e83a9075e40048158f3f14ce43020c1cdc316660584079905f0aa25dfc4b841619b8603cc82f8b3312e205840c183750b0229aa0c1c1611b8603cc82f8b3312e225241bb9507030608a4806418380b641ac4b88dc301e6417c5999507297e14fc3a8905700be017435f81830da6239444195950946413c238954e8307370c079905f12e22ccca8394bf0a7e1d4402d906b00be017435086d111ca220caca84a3209e11c416b818282c3370c079905f166625c418a833106720cb4ad4900d2a0e499c6e18b3301e6417c284905712e2016c83584fb0a261ca4827847302c2135c832895f10fe20e4a57823b047a60ec80041619b862ccc079905f0a12415c239805b12e241aca96853f2b2a221443c84832c5a4002036c08d06820cecbcd405b80b601b480f897101d65334735406d849e516402dc06d2056016c5998dc31cd603ac80f82fb08be40da036c05b1cd603ac80f824f11822afc142869280b7093c26c80e500b625c4046806d295215542a88307206e0aac154816108123b5caf581c120cd0aae156845482c3016c4b8824f00da52a42aa8551060e40dc1829001011a25a482b9583039a1364072983702ce058479f82a92e52102483294631dad0aa602d8971049e01b4a5485550aa20936183845480db0394127805b12e201b4160824d28f60d0c228424d80b625c4072953080db0b04b94856900da149c04185510e8a19fa041c285294501b6160808d0fb65ca426c85550ec21a54a49405b849e136402d80e500da0aac56080830e620aa4ada952f13fa197c14281cd089e0cc419a8339201a410c289904f049a10240228ed7264e3c0479f424da01a0c5416a902b0752093417a8449206d09368008877106620ec41388b7049a4c940b492c320c9113e3ab824e8553093c3b695d300d9020e127972711a20a1415580830d29093e82f98b101da03cc6e182a9066a410c22782fb206e024c127444f81da417c07994cd1b850aa682f80f31b8603b415494cc871f41f41f342a9b162417c0798dc305560bb4904905f01e6370c07280ed2952414436e4167871e0e2476b81672055058681b820d02c2410c127c449205503de0758e6b06a225c404698b101ee464c82740f7a01a03ac735835112e203bc16a94cc81df41ac351805f00ba093c41788e90da9024e04980ef20be03cc6e140ef81ee03bc70b4093812662c41549209012603b4a548749089d03b675c905f01da39aa227c0933162039423b844f1d7111de04998b101ca417c0768e6b089f52a4046966905da2aa405b4093b162039422780f701da03cc7358dc30672024cc58844f01ee03cc6e188d901da39ac19c8476889f62c482f8eb901de0ce470b844f11b211de23b84050d2d11de154961328121242227d05f1d7203bc70b98b106720394049c369012510c61088960885b12e425f914f08ee451a1fcd1610d0245721f2c1f70c610ede020964307862a04b9087b129ba1bcc1ba801f07ba0edc754866b0ce616b480d43b795021bcc9b294dd235e1ec41e181170b5a16c483e8b430f2e0efc1db823707ca43c486e86a320e90f763e2961a878708cc020942703fe5d021c6c1db1b0d0e2e10f928686fb23c4aaa432f9d1238dc1c68e6e862329bc30184f7006506be3c08602820f0874520401980321f14631401998a6041c58581af18be2a54020800329ba0062083c1af020e317a0d7c7c318c5041e631806f108a31046178657020e312c2d293590fae249c47d8c5c820f1ab43df8c6080c7041c03187770f2239b2031d4dd020e0cbc18892f5025a5d8c1be838b14e664e41ec986b035e1d2419b96cb0502063400f904505fa16b42d785e3099a1e4cb1287e7309611f49bd887509fe018c61541af86fa041c1c58a7307b261acc9c83112ec6537497a832f114e06bc07383732c8641f4b86949f0c6d06be083838b0ede1c8c53983d906fa537497a836d078606bc223818d0c610f0e1b6810707161dbc391993914e60f641be831129ba4bd42d68447031a24b4822937b19be64da1c5c311025a041c1fb86d706da0e2c1ec8447074b1e3c17e438b921a1e441cf437d820e0f7c3818a730f220f34486839e869b0acc3a04311874a041c188834d07bd0c461d2810706220f641a6c703079a2432188c311064f1e4c1d0431b8f96255a188c3a129ba041c011907d003e41f4011895130d618dca4f844716b25c32168c4cf07b90a9e9a58101247e038212ecd5d1b9e357a12ac31b1ce60c5c7404241865e32fa083c107078204b41d0410784aa2934065888f24ba0954083810d197e1df41ec83df21b206bc2fc8630820f032c4478255020e0904a6293ad035e3d0c255825d0736) (ReplayFast.packedGroup 6 0x1ae077805d0576047c16381ff28121044c2a820f00d651ac3c994bb0a1e168417e406b823e0b1c02e82bb28121044107985501de07fc21f82c10e5e01ac152830d143e0cac1c982fd0a2a525a152c11f058e502420880ef24fa10fc19481ff05760174152953f05fa1e44a9c9525092e5f5a163c0ef24fa0d6a08fc0ef24fa047cb6d8196823f49f402e94090822103c4bc811f058e07ee0fd8034858f1cbca04840f0822047c077927d065225f4163805d003e0aec168821715a256a49a787930726145483e42d185f60da41b38365081e104408f82bb01de5734397927d00ba046cb9f80e705a247f42dd84c085a318bc393907c85771cbc3d7831501de1cbc16a927d00ba10442078979032e0734030804105a20bec17a82bb04160cdcb9f8119065d0aee20782d105ea0bec208927d01de065c0208061039a01744bc82bb062a0b541b78339042e5594197cdcd0ed60cba1b7c0ef0e5e49f4b9f81190536421a163c74d01b20b1c10a42d180ba104493e897926720aeea048411081e047e02e8233008201849b082ba81df017408f82331342017408f823301de4d8416843598f8a007a168d27d00ba047c119801f05a228d415d877906e25df49bb88c324e61f1451142bb857601741c2927d1d9a08cc00f829b01621f1454d83bb22050aee18a805d146a0e1493e8ecd0466007c0e682d50836081410180b12efa16943e28aaf15462a6c9bb8a63077622f44618e8910b649cc3b592ed078e09ac37582bb0396475208fc05d06de0f9c08f927d2826502451a90690f8a2a8c5668ae507022b8419d869f2f9a28743c68abb15b61d242a5411fa4fa01741ac805d023d0dc63e28aae85770174b909413072618141f385cf0e5e49f483487c515ca191c3a4933b2626039c2f286e105750dbe93e805d06b35c84a09897900820c041ac42d1881e0b4208fd721023d0d8602e817486bf1f14551435ba826065a05bc7ef20a24c5405b43599f4e285c3e294ee86ab49f402e823313ba060c821434180ba1f1429d433ba6c22aba199c6610cea43ac33190ec866360545d6431db09e1dda18bc63b171d0c2e02e823302890c1e55d8ae1093e2b12182d1ad2ad50c0602e818285ef4d9c32d842f1ff50ba622393af08850b5e8d79508858708cc1c742ad851a110415540e98dd219cc33580e885530aac14680d9055251a2155d28920861a1489f42a980fa0f3a14ec7c52df909e6185857684ab4c8418e8e950a8e44d2129c2352c1a0a6a127c837203109361f19409124109265078b48848b1dd4a4e8a2c80bb01743158a4480bb0a142ef805d0b6908f63cb94e70b6508ee1c083c884531d2c4bb42238e66359201dc6970d22638cc9c816d0075020604080790b39083636b81e78bbe03320e0c1cd0cae19441114183820e290411083e682ff092436284fc82cf059c0b7c7c30f9234c20b3cd2f0f7e34b20b0c7c31409051e315828525ea051c0af88cd044a08b4a1c41478c56233430e82850bbe18ac97a81470992089407e8160828f197c0a3822b02ca280477490e921da2a447ad41618c560a142ef861d02c221ec4664161943652348768f5b21c60924c4241598c2205dc8fc946481db192c3cc817f0f4603b2087c0fd0bda3b9a07bc211232a2312077d72100c103b61c184330b4a247c33c85a51e8103ae12a8500819f29547a940b992fe292421d8e5881330e5c9e58244812f079c0f58e4881273a240f18f62811b51ec73e406d800a39a202fcf81086101762ef862b0d221a540b2815880b7130c8c3401b803603b402f98b100b60bdca66405b80be006c076808d3162400405a94bd206e016c8158389073e018202dc09300370264036801b201a017c072805b0df61c0c22e8e6b01d6407c14e837a80b7026404b82d50036403402f805b20d601741c8901f01d639ac04695e712d2464c27d85290a2e0b0c4f29057209e043c81b84732002120c351887f105a094c1c496332055026604b801b201a017c16080b91cd603ac04c901e81730d04a3d95e6812f025c73580eb203e006c806805f00da0a744de809986660e4204bd4cd00bd01b600d900d00be039404b901f01d639ac0468099017201b49264099812e407c0758e6b0036403402f95e70a2e1604a5894a8812f0d5402f401b80be006c73580eb203e0d5402f801b1cd603ac80f809730c640dc072948f08be40aa04bc0cf2056006c73580eb203e026419b8096819f006c73580eb203e017c1c8801b1cd603ac80f805f0e9a1d2c46c80cf050a2122067c8c109b9026600d8e6b01d6407c1c8805e8037006c02d86bf099651c200dc05f0132006c07794a90aa2033c80f824d295215440468969285a63fc2bf918506be0d645ad40ef80be03bc560901e81df026402f808d01ca1f6c1a8801b067a114200dc01b019f2b0402f401b80be0234135805b01ca407c067904301de52a4ac189692b7a14fc0e6820d20ae3e9c79f8115094e41940b7801b054a40041b080f681df026402f808d01ca2032067d01f00be0234135805b083603bc3a880f720020a940b097852486033c8164161811a4774a54896908ba154417898fe81df407c18b809900be0234077836117d903be80f841b04d6017c02d834705820b24067904f06b60d8422580ef206e0c04800409980be1bec381845d06720d0c1b8405f9b86))))) (q (q (q (ReplayFast.packedGroup 6 0x1f14651411d806a018402e8b730f9a2dc2077c03500c249f402e8b9106ba347a05ec39702f100860b180ef017a047402e803f008208cc01a806124fa4e0c01081a3162e28ec6614163807e058cab280ef00ba01041198301006a49f42d689790036407c14f8f3f20ca053c99c8895041e61543c893610b6240042d1906120d60a4c8274163807e017407780bd023a0104119927d030e50ac4d5412f806a018402e816281df00d408f806100ba459405e811d007e0104119830124fa4e6c4bc8faf112e41cc09787ab0b5a00b42d88797269a511c35e40bd807e010493e819700ba08cc180803500c202f48ec91d722ca25e480f902b08b6264481b40bda4fa00fc0208197023a0174119803500c202f41e98221105603bc229916527361582077c05d007e01040774163853a586a08ec11d024b01849b0963a823b047401f804100ba18dc03094cd04660494a768f81041e121a092c05d046649f4a159338823b00fc020803500c249f43e287cd169e2eb469783fd024a27ba055c03f00ba0f0a01ac03505a249f402e80ab0576411408e933131ee22ac99c411d80ba49f401a925d05a202ac15d9045007e09e400f840d2e3207dc390806102c661d408e823905c9058e3ba874b051a11049c5411d806a0f043cb86d72e32497415282d100ba49f405582bb208a1d8443e8a7f0746059499c40ab806a0b4413c97190e42018493e805d04924114055811d078259cc152874b231e060455f85150f2e56a49988163042d060601a83c100fa00fc13c925d081a1c84030927d0ede0f343c782fd02ca0e8c1318329078a644208ec24924ba1034b8c872100c201741fb8239023a2e9c17e824d009d04761e794bf24fa0174a83811d0a2a134426b934f0eaa2b42055c03505a2092492e840d2e321c8402e844106561d2c1b5818107ee1dbc28a80ab07321ed20c0c03505a209e4124925d081a01742208721065645b4030803f231e0cd48db927d208a007cb8c81f900fe0f0408e8abf074a4cc4ab6816521b2374434081cb030230f2152c0610475092603082a5049259ca168c03524ba103402e807b00f201dc13c82d1109654448f8830b88820f3a168c05d006a497420682792e320b1c01f8721003e18bc0fc81f700c249f498a904505a211043a587752e36034c172c2272672370c80f83971f450b4603d84af00ba49f4822803f00c207eca1d810b01fa381c12a82e4858f01dc03d841b051a1d2c425974684f349f401a925d081a065c02e823303f2285c13c89dd139d07e601a925d081a07e4163827985a201dc03d927d007e4974206819700ba08ccb8c87210e924c542c6884b2f62111413c8c770c2616b48d042d180c20b44152886104750b4692e840d058f110c92e840d05ee0d5215dc061054a4c5c11d42a58e424c4c3a497191156013c1fb87970ee209362d6982884931c84030824926261d2442580d5261108ee1e0823a84930f042ac823b8bca04b43cb8a5b0b6d07e602e8358806b00fc02e8041006a18dc3e2803500ba00fc020823306020884030823b2a3a40345a581f90dae4b7c90686be83f30184a7c81f884771adc124900083f300fc0208b0500ba0c04119902b07762c4201ac1f7006a00fc020830100ba08cc030927d2e3208840fc81770c5e0e545258dc2844300fc02e804124fa50aa0fcc1f9007e018402e925d00820c04119927d1f4e1ffcadf904303f6109ca2386b72002092c63141f9ae3200fc1fe805d24fa304c60c81250c5e300a01ac03f03ee0ff4217803f00820c0402e823300c249f4b8c925d14a61f140fc80350ffe18bc3cd830b1b8507e693e805d285507de030927d00ba07dc0fc803f0082018402e82210c6e1f1457d4221a4ba0f8c01f804106020174119927d044210bc5294221807e05dc020806100ba0c041198ba10c722e3c1c58a2116d907dea6e806124fa01740fb8b7116d210744dc862683ef018493e81f70f8a01845bb8061044210745b6422180ba00fc93e925d07c6182c0308b8f307a12345b641f9972207de3e28b96807f0d8401f8ac481df08cc0fd403f81de01741f387c524fa00fc20d8acd0b4a1e74570869f00ba3b34b8c86050e420f9c030823505362a6c3a59741038a48fc16583e1084e0dfc26f817312c20df447b878d117e2b6c48e86b7160e2aea08fc06124c900fe02e83e724fa5df401f80ef80ba0d2a01fc03f00ba0f9c03097190f8a29ec54d92f110d61f5c9bb81f7155d00fe01f805d06be0f9a01fc0ef038a01741f38633007e018492e811f07aa1f1401a8a7b0bb64ee40fc877908f62a1a0fcc05d046601843a587fd069e613ca8e9086823f01741f38633007e0f84165806100ba00d423d89751ac903be01f974080d7157c2eb403f86c249f4566806b01de05cc0308a7b0ef20d4c1598ae10882509c0e2803f153503be030806b14f601740b983e70c6603bc5518a9b25e221ac3eb9377067503be02e83e7087e08cc4b08183153629d44ef81c529da0eec815406b80d601741f38607067501ae2d2805d07ce18cc03085f1118649cc0358a7b27662a8a035c05d07ce18cc2d285f1118620740358779117e21340308a7b1536224c570406b887e258454d822103f1018603580ef02e649f402e9721282609341c98979032e181400f8061008228d43bc977d1ae2107c2d2823b1545) (q (ReplayFast.packedGroup 6 0x2fcc63684a11a9d0186320831680bb0084b2e863100ba583400f80610042124401087cb0f8a2fcc5d78c6d2c6a353c67a8353281e0d32030c021267e00d4a6a87cb0f8a013c5f98baf1a9231b4b1a84e51a9e0acc1a9871711dd017601083e504660084a1581071f4e00fc0bb804f32323482027c0210f9664b201fc0210c6e1f2c3e28b50806b1244010c021009e509c010804f2faa013c010840d007e01740558061076e4d84be980a324fa50ac91989ab0b5a04ac2d88a3d0602413c79f80a324fa0174a1590650042013c030840d26c25f4c6e180951cd6487401a8a81015e12c42cc905720fa417c2a184b4815f1bec04a927d20f2266426595fc81570084ba0804e814702ac027c05d009e0c4c28380a3015e057cafd80c52ec60472057c0af01b6013c01a805d06260184495828d023e176c06b8344823f028c057805d009e0c4c283823300c2086496294cd02ca047206bc05d009e0c4c93e832904fd028e05780db009e028c01a805d0626018449582332e720a32057c04f014601742838233040a02bc220874d274102be01f805d009e0c4c283811f02ca031493e9045046607fc00f80a3004200d49b08341015e3fac70b83990356449a057c04f00ba047c220831502ca08e407283130a0e0314119820324fa411414f820503fe007c05181cd006a018449580d7068243a47c48ea31c2e4424057915d006e053414a87f10b5a16c43ef915b085a452208fc05d009e08cc0ff8061023a50eca4194f6823b0174027927d208a00fc119801f014600d46e8947f0c5e0d02077cff11e32069470e40db809e00fc02e8233003e028c01a831300c2141c93e80db208a576c1a080ef023a047c252862f055d047e10c89a932210476051803f00ba013c18985070042059409580c50c5e067c24940ef80ba00fc1198061299a03f40fe957f3221036e027805d0466007c051803506260184495973901b60f7486a40db80ba013c119801f006a49f43e689928147013c02e8233003e1f3402e804f006a144428398c709ce08cc9b980210216524400f987d0f2e3aec06d80a308825d9c24d841b0d8e49f44c9918502c6240c90c893a814700fc02e804f0466018401080a330ea00d428398c730fa0c4c4959469051a04bcb3740db80c20174027810b292208cc01a8507062622049b981cd125607fc2ed8ab10fc9013e010804f0145035e01f927d00ba1f1416f404f81b6035c02785ad24fa0ca4010806101de0b5c1cf40ef809e035c08c85ad24fa017406d85b10f5e46bc9b2819b012a50c408e8329006a01843c898c32a3e41f49338573051a11041ee90cd20de09d46ee936f21ad036e06b804f0b5a0474010803500ba1eacae6839d0f2e18bc2d886bd168641f2027c0d700c2013c3179602809f013c08f811d004200d401f806124fa017408b80db01de4494563982528a1047e0108327009f49f406b8329004200d4030805d0f56013c08f84d70f261e3c1d193610b56168c03c90c0823f013c93e80d712fa047cb1096dd023a065c3c78793039a00841d191b9133e00841c2803f24fa017482285610ac61a1c43a900f1e7e446476b411f823a00d401f806106ea047a027d27d01ae065c17e8021023a49f406b897d0652065c01a8061009e082c10481410dca04943cb83972a3e614472d81792f3e5fca0bcc035007e49f402e90450b3212c40bc412580ba2afc06b804f24fa065c104820b24fa035c19494d3023a065c0e6879101d1013e06b927d007e1eac027973f02361b949968021023a25f41948197006a018402e82ab042a0a3450980d90a1204048228599290a16844b887d509f6147c13f84d90d0a09c48608124809f047493e80d7032e00d402e82ab051a05ec3a6879727be521426c83cf0202013a0bdc021023a00fc93e80d70652065c01a806100ba0f043c8951f072e6144bde86e5079e0aa428490450b3225c40bcc7d509f6147c3428271024b3fdc76e9056823f0a3422083dd2331047602e927d01ae007c0cb40ef806a018493e805d307a0d744c940d781de035c0bc811d006a047c010803f00ba04940519365292e160a0bcc0d7007e49f402e801f0c4e53bca158954823b008401a803f00c2213cc1297dc81af035c02e801f00ba110c30940d7823a00d402e80ef023e00fc092817926c2525c06b4179824a008401a803f00c21f3c08686ec823b03bc010839900ba04742d68797157e41f208ec0a3004103be08e80ef007e49f402e87c30f9a05e44eb8f9682f304743e687c30042028c30280ef007e018493e805d08b211ac23289d71742325c7da93b11f661c4415a839925aa0284038411d81de00d401f806124fa017408e817920264d941138cc3173a324c3a98d1e82f3008405180ef006a00fc030927d00ba05e45ce8c931a3e1d4c3178cc282f3008405180ef007e0184113817900e261d412741798f8a00841cc8a650836058e01080a30c0a047401a803f24fa31aca118ca31326123468b411d806a00fc030941e81df04740bc80a10302058c22b846d08c600840518605007e03bc0bd935b128903be01a927d01dd04760108035007e49f408e83e908da11a40bc8181030e05ec077d42301dd061e7cd8d9f1f320b641cb8f94830300d4030805d173a1f145d6417980c201741ae87c30f9a2e8208ec11d06ba058e01a805d1926) (ReplayFast.packedGroup 6 0x8f613591b925da46fc0e241fb91c6217c46d885106d20924192841b03f609ac8dc92ed2baa102c0e241fba70e4fd41f1840b048e5aa40e2408d95c22aec39f808d047a07ecbc2423d86d21d2c39282c504d646e4361972d0d8e1ce425d41fb86d21d2c392976f131a554c166408d86d21d2c162843f31520c94921896b2c1a09ac8dc9793011a1b0c36384ba83d74364031406d80da2b320c0c37f2d5501b61c78047808e02bc02783911a462e5c4ad86950bd2179c33e87e70e6607ec59d821d008e0604200806d191e065c50b8445103e140c7d282b30e661864a5d8cbc80db06040369035206e18643998cbd0e464a8c499406d967606049de83d10a061ccc8288cbd0c3201b40f58fa4833306647c582e31f1d06660cc91610b8e45420ccc2e3278d011e1ca8d230bbe060420080af008e21140378009019a2e5c65e8d2b0d8e1b5c38c8d2518a21e2496c8199122e236c96e930b047a2f841428b58872b1f2c0c0439395fe596a1c8c18131c20b541c88b3b043a02bc4ad884500de0e545258dc0808f0604c7080af05aa0144422839505aa2114a1d8cbd167633fc037818107fe177c06680090d8e1b5c692878925b23144a1c891702664b746cd8d8f008e5a4c14284692c4e11fc7aa4391959a0e3e0c087cb064101360268202871b0e34084810b0f1e1ddc2ef8034871b177cabf41a38346331c3df822083471f2c3e281a2805700ac0c7438ba8ba0c24912954d2eb21364534438983e225321c3c2cb27550bd617a81708703110c64f844686fb161c4b7437b92ba1ae47e8402d805200b4504402180420f920c7c021031d0de601098bc86ef00842b74375804214ba1b8c0210b99044e010811286df00842794075804201d209ac02102690d9e010980c86cb0084bef436180421e921afc02112ad0966010825886bb008439b435b80421f621acc021140d0d56010899c86a70084466434d8042234a1a5c02107dd0d1601085c884db0084136434180420de219dc0212c690ce60108466865f0084512432b8042641a193c0212e190c6e01095d8862f00847dc4311804229c2180c02126f50b960108bfc85bf008494242d780425ff2168c0212d890aee01093188567008420b42af80422c9a155c0211a790aa60108aca854b008453c429d80422a62149c02115850a460108aa084f7008456f427980422ae213ac021155909c60108ae2849f008460f424d80423502124c02115cd090e0108c6c847f008464a42318042341a110c021198908560108b4c841f00845f94203804234620fcc021194907de0108d4e83db008468a41d3804231a20e7c02119e1072e0108cf48347008466a419f804235420c3c021175d060e0108ca083030084698417b804234b20bcc0211a9505c6010841882df00846114167804233420b1c021171905860108b9e82bb00845d5413f804218c2097d895025e07541c6412f9b3a073c6d7411f8042105200ac5c30029047608e811f039a24dc008411d823a04bc0f081ed1f3504be81781d51f8d04964d786551575047e0f481cd297a0044afa884f004207147a798bd287a624a08ed1151fa2074c81b40b580420584c074091804202d417d80911f71046ea8c8a2881b704fc9c6801081af1e140489520802b221c00a8898818700843e4852e815f00840b340ab804205ba032c02116da1efc5b5405facb6597420581ff00c501160578723247e13b43a582cb23a25ea405592e328f6011421f898d13ba008421f82cb0466017cae483df00c6500c019811b023215d401f98bd293d017e11993bd1b52017c1f393cf04dd011601082cb0e96164c391923f09da474405592e307c24e4406198a900a60114a4885ed30fa4a041a7823f13f501160108723247e1d2c16591d109da163ca3d83e12722030cc5480530b2601143b8834728ee090c20c88ab025a3aea022c02125c6164c3a5872305960f842c7939123a248fc276947b018662a4029804500ca0da4425970908321ef41ce8397150605c2022c02105961d2c94082170ffa0d3c13d8419008a212c0ae8eba8187065408c85b8817700841c398710c122b0a057c74b0e4614cc29a877516b213b4a8d40ab8e961c8c96585912f6a222c299836d2c45028e010952a80bb008402e8d410c7e346202ec0210c8a195c6834027804e47c40af850701460814c53805c81470c4c0848cbf07c101760108219087e59ccb2e80a2804f638c3c28027015e575a013c0ab004e010402e83e6815f08141f0405d80420104b06805c815700843c298e32fbe4144b06801b014701041f3805d86361de2013c78507c25974b068035040a11ec43d85fd0eee0084822965d004e1b8400f878f31c613041fc937b2a1a08c2013c0210dc21b7cb39876330962afca2191f1274241146d4878f0185006eb2e805d24a2006c05d8029004e0c4200dc05d01465c1c0c182cb0466006c1f380af01565a2c54290570f8a0c1a055c02100ba494437e97de80370174051970703064eb411980ab015e006a026c02116a204cc636401ba8ae2a146e1801b1f5e35f482b80372bea0e741cc906502ae013425c8f3f200240ac2e18291282902bea2b867a81575c1c928965d0156515cab540ab804202ac3df8cc5173e029c6e140aba5fe370a051d65d0146111ca7f40a3a4a2007ca2b80210f961f141d58ae7175e))) (q (ReplayFast.packedGroup 6 0x296c2d83e32bea52f40528ad50b5a16fc0a781ab034204bc2a08dc2829f4d2cc2d83e3297a16b414285bf06ca5eb4292863700d60472052d85b014a0f8ca5e81bb2d02070c0db90731f4203cc2d885ad0d9e28640e485bf0c6e053c2e0811d0baa15e4459853f11123b9428e80b2838711946cf41bbb0b657d4a5e81ab034204bc6e18dbd0cde0b4c31b40a5b0b60f8cafa94bd0e8e0dd404a8119032602946c481bb1b3616b40e48d990cda18dc0f08d9330d60e3a052d4bd2bea1d1c04a8119032a064c1ba83e3036e070c79e85ad0bf2072479d80a511e63ca49ba85b105ba088479c8a0b0cd22de49d4834db0d60bfa110c09503265ffc2c289b70aaa4e442b288c7131d02960db95f5297a1d1c0e18f3d0b5a3cec0e48095023206542fc803703260dd40ab822102025ffc2c289b70b620b2cb45853f314a3cdcc918f350a4a12e41ab931129460294441834d0fa108863a381b703863cf42d68f3b0392025408c819506ea3ce433493750b62282c110438f85fe0c9a1bacd9d036e3cfa1a6d4bd0e8e0f8c1a691e9036e363414a8d8e869b02540c9986b2722048a192c7c506410c7610187c506420a4a115c93f04550c263a4858709b641f2182c305211102c62ef80b084ab010c00184428163095408584d7115602c2110c075044109563ca831d0069012e1f9810b0095015602a835482ff030c0c3411382fe0e6c2d88791022509163e2818683cf01d4152417fa0260e6c1848db31ff20b74764901d0f4e0a92089c6bb1215032e06584590226032c22b901282271134065c0cb0226119485e411388da032ea3a901480ab05fc0f3824502fe015408981e70dc20acc39292fd06ea21142218325286e032c12a41e782fe01bc0f3837512b60d7a0bfc1e702fe044c02a86df0eda008c2f487e7056505fe0898055021220241c780090566022c08f411382260d340bf80cd071f17a4b13417f82260d3408480550dae1b7c37087630ed21db41fb816502fe27f4221825482ff21149d0817f14210d3608985df019a1db40114245ab460332089c0550bbe002422182f7069a43cc23490bc80ab01540f383750bbe0abc73681130dfe1c0c3c28245070f26542da411383ce0dd402a93ad108a0abc736973d00de0f64b9596cb21b2044c9dc838725b61874122921d28e50e1e863846921f10abe3b686e10dbe1b5c42282af25e9015602a88450bbe033436b86df0dc21db401182af821232fc404888d02ff228c96d405583ce211402a98e3070e102c1c78447247e177c011817f01fa08ec117417fb1c60dd42b991e52f2e0abc0bf846916ad0e3ec71878503ce0dd453283e1071e616c2f692ef1d761d244a0438f8dbe0954bcb9253243a12b212ac37504a90e1ec71878506ea0e1c2238a6512c205c40178725245a01dc0708255855e52345ab845304a90e1e5ac817080ab079c1ba86e10dbe1b5c422876700aa032c223923f11460a142d940cb80aa032c53281650d1a16d21bac79500110d7e7c2902908da42da157ca2f055d0c1ebc4971f1cb90ad62b68f7a845728c4833868722b9030e11587bf0436030c0288a7a84571efc3e58ba0843708ac10d87cb0f921efc1ba8ba1171e01bc8d1861d0bbe2e145d484030b6a127cafa8f8302660192148c01b0bf9086e3df8a7b052208ac10d87bf00da2e3c2d281770be2230c40e938f00c90a4630887bf008d08b63df8ba084571efc57d41eb8c7e48d204bc7cb0f7e306203ac07507f610041f181c5012e59749d481eb06a5025e20083ff0f7e29ea03ac4010085015eb57809700ad010e03a83e700860a4203ac075108a0d4a03ac0430492010c13a822b146a0ad403a827906be09ec3bc869f04590ad60218275056a468c15442b5946a08ac211804309c6169432487c304e201bc2f7829b88ea09ea021c3870f7e010c29f87cb07ce0ad411583eb06a601bc3c38adb15360a6c57083070f12177c1c194050e7e033446d89b0870f1efc02187cb07ce08ac1f581c5023e1e2c1a9884500de28d45578a9b2f820eec2ef8acd0012187487c404386a61f2c1f382b504561efc55d8a9b15c20d9c021877886cf16245ac42b584560fac3e583530f7e0f9c422806f14f6295c15a829b15360e0c2ef9757019a1e24171c6d715b50b463e582918f8a0922135c0090f2a0efc2f3937300d21dda116c4e10e86194c2119771124a59ac1528b592a72159c363843504f508aec4f8290804f09ac1718027003e08ac116835307ee4de2013c2e304d6197c18997e706a6009cc3e93730f2e0f6c16883a30dae102c13142e384d65f9c5af80410cbe596cb0683e108f61bfc38180350ee20adcaf98b2284d709ac5af865f309e0f844ba803484d705ac135865f0472042c013955084d709ac00f42cd80120d4a135c3530bbe00220e8d02f039a3a2cb9b81d1265e3f1a123d6a1059908f61b3863683f70f4c03191d883030e1c9c683e0816f1d2c39282c116b21ce450f408d95360da43a58725011a5e14bb7843f131a57fa046c72506d20b140c091b9011a02dcb96418186d22b8434f82c504921e6446d88e310a2217c0fd91d3159a08f449481cd087e0f8c2059243038a09ac3c5837f0776060447f83b50b4a142a11ecae103f652ec55d873f23a65704471885f11c2227c26f83690e9625843278427047a5dbc05f83070a99) (q (ReplayFast.packedGroup 6 0x8a143c287004505e60bc8022854f0a9c01143cd916a008a070c0e100450f2e3a8872687931d44b1443c7ae5a008a06ac0d500450f164f580228787287c01143bb914e008a128c25100450ee6422802284b3096401143b790da008a114c22900450ed6c5380228767575c01143b1947e008a1d7cb5900450eae4dd802286a71d441a943a9a942008a1d3c87d00450e963b9802287375e8c01143958fee008a1c8c7fd00450e3e3c28022856f0adc0114389ae56008a1c1c3b1004504e609c802286ff491c011437baa82008a1bcc87b00450dd6c8d802286df638c011436d9222008a195c32b00450dae922802286d348b4011435d87e2008a1aac84b00450d1629e802286771f9c01140818102008a19cc7512c010cc63a8962c864f1d444954325925a008a18ecc9b00450b8eab9802285bb1adc01142d3993e008a168d76500450afe86c8022857b1d44b0d42ab87ee008a150d4c100450a46a9c80228517500c0114277af76008a138d7850045094e4308022849f5ba4011424da3a2008a121d5c1004508fead28022847b41440114231abe6008a116c7512ba50886a6a8022843b541c0114215a8e6008a107d2df0045080e940802283f31b5c01141f786da008a0f6c76d004507763b4802283a71d8c01141cf8ec2008a0e5c74b0045071e3a4802283871c9401141bb8e46008a0dbc6df004506861b48022833f164c01141958b22008a0c9c587004506462c4802283070dac01141678eee008a0b0c1610f961efc5f483590ef1058610783250ef104d6116816082673d6c7de81e31d0100d6adf8264804704d40118167006a1844099417d8c9a649a0bdc1fd0a3105e62c4842082bb0f8c1b741599c52218a05dc1f30711024632f80ba80ab5f94048403f80aa00fa0aac1cd0a1505161a28378826705e457241218bbe18742da88d52bca16cc9ba86912a9e1a5408591a309a253642ce40ed88362ac205ac1cd028902be55e824881031c8cc82403582f22b940bc8d17015e02040118177006a05e40e6813513d20564461878b0f12205c6108d47038e05741988b0d0c1a03b465140af843a020201ac179026a1c643898034810304d44e68121047a060c00f403599a605746a34023815e00d446a8035016a05f40e680af0c3a1c3c0aa840b02f6008c0ae971d033e04d41a98371014e18646cd813313b1008e0be81cd016a0554057861d0bbe16d41ce8399025616cc8d1879709aa1b8ca68848505422714011898f032223f40404155815e187405a91a30806067c0be81cd0e1e064c0998155026a0ddc3d38f69093e1efc6a6419393b204d20bec17d016a02bc0c69811026905f64e68134816b00d40cf81951b9202bc09a844306aa02d430e91a30bbe16cc387837723ea27641c181350f3204cc7bc8f751ef6354c24e85bd093e1e9c3d1890111fe219c491885924de4f4c935917724c20ecc15e82bf02fa293c0c9419f989a2c340ca930d0069065609a8ad30085064e1458276830f010402141838f9604d20bdc21b026905e63df813482cf01d409a415da6e2125c3c785b30c5200d209ac1d3026a08540ae832104e1057632f8034826b067c0c181ed026607340bd813504e208740bc835d0cce05ccb2e9251052205740b385df0c3a468c05385b30e1e41c40e791f5093e365209ac1ed0cae04d20c1c1ed049e05ec0c187c50555060e1bf843d0266177c8d181cf27de249449188df10b60ecc1dc87972fd605e20bdc17b03da195c1388177043a4e3c33388190dde252a09ac18310ca09c2089c113026a3a440ee9114822740bc72f81f5206d03d61cf80f5046e19b40898d730b51053e1498133053904d60f09730803b00741d381c4825f04bc11887c1040504be3dd87c71a11046e0298c9e80cf019c00c811b0f8a1f0c21783ca823700fc2138243007e109c3e58c5a8033019c02a8427085e115c22c8019161a1f24121401980de211408d8173084e10bc2158a9b048630d4436874b0e32086c053916f2d0e204c40b86f71122246c28692d90ace0f3400c411b885e0bdc2159655059621b418b40678236019c090805104a5046e033812f026a046c0a787bf2b15053e11f8423049904d616583e080cf019c01a812186b20d4a033c06702e6048409a814b85a20f9a09ac06f108a04d40368249158a2abc2d284e30bea1f5c2ef8919019a4b6417141358f7e10a414e412182420144097c12f0f8a5c42097c33b0f962fa42128c5a82430484033817300a2073431380412cb611643e2804f0c161f2c0c38243063a18ccaaa96f9117a07dc0d188a90296327c27381ca82430c8408dc7c50f960ce40fc4067831a010c033811b06b20a349408b5923a654e449e974880cf019c0c682b300860d6422c84572026114c81190370f6e562c81b92cf0cd623048194067831a010c020845708a607f408d83590a0e0a3494082b300ce42ccc3d83a080cf019c4ba927e82370d6401a40cb93ce508409040a5814a616c2d681c8814b020cafa8a610b5a0dec31b912526960d94292806b0195020ec2d83e3297a020c37c98c1012a04640198193032a046cc3582ff014a4d2c2fd40a58d2e08ac1934083b0b60f8c0528095023216b40c981c9010641f41f1813500c600d2041c095147a17e42d681c90232064c08097ff0b0a0b2c9d7852501064e4401a92e103f5) (ReplayFast.packedGroup 6 0x1a0c766803f2a02010a00bcecd012218f41a04013839a001a005c0fd0016156c123943680171bf438283472da9001e015800700425f1401f8a03038205dc0234007816a50e400b800b007e004c003808900f1005e01f802b001601e4a5e8017016a0694c2d8a5c802f36740f28e06802702d401f800b00f203f4a5e802b07c6444402181ab00d9002e034802b016a0084242800b07c6004ca5e80fd30b6619c269822f002e06ac017805705b6032c0f3838505fe025a02bc147029243ba017cef508b63ba2009c00b005602d401f8013034e06ac0174013801601a42e7802b004200fc166845f0125002e05a963d00d2173c0158021007e002c0098057050a0b341a980930f2e010c1da948d00b22ce40f18469055e3a0202cc0dd04f1015e0108125007d00be30b98810151004e00580b5090a58f4015803f005e185c0819881018a473405480930352015c00980a11ee214c402c846902650286009810303c63a4429884691d02016619b82fb2ce500be00580b500d2173c0158021007e02840d28059050a02a40b29627005e04cc23480930732041c00440a99c6e078c75b400b816a1214a5e985b30ce134c21b800b0113008405a80fd045e0d4c02183b902de08ec0b8400b804202d401594bd01fa08bc00b808900d2619cc2d8ead090a134c14f803f21920c647b88295022a002c142835300860e3c1ef400b89a643240788eff225e02a400595c305aa08dc88d91271c6a1acc035406d834e020c6c24069816a1214b1e802100da243c05880690f1e03ba092c14900ad03be8af823e80db00ac05a806d02a20494afa80ee82a305440108691059a0d4c8858797008611a4157814682a302d4015806d00420a144ca916101de05261a9806e824b00ac05a803f00da3e3407781e330b63a92036c4852c7a00fc06294bd02be253a02cc02b007e51fc0d695f500ad00ae01580b5090a58f401081251fd601b403783b91fe61a2c10680cd00123fc47e284c30292589c0e9815f02ca10147938daf01e63b1c96d8059093248344518fad05f20a8a0a4c4691f7901b6092802b00da15c2092c0b500420a14087c68f070d01b601580b50792589cc32822d02ca01b422182f71fb901b6b2e83df02260bd4b08402b80560084be280b52c7a0084399818f0f9206441da402b8042049405a80fd045e05b4c33985b021e181401f81c1031e01b403a864b0f2e1b1c3e481f90772343401592d90e2a1e24c224125816a03f4972803f024a00140a1c03f031e0704308806c824b280cb4e8124821f515c08740b5804202d434a85df004102d64ad8021804252f411981432bea02d40a4942b1f5d052605a81432bea052409f93cf0b6e147c1614149a79e16d2010c0b5029200840a4803f046607a405a8143279e04fc11995f502a253dc7d74151816a050c9e7813f046657d401f85b729ee0b84295851f0f9e0ba4b8041498e1e050e16b803f046602d40a1803f1f0200440dd806b088e0e0419a836e828704fc1808ebe816b180c11984f1016a00fc0088f811dca0b5c05d40b5a79e57d427884eb007e050ca1c867f016a0c1425b411f8746096c2db40bba6960dba05cc15102923cca052c0a50176390c0ef8f3280f3056c05c400d80ee5ef4085810301fa042403c8233039a007c159832f0e1609fc146831f0cde3ddc8518e95219e003487e40e1823e075a01ac3d30816070c16282a7297a05ec380818701c2048c9c68079074a0f1c1b58034830f06841e18271074a47ca0c0c3d3297a0d320bdc2c506d2090c0c04087b0ca021cb13416f8386038415383ae82bb0d64021411f94b26452089c7c90f8605ba008c011042600fa04bc187022608cc04b811302ba05ec02181532772061cb3e8197023e09b4b1e802f02be06749ab973c833b169c01f819d231612a20cec19d039207c475781bf1b21072671781bf1ac506768958dfb22423bf47478e7f1edd05760c38461012d04f615a813d1d4e07bc7c7411382ba047c0c38097008609b401f8113159e0b9ca5e81190be505760c38442823b389cc3640a5817607840fa8e3a812f057408e80a5030e047ca15809682bb047408f895b02b9025e08e8361206e04740218187007e025c42794bd0339025e0ae811d0b5a072404b415d823a0d840218187007e1be45539565297a0c1a08ec11d030e08cc32f8254823b0d840218187007e047c017815f000d041ec15875d289d02fe39c836e812f010c0c3803f043e025c15d40a58086061c01f97c524a2515c2fe811f023a041c05f94bd1dca02940ae8548820f010c0c3803f033a041c17286430695041e01f819d323e07542c54097820e6464c9281870086025c3df83e924e6246ca78974a87d34ba401f4107830e010c08383eb05ca0fa21f5c043030e00fc10f826d07d3061c2f58197007e010c0bb811f04663e6a011d78100450c261848022855f0abc011404b8096008a08dc11b00450df61be802287170e2c01140b7816e008a1c0c381004507ee0fd802284d709ac011408d811a008a1b3c3670045017e02f8022808b011401143e5a612008a163c2c70045035e06b802287c31d44b27403b8076008a106c20d00450f764ba802280df01bc011405180a2008a1bbc75106ed0dc63a8837087b72ca401140098012008a031c063004506be0d78022844b089401140cd819a)))) (q (q (ReplayFast.packedGroup 6 0x1a002c0070016001402080150b5a000400d9763009a0bf4008836d088204fc8ca8078802b00ec30184f70e021bf49ba8041025a515c000800b000a16b400d976322da0134108801102ae20fc07b82ab01be0dd419f83b1002a166c7a582890622101c2df80b30966176445989b311710136108801101a2110201dc041000a04ac09f800b0002006cbb18ad1042211048ca8343067a0e9a005c00500020594283831330fa47c4062803b001604fa01dc16523e261f4000803986de180a00cc0010f22059a005c5b106890016002800b30de000402880053102002a002c00706b25d8c0028211000d0016003800b2bce0014928801f0c16013a005c03900320004005824f2bd22ad201cc01900020b4400540198002002c00c83ab032a00ea00cc00b000206ecc3e948b056d002e00380192c8e0004028800a802b0004034400b8032007c0b291f10bfa002c02081cd0002005401c987d06f100e682299371c4206ac7f9401580020e34bb1816523e20e741cc829730fa08e4199837901ca41147108f8f22ba4584753908b006e0b6402d80150fd2455405691f522950066002800b8bfa0d64180400181260b5c090800100060d64003921d2b7e04648a68033012a4bd42ef81652772589c348963d0f86006431482ff06e212b40bf855d014e0ddc399856b1c2d000600082d7000700e432f800280030b5c05082d70cbe0c8416b81210126001c24295bf001603e404692ef0bda1d3483c804d27220604c35814504c2000476d8112809b001c16b81212bf60132046c0072bf60b5c090808d009b0f8c9de87c30f92019c0c7804d1ef9023600580f905ae048400395bf2bf6121401f8093011a00743e1835a811b131c0a2826104ce0234089400b85ae0484003921d2c7a024c05492ef30ce17b43a683a1074612b48dc93bd08160cc400540a9ac7a121404980190742021c1e080c50f2206f200cc2d7024202ac00395bf2bf6121401f809307c64ef420583c913ee0064c998651057a033a049c2d7050a024c08782d7014302843a240a5808611ba050c5df05ad024e1ac82d681230c4c28380c502ca0222006c1ff016200349984031820652441d0402d806200b2046ca3903e21482044d30f063501fe1959044807300e40034079a8ae06ba03ad07d0b5a08aa036c3570c7a18ec656405980b20c42034d60d04b1017e01f801705ae0b4c12980da80b3090c2204043a64e07840f9811c805700ac124805f007e10bc034802b0492010c8d18174808700ac14980690086017c01f824900b20a941a982792ee22494491884d113a237c45493dd0ef2072c165824d04ea053c13d805f007e00ac124865706a6127c92f89130b961b1c03683e680d301a401582a906a6052c1dc827500be00fc124865100de0a4c2d2829b26b101a602f803f005610bc124405f808600ac124817500560484154824900b20a94149864900be10a40348779222e09cc13d40698056048415482930b4a0924324805906a6583421f817302fa09e40c8837b01b20e0c2ae913d04ea381c906832280bf00ac14e4059805609240ba812100560aa41a9824900b201bc0ba405980560d4c124814b07720a4c13a85a50c924d6445f87d711be249c95e877905220d9c363827924be09ea015c7bf02620d4c1dc807502422b34562806f008601a402f80c30e362a6c03c8779087e072c2ef823b15c20334158802b00b101e61a983b9155e01d40908acd09c6010c034805f01861c6c3cc89f880eb01d4090835307722abc5628acd14024fa43c485df15b607e4066406980d200fc0e2878b00ea0d4c09883b900de2b1455787190f52245442d9417153501b62e780cc80d301a40e2878b00ea0d4c53d8131029202bc48a806d10a62b6c16e96b3153501b648a885304965922034c1c50f161e6454d804306a602343bc8ac5038a2b8402182b90ba62aec2d294e51599008601f9233293d00760108069003901ae090942e803b025ca8c93b927224ea4c1889ed288e010411a801c80d30084084806904820f62034c0690212031a034c15d010d00e60908196804307fc1198121243a56fcb13816d090a58f4084968930d600e419389ed02f203341dc81cb00420ed427c403983fe08ccb13816d02122024b1e986b00d60f8401c833700d101ae0d08446807307fc1198121243a0424b44986b2ada00fc1de962702da2024b1e83390e6612a47489123214244b477f8f71080e12e401c811112620eb40608c3680d34e8414285b480af0594b134047b05227d40b3402f83860b0405b81a1075e0edc03591b9004500ae06a81b706a9009e155879680430f140ee8228802f029407040138026004400b802106ca04fca8084f709ea025c0398033004e01fc0b58165023d009e0098017027e008410c801101fa515c00f91f1035e0f2c2624017800e4dd410c801f002e009c2a984c4804f0b8c013866b1ef244dc2e3812e804f3df489f91390b8604ba00bc219039a13ec0098011208a3df47ee913f022a005c89c95930b86200c0aa88791e0e12042d89132802f03f48fa823902ca16da009c013007e004410c80171efa009c7ee914101fa5244998850704720c4c89f81651e0e06a409488dd119e473c89c4017802600fc0088017004f197c19080270085005e009803f005617f400b801e80570044009803f0432) (q (ReplayFast.packedGroup 6 0x44bde832f0566073404b83850002008401181b50bf2090c14684410b56188c1e7882b08fa252477082830ce200f479984ef1d9d008e00d80170042001400882b3000201fc2f1833b0046050410581cb0dce0f0a011c011012e000441582c70cb20e8a010c01b002e0004159832f012e4c9c1fa9045049e0b7c00a835e803708cc00540178742025a008c0970782004415983a1025a025a008c011012e0f04096801581160e82008c0030bca0044005800100fa001400f8015040e08241e682ac802b025c1e08a268027002c00081cb038e2d9a008c0970782001400095fb057e05b40b285db04663aec04b83c1039a03b43f18413063d003e000878f02cd002e0058443001600140078119159e57d400b803e801f002c221800f001600140cb803f000e000400b94bd002617e4008801508721e4441583ed060a0acc01081c307c9005600880050016065c01f800f002e52f400985f9012e087c4d2801503720fb47678f33072e01247fe802101723cb4078828f00350086002800124c6048c19683690565006e7fe903b000a52f404b8385145200041a898c506c6049c18a8283200d005600582f6802300140058197007e003c00b94bd002617e404b809500020e841d182b304860bbc1b580e2801f48cc002400b8002003c0058001000a003c1e98063028a00840029233000e0004002800f07a6018cc3580bb0702068c0a294bd007e004408b85c503b636dc02e80a701850046000800530d60f4c03191d71cd9003e002803f0002004400a95f523b201dc00b808302de003a00ac03f00220014000801502e200d49198016802b00449d48005007e051403383ed011e52f48dd807703a1004e02193228023000403183e32cb6003e033803f000a001c0009233002e06e400781bb01f602ec02f400f800a48cc01f81a3014e019409a81eb0436058a003c95b06b20014003811900d600fc00780072bea005a007c443000e001400081fb02d21d12003c0050002000c02883b900de00fc919800703620764b01800b805e111a003c00500020144919803f297a0292002c0010016000400a81c3000a001c00d800f09d2122c42b8022801f0054003823300820e4c0078441002a001c11980410726003c14680110002006c11e80070a0e00a42548012805300040088029003600e4296823d000a00c2009c01b002a001c1198041072600440028013006600b412b8091065e613c4c040138036001c1198001002a070c276809f10ae080499880128067006c003823300820c4c2838005000200cc45d957d110253ec998836f027100e6928801a8053006caf4803900520054003823300820e4c002808880730044000801b047a001c1198041002a0e4c007800508820a34018d045322100a60148015000e08cc0208001038600440028031061d00a6003823300820014c2783a1000e613c00a823300820014045401b802a001c11980410726003c220828d003647c4a7d815f0025006e00a80070002006c09f801106d6034c01c401b803600a416f8015000e08cc0208393001e0014220828d320500a600d8015000e08cc0208393001e0044002800106d6110414680d3003e210ca7d836f0bfd006e00a8007046601041c983130a0e003c06295e702be18b2007c015000e00141198507062601041c9800f018a02440b583a0801f001c1198041002a000400781cb002206840e1830d0036095c11c896b02be01ca007c007046601040088001039600540d085070486070c002800f061a097c451801b00474cc42db401b800200540d080070486042c1b740078036001c0208001002a070c008800500460e2418680bd00e1008e00a80290002070c00880230e0e006c05f4023802a001c020965d00021c040e58365004500a600a8007008259740088001047a00a40e585f7009900a600d8001002200140148081121100a60008011074e006e0008015000e0104b2e81a10035008e002828d08821bd200dc015000a00041cd804d051a01540d94015800a000400a8023000e010402882b30052006c4844029800e010400a82b32c1a0004028847b00220c5c102831300460014014937300960dbc00d8603208a51fa014c001000e014402080150566001400d85b48047001c002800100820144011943b2c324c3c01483130746088413140238002014400f80230456008c00290b92895008e00a800100a2010400d82b2802b001401d884f154e61d4a668011002a0f7c0038001009e0efc1e0805b044a5fec01182c7088206ca02dc4051ee6612a027c0050742005201dc03b002a0014018801107be01a400081cb0076005400880050742613ca4880fd2b0d00ee1ac8006802b01040034011800a000438180150076013c008884e809f00ec38180010022005400283e300760acc1e8806718ed00ee00a87050e0600041dd824300760bcc026c00508820a3463b403b80021c1438183bb012e0054002884f05da0bc409b83c1071500560028001000e010402880150076013c026403b802a001401d40158002001c0288041000a0054002800700820004028805b009901a60028441062229f202dd84f0741013ec2793da809b00041ee83a08077000438287030776025c18182eb07ba0e8a00ac2b30e06000416782cb062611ec11883dd308d00467af80d6800b0004002800b80a2) (ReplayFast.packedGroup 5 0x64409085ed06b200fc09e81431ac900460068003000a00042ed8233072a01041c9818d114a058425280eb02b209740df8987027e09448224009816200040048232801b00140b28003000200341ac818d03fa0c4c8f8987d07220de40b09045050203aa006c00502ca0e340008057297208cc4ca8379001204841114003800a000404b800d0026000c15f826880070034002801328620044001801b00024dd43ad8e7d2bce580c082836f04860c2a009c005001a004400180970002004c00b95fb057e176cc3e831323e208e400c80030036007c0e68001079a0b1c14087e08027004c0069375002a000c00085ad0bc617ec37e87010f1e0a8200bc0030036007c002800d0232005c515826e802f003403a8001001a001408c8011002617ec2d8820f26ea0054001801b0316025c15697bd0762096418880210556166c3cb84cb11e61e8420382c90146087400b4021812e000400682ad07620c4412c81cb000a004400981192f7a17ec2d8820f002a000c00d818b00f6040408684af0f42101c16480a307520d243cb8b65002f09f407a8060802b004c00680110006006c00084f1064a08e400f8075012e004c0068003003600448c585ad000213c419282ab06fa1e5a009c005001a0464000819b012a005400981c70326470a009c00300260b7c00a8005001a04640cd809d0002026c1d4801700225ef4c3e801b15a2110402c8259326d004e0028011001a04640cd809d002a000404d83a92f7a0874001987d033e004c13b4017801a000c04b80010b5a04fc1b68796802b001400681190336025404e8001076600840018001000a003408c819b013a005400b82df012a0214008801b039a5ef400f90451c4244348ae8f8f1d4e00dc079814d08061bc48aa80a3019206643f8878f0532458a010c0030002001400681190336027400a801705be025404d95cd11e60a1c18883b3326d005e0dd8538802b0014194800d0006025c000813f03760092006c015002e000c006801b012e0014000837d06da39f40698021022e0a2c00f806d044e1f2c8b882448043025c00082b3072e0f0a00bc003001a006c0088097000a0004220801506fa0db434c80d3079d0056001800d0036004400087930f220bf48f88166801b003404b801505660e82006c001001a006c00b801f0022008401180270002040416391a08047006c0068017003e008400280112f7a085a010c021000a0044bde81cd041603a2010cebb012d005e006801b0022025c00280012bf60afc2ed831323e208e4085801f039a025c1d0800105660cbc101827f051a1f82006c01b000a005c00680170636006c00b801f000a))) (q (ReplayFast.packedGroup 4 0x40038063001e00141e983d5031a0624009813f00220e9c04c835d039e57741e7400f8012003c17e4013800600041908009000e0014137822b2dba636c34c8251034500460018005031a0024000800707aa08f482281bb030a062408d80530d5e058414195a12dda12bc7b980ea801b002c004c003000a000400681ff07a60f5c004801100260e841cf985b23720f6a009c0170026005200bc005001a07fc0908232802b0004002800d03fe000c00883d707b612141e995c904fd004e002800d03fe08cc008800102a64ee42f6812101760644174921d02ce08542db40118006001400681ff0002111c1e98087003a06840a2400d80060014000800d002a004408480130bb608cc1898041072632fc1b983a3039646e41a740138022000c00080512c4e05b415780cc80230054008800d0006001400081670026005c18e801b2cb600641d1401b800a000400983b92e7a004418e8017090a0e3c00183d902e2070c18681212c2e099200cd7e9024256fa00bc35900270044000836f002a003400180050bb608cc1d9837f008206340b088a500250056008800d000a000c00080f902d602c400494b9031a011c13591f1079a0de40b09461002741140754011821600440048359292100469b98001002207b43cb4011800a57ec0008011050a) (q (ReplayFast.packedGroup 3 0x142058062800b001400180010012018c1e983d5001a003c09d80110396060c0fb801703da004c00383cf069e0f0475d40078012001c000818303ee005c0018005031a062406c90450029005e00480e705f900560048003000a00040f68013264e0d7409f4013ab9a12f2008c00d0006000419080050012018c1e983d5030a59ccbde83cf2f7203fc9bf830913b6613403a87dd0439003e006800300020c84002800900c60f4c1ea8007031a003c009801109f604fc13796dd31b61a641be8a64802700240018001000e00140c6839124260344009813f2f6e09ba009c0010396000c1d385130089004600680090006) (ReplayFast.packedGroup 0 0x56002400080410015000600480030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39275 : (runProg 6 (evenMask 217) (s39275,get4 s39275 0) p39275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h96 h106 h111 h123 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39275 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3422,(R Z7408 u111 111),(R u1 Z4 1)⟩,⟨Z736,(R (R Z4601 u107 107) u115 115),Z736,Z736⟩,⟨(R u32 Z1516 32),(R Z5339 u127 127),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R Z2346 u105 105) u125 125),Z6850,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩⟩,⟨⟨(R u68 Z173 68),Z3641,Z7526,(R u68 Z173 68)⟩,⟨(R (R Z968 u91 91) u115 115),(R Z4782 u78 78),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨(R Z1734 u42 42),(R Z5552 u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u64 Z2471 64),(R Z6979 u111 111),(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u68 Z367 68),Z3837,Z7701,(R u68 Z367 68)⟩,⟨Z1119,Z4945,Z1119,Z1119⟩,⟨Z1937,(R Z5796 u107 107),Z1937,Z1937⟩,⟨(R u117 Z2744 117),Z7139,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z620,Z4167,Z620,Z620⟩,⟨(R u57 Z1242 57),(R Z5139 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2059,Z6743,Z2059,Z2059⟩,⟨(R u57 Z2926 57),(R Z7269 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3470,Z7432,(R u65 Z23 65)⟩,⟨(R u32 Z768 32),Z4650,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u32 Z1556 32),(R Z5414 u127 127),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2377,(R Z6878 u111 111),Z2377,Z2377⟩⟩,⟨⟨Z228,Z3690,(R Z7594 u111 111),Z228⟩,⟨(R u68 Z1006 68),(R Z4824 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1787,Z5582,Z1787,Z1787⟩,⟨Z2560,Z7023,Z2560,Z2560⟩⟩,⟨⟨Z461,Z3882,Z7750,Z461⟩,⟨Z1150,(R Z5003 u107 107),Z1150,Z1150⟩,⟨Z1962,Z5821,Z1962,Z1962⟩,⟨(R u117 Z2781 117),Z7178,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z655,Z4248,Z655,Z655⟩,⟨(R (R Z1337 u89 89) u122 122),(R Z5177 u127 127),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z2081,Z6767,Z2081,Z2081⟩,⟨Z3158,Z7301,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3530,Z7457,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u65 Z843 65),(R Z4690 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R Z5475 u91 91) u107 107),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨Z2409,Z6907,Z2409,Z2409⟩⟩,⟨⟨Z290,Z3739,Z7645,Z290⟩,⟨(R u117 Z1053 117),(R (R Z4872 u78 78) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1834 4),(R Z5688 u115 115),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2634 u59 59),Z7059,(R Z2634 u59 59),(R Z2634 u59 59)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z3990 u78 78) u91 91),(R Z7791 u111 111),(R (R Z543 u91 91) u107 107)⟩,⟨Z1174,Z5038,Z1174,Z1174⟩,⟨Z1982,(R Z5852 u127 127),Z1982,Z1982⟩,⟨(R u53 Z2819 53),Z7200,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z671,(R Z4364 u91 91),Z671,Z671⟩,⟨(R u124 Z1436 124),Z5231,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2196,Z6789,Z2196,Z2196⟩,⟨(R u64 Z3272 64),Z7343,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3586,Z7477,(R u4 Z156 4)⟩,⟨Z911,(R Z4740 u78 78),Z911,Z911⟩,⟨(R u32 Z1620 32),(R Z5497 u91 91),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2455,Z6937,Z2455,Z2455⟩⟩,⟨⟨Z332,Z3791,Z7669,Z332⟩,⟨Z1098,(R (R (R Z4897 u78 78) u115 115) u127 127),Z1098,Z1098⟩,⟨(R u53 Z1874 53),Z5730,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u124 Z2710 124),Z7108,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4036 u78 78),(R Z7843 u111 111),(R u68 Z580 68)⟩,⟨(R u32 Z1202 32),Z5074,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2027 u111 111),Z6720,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2891,Z7244,Z2891,Z2891⟩⟩,⟨⟨Z715,Z4505,Z715,Z715⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z5291 u127 127),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u106 Z2281 106),Z6823,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3355,(R Z7374 u111 111),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3428,Z7418,(R u1 Z8 1)⟩,⟨Z743,(R (R Z4617 u107 107) u127 127),Z743,Z743⟩,⟨Z1520,(R Z5382 u107 107),Z1520,Z1520⟩,⟨Z2351,Z6859,Z2351,Z2351⟩⟩,⟨⟨(R u1 Z180 1),Z3647,Z7548,(R u1 Z180 1)⟩,⟨(R u4 Z976 4),(R Z4793 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u106 Z1740 106),Z5559,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2491,(R Z6989 u111 111),Z2491,Z2491⟩⟩,⟨⟨(R u68 Z377 68),Z3861,(R Z7720 u111 111),(R u68 Z377 68)⟩,⟨Z1123,(R Z4959 u91 91),Z1123,Z1123⟩,⟨Z1946,(R (R Z5801 u107 107) u127 127),Z1946,Z1946⟩,⟨Z2753,Z7148,Z2753,Z2753⟩⟩,⟨⟨Z639,Z4175,Z639,Z639⟩,⟨Z1299,(R Z5158 u107 107),Z1299,Z1299⟩,⟨Z2064,Z6749,Z2064,Z2064⟩,⟨(R u57 Z2951 57),(R Z7280 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,Z7440,(R u65 Z29 65)⟩,⟨Z780,Z4660,Z780,Z780⟩,⟨(R u32 Z1560 32),(R (R Z5430 u91 91) u127 127),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u106 Z2385 106),Z6888,(R u106 Z2385 106),(R u106 Z2385 106)⟩⟩,⟨⟨Z249,Z3719,(R Z7602 u111 111),Z249⟩,⟨(R u68 Z1013 68),(R Z4842 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1813 u107 107),Z5655,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2583,(R Z7034 u111 111),Z2583,Z2583⟩⟩,⟨⟨(R u106 Z470 106),Z3886,Z7757,(R u106 Z470 106)⟩,⟨Z1156,(R Z5011 u127 127),Z1156,Z1156⟩,⟨Z1966,(R Z5830 u115 115),Z1966,Z1966⟩,⟨(R u117 Z2785 117),Z7188,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z659,Z4258,Z659,Z659⟩,⟨Z1346,(R (R Z5186 u115 115) u127 127),Z1346,Z1346⟩,⟨(R u57 Z2102 57),Z6773,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3183,Z7310,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3538,Z7462,(R u4 (R u1 Z90 1) 4)⟩,⟨Z875,(R (R Z4708 u115 115) u127 127),Z875,Z875⟩,⟨(R u32 Z1607 32),(R Z5481 u91 91),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2413,Z6913,Z2413,Z2413⟩⟩,⟨⟨Z303,Z3757,(R Z7649 u111 111),Z303⟩,⟨(R u117 Z1062 117),(R Z4879 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1848 68),Z5696,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2667,Z7070,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z548 4),(R Z4001 u78 78),Z7806,(R u4 Z548 4)⟩,⟨Z1178,(R Z5046 u127 127),Z1178,Z1178⟩,⟨Z1998,(R Z5862 u127 127),Z1998,Z1998⟩,⟨(R u117 Z2835 117),Z7217,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z677,Z4394,Z677,Z677⟩,⟨Z1470,Z5251,Z1470,Z1470⟩,⟨(R Z2210 u59 59),Z6801,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R u64 (R u32 Z3279 32) 64),Z7354,(R u64 (R u32 Z3279 32) 64),(R u64 (R u32 Z3279 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3594,Z7484,(R u68 Z161 68)⟩,⟨Z916,(R Z4747 u78 78),Z916,Z916⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z5504 u91 91),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2459,Z6942,Z2459,Z2459⟩⟩,⟨⟨(R u4 Z339 4),Z3799,(R Z7675 u111 111),(R u4 Z339 4)⟩,⟨Z1103,Z4905,Z1103,Z1103⟩,⟨(R u117 Z1903 117),(R Z5737 u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2724 53),(R Z7115 u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4046 u78 78) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1212,(R Z5095 u91 91),Z1212,Z1212⟩,⟨Z2032,Z6726,Z2032,Z2032⟩,⟨Z2898,Z7250,Z2898,Z2898⟩⟩,⟨⟨Z719,(R Z4512 u127 127),Z719,Z719⟩,⟨(R u32 Z1503 32),(R Z5297 u127 127),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u124 Z2287 124),Z6827,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3375,Z7384,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3451,Z7423,(R u1 Z14 1)⟩,⟨(R Z753 u111 111),Z4622,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1544,Z5390,Z1544,Z1544⟩,⟨Z2358,(R Z6866 u111 111),Z2358,Z2358⟩⟩,⟨⟨(R u65 Z207 65),Z3675,Z7574,(R u65 Z207 65)⟩,⟨(R u4 Z984 4),(R (R Z4799 u78 78) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z1749 106),(R Z5567 u115 115),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z6998 u111 111),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z3874,Z7733,(R u1 Z389 1)⟩,⟨Z1127,(R (R Z4965 u91 91) u127 127),Z1127,Z1127⟩,⟨Z1950,(R (R Z5809 u107 107) u115 115),Z1950,Z1950⟩,⟨(R u53 Z2757 53),Z7159,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z645,(R Z4186 u127 127),Z645,Z645⟩,⟨Z1308,Z5165,Z1308,Z1308⟩,⟨Z2070,Z6754,Z2070,Z2070⟩,⟨(R u124 (R u123 Z3087 123) 124),Z7288,(R u124 (R u123 Z3087 123) 124),(R u124 (R u123 Z3087 123) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3498,Z7447,(R u65 Z33 65)⟩,⟨(R Z806 u78 78),(R Z4670 u127 127),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1564,(R Z5450 u91 91),Z1564,Z1564⟩,⟨(R Z2398 u78 78),Z6892,(R Z2398 u78 78),(R Z2398 u78 78)⟩⟩,⟨⟨Z264,Z3727,(R Z7627 u111 111),Z264⟩,⟨Z1023,(R (R Z4850 u78 78) u107 107),Z1023,Z1023⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z5676 u107 107),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z2602,Z7047,Z2602,Z2602⟩⟩,⟨⟨Z493,(R Z3976 u78 78),(R Z7766 u111 111),Z493⟩,⟨Z1161,(R Z5027 u107 107),Z1161,Z1161⟩,⟨Z1970,(R Z5837 u127 127),Z1970,Z1970⟩,⟨(R u117 Z2789 117),Z7192,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z663,(R Z4293 u115 115),Z663,Z663⟩,⟨(R Z1363 u59 59),(R Z5207 u127 127),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R u106 Z2180 106),Z6779,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R (R Z3207 u122 122) u125 125) u128 128),Z7328,(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3564,Z7466,(R u68 (R u65 Z116 65) 68)⟩,⟨Z888,(R Z4718 u127 127),Z888,Z888⟩,⟨(R u32 Z1612 32),(R (R Z5487 u91 91) u127 127),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2417,Z6919,Z2417,Z2417⟩⟩,⟨⟨Z315,Z3778,Z7655,Z315⟩,⟨(R u117 Z1069 117),(R (R Z4884 u78 78) u115 115),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1857 68),Z5703,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2689,Z7076,Z2689,Z2689⟩⟩,⟨⟨(R u4 Z557 4),(R Z4022 u78 78),Z7823,(R u4 Z557 4)⟩,⟨Z1182,(R Z5056 u127 127),Z1182,Z1182⟩,⟨Z2007,(R Z5871 u127 127),Z2007,Z2007⟩,⟨Z2859,Z7228,Z2859,Z2859⟩⟩,⟨⟨Z707,Z4486,Z707,Z707⟩,⟨Z1475,(R Z5267 u127 127),Z1475,Z1475⟩,⟨Z2247,Z6809,Z2247,Z2247⟩,⟨Z3323,(R Z7359 u111 111),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3615,Z7507,(R u68 Z165 68)⟩,⟨Z928,(R Z4754 u78 78),Z928,Z928⟩,⟨Z1659,Z5528,Z1659,Z1659⟩,⟨Z2463,Z6967,Z2463,Z2463⟩⟩,⟨⟨(R u4 Z346 4),Z3805,(R Z7685 u111 111),(R u4 Z346 4)⟩,⟨Z1108,(R Z4912 u107 107),Z1108,Z1108⟩,⟨(R u117 Z1911 117),Z5748,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2729 53),Z7122,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z595,Z4108,Z595,Z595⟩,⟨Z1224,Z5108,Z1224,Z1224⟩,⟨Z2038,Z6732,Z2038,Z2038⟩,⟨(R Z2907 u128 128),(R Z7254 u111 111),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z723,Z4545,Z723,Z723⟩,⟨Z1508,(R Z5309 u127 127),Z1508,Z1508⟩,⟨Z2318,Z6835,Z2318,Z2318⟩,⟨Z3385,(R Z7389 u111 111),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3462,Z7428,(R u1 Z18 1)⟩,⟨(R Z757 u111 111),Z4644,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5402 u127 127),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2368,Z6872,Z2368,Z2368⟩⟩,⟨⟨(R u65 Z214 65),Z3682,Z7588,(R u65 Z214 65)⟩,⟨(R u4 Z990 4),(R (R Z4811 u78 78) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1761,(R Z5576 u127 127),Z1761,Z1761⟩,⟨(R (R Z2505 u111 111) u128 128),Z7005,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z3878,Z7744,(R u65 Z418 65)⟩,⟨Z1135,(R Z4978 u127 127),Z1135,Z1135⟩,⟨Z1955,(R (R Z5816 u107 107) u127 127),Z1955,Z1955⟩,⟨(R u53 Z2761 53),(R Z7164 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z649 u78 78),Z4226,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1326,Z5172,Z1326,Z1326⟩,⟨Z2077,Z6759,Z2077,Z2077⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7296,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3505,Z7453,(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z810 u78 78) u96 96),Z4677,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1569,(R Z5460 u91 91),Z1569,Z1569⟩,⟨Z2405,Z6901,Z2405,Z2405⟩⟩,⟨⟨Z277,Z3733,(R Z7640 u111 111),Z277⟩,⟨(R u53 Z1038 53),(R Z4857 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1827 4),Z5683,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2609 u113 113),Z7053,(R Z2609 u113 113),(R Z2609 u113 113)⟩⟩,⟨⟨Z517,(R Z3984 u78 78),(R Z7779 u111 111),Z517⟩,⟨Z1165,Z5034,Z1165,Z1165⟩,⟨Z1974,(R Z5845 u115 115),Z1974,Z1974⟩,⟨(R u53 Z2809 53),Z7196,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z667,(R Z4342 u91 91),Z667,Z667⟩,⟨Z1394,(R Z5220 u91 91),Z1394,Z1394⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),Z6784,(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,⟨(R Z3237 u59 59),Z7337,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3574,Z7472,(R u4 Z151 4)⟩,⟨Z897,(R Z4730 u127 127),Z897,Z897⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z5492 u91 91),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2421,(R Z6929 u111 111),Z2421,Z2421⟩⟩,⟨⟨Z327,Z3784,Z7661,Z327⟩,⟨Z1088,(R Z4890 u78 78),Z1088,Z1088⟩,⟨(R u68 Z1863 68),(R Z5718 u107 107),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2704,Z7086,Z2704,Z2704⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4030 u78 78) u115 115),Z7833,(R u4 Z564 4)⟩,⟨Z1192,Z5066,Z1192,Z1192⟩,⟨Z2022,Z6714,Z2022,Z2022⟩,⟨(R u64 Z2877 64),Z7234,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z711,(R Z4493 u115 115),Z711,Z711⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R Z5284 u107 107) u127 127),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R (R Z2266 u42 42) u60 60),Z6818,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3341,Z7365,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3633,Z7516,(R u68 Z169 68)⟩,⟨Z942,(R Z4766 u78 78),Z942,Z942⟩,⟨(R u65 Z1692 65),Z5538,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2467,Z6975,Z2467,Z2467⟩⟩,⟨⟨(R u4 Z353 4),Z3828,Z7693,(R u4 Z353 4)⟩,⟨Z1115,Z4919,Z1115,Z1115⟩,⟨Z1919,(R Z5790 u107 107),Z1919,Z1919⟩,⟨(R u53 Z2736 53),Z7131,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z608,(R Z4120 u127 127),Z608,Z608⟩,⟨(R Z1232 u96 96),Z5131,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2052,Z6737,Z2052,Z2052⟩,⟨(R Z2911 u128 128),Z7260,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z728,(R Z4552 u127 127),Z728,Z728⟩,⟨(R u32 Z1512 32),(R (R Z5326 u91 91) u127 127),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2330,Z6843,Z2330,Z2330⟩,⟨Z3413,Z7399,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3424,Z7409,(R u1 Z5 1)⟩,⟨Z737,(R Z4613 u107 107),Z737,Z737⟩,⟨Z1517,(R Z5362 u127 127),Z1517,Z1517⟩,⟨(R (R (R Z2347 u105 105) u111 111) u125 125),Z6851,(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R (R Z2347 u105 105) u111 111) u125 125)⟩⟩,⟨⟨(R u68 Z174 68),Z3642,(R Z7528 u111 111),(R u68 Z174 68)⟩,⟨(R (R Z969 u91 91) u115 115),(R (R Z4783 u78 78) u127 127),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1735,(R Z5555 u107 107),Z1735,Z1735⟩,⟨Z2472,Z6982,Z2472,Z2472⟩⟩,⟨⟨(R u68 Z371 68),Z3840,(R Z7702 u111 111),(R u68 Z371 68)⟩,⟨Z1120,Z4948,Z1120,Z1120⟩,⟨Z1939,(R (R Z5797 u107 107) u115 115),Z1939,Z1939⟩,⟨(R u117 Z2745 117),Z7140,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z621,(R Z4169 u115 115),Z621,Z621⟩,⟨(R u57 Z1248 57),Z5146,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2060,Z6744,Z2060,Z2060⟩,⟨(R u57 Z2927 57),Z7274,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3471,Z7434,(R u65 Z24 65)⟩,⟨(R u32 Z770 32),(R Z4653 u115 115),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 Z1557 32),(R Z5417 u127 127),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u106 Z2379 106),Z6879,(R u106 Z2379 106),(R u106 Z2379 106)⟩⟩,⟨⟨Z242,Z3691,Z7599,Z242⟩,⟨(R u68 Z1008 68),(R (R Z4825 u78 78) u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1788,(R Z5583 u127 127),Z1788,Z1788⟩,⟨Z2576,(R Z7024 u111 111),Z2576,Z2576⟩⟩,⟨⟨(R Z462 u42 42),Z3883,(R Z7751 u111 111),(R Z462 u42 42)⟩,⟨Z1151,Z5004,Z1151,Z1151⟩,⟨Z1963,(R Z5822 u127 127),Z1963,Z1963⟩,⟨(R u117 Z2782 117),Z7179,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z656,(R Z4249 u127 127),Z656,Z656⟩,⟨(R (R Z1338 u89 89) u122 122),Z5179,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z2082,Z6768,Z2082,Z2082⟩,⟨(R u64 Z3170 64),Z7302,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3531,(R Z7458 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u65 Z849 65),(R Z4693 u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R Z5477 u91 91) u107 107),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨Z2410,Z6908,Z2410,Z2410⟩⟩,⟨⟨Z291,Z3741,Z7646,Z291⟩,⟨(R u117 Z1056 117),(R (R Z4874 u78 78) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1836 4),Z5689,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2635 u59 59),Z7062,(R Z2635 u59 59),(R Z2635 u59 59)⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R Z3992 u78 78) u91 91),(R Z7794 u111 111),(R (R Z544 u91 91) u107 107)⟩,⟨Z1175,Z5040,Z1175,Z1175⟩,⟨Z1984,(R (R Z5856 u115 115) u127 127),Z1984,Z1984⟩,⟨(R u53 Z2820 53),Z7205,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z672,(R (R Z4365 u91 91) u127 127),Z672,Z672⟩,⟨(R (R Z1441 u91 91) u96 96),Z5233,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2198,(R Z6790 u111 111),Z2198,Z2198⟩,⟨(R u64 (R u32 Z3273 32) 64),Z7349,(R u64 (R u32 Z3273 32) 64),(R u64 (R u32 Z3273 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3589,Z7479,(R u4 Z157 4)⟩,⟨Z913,(R (R Z4742 u78 78) u107 107),Z913,Z913⟩,⟨(R u64 (R u32 Z1621 32) 64),(R (R Z5498 u91 91) u127 127),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2456,Z6939,Z2456,Z2456⟩⟩,⟨⟨Z333,Z3792,(R Z7670 u111 111),Z333⟩,⟨Z1100,(R Z4899 u78 78),Z1100,Z1100⟩,⟨(R u53 Z1879 53),(R Z5731 u127 127),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2715 u115 115),Z7109,(R Z2715 u115 115),(R Z2715 u115 115)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4041 u78 78),(R Z7849 u111 111),(R u68 Z581 68)⟩,⟨Z1205,Z5086,Z1205,Z1205⟩,⟨(R Z2028 u111 111),Z6721,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2892,(R Z7245 u111 111),Z2892,Z2892⟩⟩,⟨⟨Z716,Z4508,Z716,Z716⟩,⟨Z1500,(R Z5293 u115 115),Z1500,Z1500⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6824,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3357,Z7379,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3430,Z7419,(R u1 Z11 1)⟩,⟨Z745,(R (R Z4618 u107 107) u127 127),Z745,Z745⟩,⟨Z1531,(R Z5383 u107 107),Z1531,Z1531⟩,⟨Z2352,(R Z6860 u111 111),Z2352,Z2352⟩⟩,⟨⟨(R u1 Z186 1),Z3651,(R Z7561 u111 111),(R u1 Z186 1)⟩,⟨(R u4 Z978 4),(R Z4795 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u106 Z1743 106),Z5562,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2493,Z6992,Z2493,Z2493⟩⟩,⟨⟨(R u68 Z378 68),Z3866,(R Z7724 u111 111),(R u68 Z378 68)⟩,⟨Z1124,(R Z4960 u91 91),Z1124,Z1124⟩,⟨Z1947,(R Z5805 u107 107),Z1947,Z1947⟩,⟨(R u53 Z2754 53),(R Z7149 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z640,Z4181,Z640,Z640⟩,⟨Z1300,(R Z5161 u107 107),Z1300,Z1300⟩,⟨Z2065,Z6750,Z2065,Z2065⟩,⟨(R u57 Z2953 57),Z7283,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3493,(R Z7441 u111 111),(R u65 Z30 65)⟩,⟨Z791,Z4666,Z791,Z791⟩,⟨(R u32 Z1561 32),(R Z5443 u91 91),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u106 Z2386 106),Z6889,(R u106 Z2386 106),(R u106 Z2386 106)⟩⟩,⟨⟨Z250,Z3722,Z7619,Z250⟩,⟨(R u68 Z1015 68),(R Z4845 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1814 u115 115),Z5661,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨Z2585,Z7038,Z2585,Z2585⟩⟩,⟨⟨(R u106 Z476 106),Z3951,Z7759,(R u106 Z476 106)⟩,⟨Z1157,(R Z5021 u107 107),Z1157,Z1157⟩,⟨Z1967,(R (R Z5831 u115 115) u127 127),Z1967,Z1967⟩,⟨(R u117 Z2786 117),Z7189,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z660,Z4282,Z660,Z660⟩,⟨Z1347,Z5188,Z1347,Z1347⟩,⟨(R u106 Z2173 106),Z6774,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3204,Z7316,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3539,Z7463,(R u4 (R u1 Z91 1) 4)⟩,⟨Z882,Z4713,Z882,Z882⟩,⟨(R u32 Z1608 32),(R Z5482 u91 91),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2414,(R Z6914 u111 111),Z2414,Z2414⟩⟩,⟨⟨Z304,Z3763,Z7650,Z304⟩,⟨(R u117 Z1064 117),(R Z4881 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1851 68),(R Z5697 u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2670,Z7071,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z551 4),(R Z4004 u78 78),(R Z7812 u111 111),(R u4 Z551 4)⟩,⟨Z1179,(R (R Z5050 u115 115) u127 127),Z1179,Z1179⟩,⟨Z2001,(R Z5864 u115 115),Z2001,Z2001⟩,⟨(R u117 Z2836 117),Z7220,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z678,Z4416,Z678,Z678⟩,⟨Z1471,Z5256,Z1471,Z1471⟩,⟨(R Z2214 u59 59),Z6802,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R u64 (R u32 Z3280 32) 64),Z7356,(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3595,(R Z7486 u111 111),(R u68 Z162 68)⟩,⟨Z917,(R Z4749 u78 78),Z917,Z917⟩,⟨(R u64 (R u32 Z1625 32) 64),(R (R Z5505 u91 91) u127 127),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u64 Z2460 64),(R Z6943 u111 111),(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u4 Z340 4),Z3800,Z7678,(R u4 Z340 4)⟩,⟨Z1104,(R Z4906 u91 91),Z1104,Z1104⟩,⟨(R u117 Z1905 117),(R Z5742 u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2725 53),Z7116,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4048 u78 78) u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1215,(R Z5100 u91 91),Z1215,Z1215⟩,⟨Z2033,Z6727,Z2033,Z2033⟩,⟨Z2901,Z7251,Z2901,Z2901⟩⟩,⟨⟨Z720,(R Z4520 u107 107),Z720,Z720⟩,⟨(R u32 Z1504 32),(R Z5302 u127 127),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2295,Z6829,Z2295,Z2295⟩,⟨Z3376,(R Z7385 u111 111),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3455,Z7424,(R u1 Z15 1)⟩,⟨(R Z754 u111 111),Z4624,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5396 u127 127),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2362,Z6869,Z2362,Z2362⟩⟩,⟨⟨(R u65 Z208 65),Z3677,(R Z7575 u111 111),(R u65 Z208 65)⟩,⟨(R u4 Z986 4),(R (R Z4806 u78 78) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1750,Z5568,Z1750,Z1750⟩,⟨(R Z2502 u111 111),Z7002,(R Z2502 u111 111),(R Z2502 u111 111)⟩⟩,⟨⟨(R u1 Z392 1),Z3875,Z7737,(R u1 Z392 1)⟩,⟨Z1128,Z4972,Z1128,Z1128⟩,⟨Z1951,(R (R (R Z5810 u107 107) u115 115) u127 127),Z1951,Z1951⟩,⟨(R u53 Z2758 53),(R Z7160 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4188 u127 127),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1310,Z5168,Z1310,Z1310⟩,⟨Z2072,Z6755,Z2072,Z2072⟩,⟨(R u124 (R u123 Z3088 123) 124),(R Z7290 u111 111),(R u124 (R u123 Z3088 123) 124),(R u124 (R u123 Z3088 123) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,Z7448,(R u65 Z34 65)⟩,⟨(R (R Z807 u78 78) u96 96),(R Z4671 u127 127),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1565,(R Z5452 u91 91),Z1565,Z1565⟩,⟨Z2402,Z6895,Z2402,Z2402⟩⟩,⟨⟨Z270,Z3729,Z7633,Z270⟩,⟨(R u53 Z1027 53),(R Z4851 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1818,(R Z5678 u107 107),Z1818,Z1818⟩,⟨Z2605,Z7048,Z2605,Z2605⟩⟩,⟨⟨Z512,(R Z3977 u78 78),(R Z7773 u111 111),Z512⟩,⟨Z1162,(R (R Z5028 u107 107) u127 127),Z1162,Z1162⟩,⟨Z1971,Z5841,Z1971,Z1971⟩,⟨Z2806,Z7193,Z2806,Z2806⟩⟩,⟨⟨Z664,Z4297,Z664,Z664⟩,⟨(R Z1364 u59 59),(R Z5208 u91 91),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u122 122),Z6781,(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R u106 (R Z2183 u105 105) 106) u122 122)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7332,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3566,Z7468,(R u68 (R u65 Z117 65) 68)⟩,⟨Z890,(R Z4719 u127 127),Z890,Z890⟩,⟨(R u64 (R u32 Z1613 32) 64),(R Z5488 u91 91),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2418,Z6922,Z2418,Z2418⟩⟩,⟨⟨Z316,Z3780,Z7656,Z316⟩,⟨Z1070,(R Z4885 u78 78),Z1070,Z1070⟩,⟨(R u68 Z1859 68),(R Z5704 u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2691 u60 60),Z7077,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4024 u78 78),(R Z7824 u111 111),(R u4 Z560 4)⟩,⟨(R u32 Z1184 32),(R Z5058 u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2010,Z6197,Z2010,Z2010⟩,⟨Z2869,Z7229,Z2869,Z2869⟩⟩,⟨⟨Z708,Z4488,Z708,Z708⟩,⟨Z1476,(R Z5278 u107 107),Z1476,Z1476⟩,⟨(R (R Z2263 u42 42) u60 60),Z6813,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨Z3325,Z7360,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3616,Z7508,(R u68 Z166 68)⟩,⟨Z935,(R Z4756 u78 78),Z935,Z935⟩,⟨(R u1 Z1663 1),Z5530,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2464 64),(R Z6968 u111 111),(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u4 Z347 4),Z3806,Z7688,(R u4 Z347 4)⟩,⟨Z1110,Z4913,Z1110,Z1110⟩,⟨(R u117 Z1913 117),(R Z5749 u127 127),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2731 53),Z7124,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z599,Z4113,Z599,Z599⟩,⟨(R Z1229 u96 96),Z5111,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2040,Z6733,Z2040,Z2040⟩,⟨Z2908,Z7255,Z2908,Z2908⟩⟩,⟨⟨Z724,Z4548,Z724,Z724⟩,⟨Z1509,(R Z5312 u127 127),Z1509,Z1509⟩,⟨Z2319,(R Z6836 u111 111),Z2319,Z2319⟩,⟨Z3386,(R Z7392 u111 111),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,Z7429,(R u65 Z20 65)⟩,⟨Z758,(R Z4645 u127 127),Z758,Z758⟩,⟨Z1553,(R Z5407 u127 127),Z1553,Z1553⟩,⟨(R Z2370 u42 42),Z6874,(R Z2370 u42 42),(R Z2370 u42 42)⟩⟩,⟨⟨(R u65 Z218 65),Z3683,Z7591,(R u65 Z218 65)⟩,⟨(R u68 Z999 68),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1765,(R Z5577 u115 115),Z1765,Z1765⟩,⟨(R Z2506 u128 128),(R Z7006 u111 111),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z3879,(R Z7745 u111 111),(R u65 Z424 65)⟩,⟨Z1137,Z4994,Z1137,Z1137⟩,⟨Z1957,Z5817,Z1957,Z1957⟩,⟨(R u53 Z2762 53),(R Z7167 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z650 u78 78),Z4228,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1328,(R Z5173 u115 115),Z1328,Z1328⟩,⟨Z2078,Z6760,Z2078,Z2078⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7297,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3506,Z7454,(R u4 (R u1 Z38 1) 4)⟩,⟨Z811,Z4679,Z811,Z811⟩,⟨Z1571,(R Z5462 u91 91),Z1571,Z1571⟩,⟨Z2406,Z6902,Z2406,Z2406⟩⟩,⟨⟨(R Z279 u78 78),Z3735,Z7641,(R Z279 u78 78)⟩,⟨(R u53 Z1039 53),(R (R Z4858 u78 78) u127 127),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u4 Z1828 4),Z5685,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2610 u113 113) u122 122),Z7056,(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩⟩,⟨⟨Z520,(R Z3985 u78 78),Z7782,Z520⟩,⟨Z1167,(R Z5035 u127 127),Z1167,Z1167⟩,⟨Z1975,(R (R Z5846 u115 115) u127 127),Z1975,Z1975⟩,⟨(R u53 Z2810 53),Z7197,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z668,(R Z4344 u91 91),Z668,Z668⟩,⟨(R u32 Z1395 32),(R (R Z5221 u91 91) u127 127),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R u106 Z2188 106) u122 122),Z6785,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u64 Z3266 64),Z7339,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3575,Z7474,(R u4 Z152 4)⟩,⟨Z899,(R Z4731 u127 127),Z899,Z899⟩,⟨(R u32 Z1617 32),(R (R Z5493 u91 91) u127 127),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2423,Z6934,Z2423,Z2423⟩⟩,⟨⟨Z328,Z3786,Z7663,Z328⟩,⟨Z1090,(R (R Z4893 u78 78) u127 127),Z1090,Z1090⟩,⟨(R u68 Z1864 68),(R Z5723 u107 107),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2705,Z7089,Z2705,Z2705⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4032 u78 78) u115 115),(R Z7834 u111 111),(R u4 Z566 4)⟩,⟨(R u32 Z1196 32),(R Z5068 u115 115),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2024 u111 111),Z6716,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2878,(R Z7235 u111 111),Z2878,Z2878⟩⟩,⟨⟨Z712,Z4497,Z712,Z712⟩,⟨(R (R Z1496 u89 89) u125 125),Z5285,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R Z2267 u60 60),Z6819,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3351,Z7366,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3635,Z7518,(R u68 Z170 68)⟩,⟨Z944,(R (R Z4767 u78 78) u127 127),Z944,Z944⟩,⟨(R u65 Z1698 65),Z5540,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2468 64),Z6976,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨(R u68 Z361 68),Z3830,(R Z7694 u111 111),(R u68 Z361 68)⟩,⟨Z1116,(R Z4920 u127 127),Z1116,Z1116⟩,⟨Z1924,(R Z5792 u107 107),Z1924,Z1924⟩,⟨(R u117 Z2737 117),Z7132,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z609,Z4143,Z609,Z609⟩,⟨(R Z1233 u96 96),Z5134,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2055,Z6738,Z2055,Z2055⟩,⟨(R u57 Z2916 57),Z7261,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z732,(R Z4590 u107 107),Z732,Z732⟩,⟨(R u32 Z1513 32),Z5329,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R (R Z2342 u105 105) u111 111) u125 125),Z6844,(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R (R Z2342 u105 105) u111 111) u125 125)⟩,⟨Z3415,Z7401,Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3425,Z7412,(R u1 Z6 1)⟩,⟨Z739,(R Z4615 u107 107),Z739,Z739⟩,⟨Z1518,Z5371,Z1518,Z1518⟩,⟨Z2348,Z6852,Z2348,Z2348⟩⟩,⟨⟨Z175,Z3644,Z7535,Z175⟩,⟨Z970,(R Z4785 u78 78),Z970,Z970⟩,⟨(R Z1736 u42 42),(R Z5557 u107 107),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u64 Z2473 64),Z6985,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u68 Z372 68),Z3841,Z7712,(R u68 Z372 68)⟩,⟨Z1121,(R Z4951 u127 127),Z1121,Z1121⟩,⟨Z1942,(R Z5798 u107 107),Z1942,Z1942⟩,⟨(R u117 Z2751 117),Z7141,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z637,Z4173,Z637,Z637⟩,⟨Z1288,(R Z5147 u127 127),Z1288,Z1288⟩,⟨Z2061,(R Z6745 u111 111),Z2061,Z2061⟩,⟨(R u57 Z2928 57),(R Z7275 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3472,Z7435,(R u65 Z25 65)⟩,⟨(R u32 Z772 32),(R Z4656 u115 115),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u32 Z1558 32),(R Z5424 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u106 Z2380 106),Z6885,(R u106 Z2380 106),(R u106 Z2380 106)⟩⟩,⟨⟨Z243,Z3692,Z7600,Z243⟩,⟨(R u68 Z1010 68),(R Z4838 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1789,(R Z5586 u127 127),Z1789,Z1789⟩,⟨Z2581,(R Z7028 u111 111),Z2581,Z2581⟩⟩,⟨⟨(R Z464 u42 42),Z3884,Z7754,(R Z464 u42 42)⟩,⟨Z1153,Z5005,Z1153,Z1153⟩,⟨Z1964,(R Z5827 u127 127),Z1964,Z1964⟩,⟨(R u117 Z2783 117),Z7184,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z657,(R Z4250 u127 127),Z657,Z657⟩,⟨(R (R Z1339 u89 89) u122 122),Z5181,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨(R u57 Z2095 57),Z6769,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z3171 64),Z7303,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3533,Z7459,(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z859 u89 89) u113 113),(R Z4701 u115 115),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5479 u91 91) u107 107),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2411,Z6910,Z2411,Z2411⟩⟩,⟨⟨Z301,Z3743,Z7647,Z301⟩,⟨(R u117 Z1058 117),(R (R (R Z4875 u78 78) u107 107) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1837 4),Z5691,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2639 u59 59),Z7064,(R Z2639 u59 59),(R Z2639 u59 59)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z3993 u78 78),Z7797,(R (R Z545 u91 91) u107 107)⟩,⟨Z1176,(R Z5041 u127 127),Z1176,Z1176⟩,⟨Z1986,Z5858,Z1986,Z1986⟩,⟨(R u53 Z2821 53),Z7211,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z673,(R (R Z4366 u91 91) u127 127),Z673,Z673⟩,⟨Z1447,(R Z5234 u127 127),Z1447,Z1447⟩,⟨Z2204,Z6794,Z2204,Z2204⟩,⟨(R u64 (R u32 Z3274 32) 64),(R Z7350 u111 111),(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3591,(R Z7480 u111 111),(R u4 Z158 4)⟩,⟨Z914,(R Z4743 u78 78),Z914,Z914⟩,⟨(R u64 (R u32 Z1622 32) 64),(R (R Z5499 u91 91) u115 115),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u64 Z2457 64),Z6940,(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨Z334,Z3793,Z7673,Z334⟩,⟨Z1101,(R (R Z4900 u78 78) u127 127),Z1101,Z1101⟩,⟨(R u53 Z1885 53),Z5734,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2721 53),Z7112,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4044 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1209,(R Z5087 u127 127),Z1209,Z1209⟩,⟨(R Z2029 u111 111),Z6722,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2895,Z7248,Z2895,Z2895⟩⟩,⟨⟨Z717,(R Z4509 u127 127),Z717,Z717⟩,⟨(R u32 Z1501 32),Z5294,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6825,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3359,(R Z7380 u111 111),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3441,(R Z7420 u111 111),(R u1 Z12 1)⟩,⟨Z748,(R (R Z4619 u107 107) u127 127),Z748,Z748⟩,⟨Z1533,(R Z5388 u107 107),Z1533,Z1533⟩,⟨Z2356,Z6864,Z2356,Z2356⟩⟩,⟨⟨(R u65 Z202 65),Z3671,Z7567,(R u65 Z202 65)⟩,⟨(R u4 Z980 4),(R Z4797 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1744,Z5564,Z1744,Z1744⟩,⟨Z2495,Z6995,Z2495,Z2495⟩⟩,⟨⟨(R u68 Z379 68),Z3868,(R Z7727 u111 111),(R u68 Z379 68)⟩,⟨Z1125,(R Z4962 u91 91),Z1125,Z1125⟩,⟨Z1948,(R (R Z5806 u107 107) u127 127),Z1948,Z1948⟩,⟨(R u53 Z2755 53),Z7154,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z641,Z4184,Z641,Z641⟩,⟨Z1302,(R Z5163 u107 107),Z1302,Z1302⟩,⟨Z2066,Z6752,Z2066,Z2066⟩,⟨(R u57 Z2955 57),(R Z7284 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,Z7442,(R u65 Z31 65)⟩,⟨Z793,Z4668,Z793,Z793⟩,⟨(R u32 Z1562 32),(R Z5447 u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2388,Z6890,Z2388,Z2388⟩⟩,⟨⟨Z251,Z3725,(R Z7620 u111 111),Z251⟩,⟨(R u68 Z1016 68),(R Z4847 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z1815 u107 107) u115 115),(R Z5662 u127 127),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨Z2598,Z7042,Z2598,Z2598⟩⟩,⟨⟨(R u106 Z482 106),Z3966,(R Z7760 u111 111),(R u106 Z482 106)⟩,⟨Z1158,(R Z5022 u107 107),Z1158,Z1158⟩,⟨Z1968,Z5833,Z1968,Z1968⟩,⟨(R u117 Z2787 117),Z7190,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z661,Z4286,Z661,Z661⟩,⟨Z1349,(R Z5189 u127 127),Z1349,Z1349⟩,⟨(R u106 Z2175 106),Z6775,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z7317 u111 111),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3540,Z7464,(R u4 (R u1 Z92 1) 4)⟩,⟨Z885,Z4716,Z885,Z885⟩,⟨(R u64 (R u32 Z1610 32) 64),(R Z5484 u91 91),(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨Z2415,Z6915,Z2415,Z2415⟩⟩,⟨⟨Z306,Z3775,Z7652,Z306⟩,⟨(R u117 Z1065 117),(R (R Z4882 u78 78) u127 127),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1853 68),(R Z5700 u115 115),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2672,Z7072,Z2672,Z2672⟩⟩,⟨⟨(R u4 Z554 4),(R Z4008 u78 78),Z7819,(R u4 Z554 4)⟩,⟨Z1180,Z5052,Z1180,Z1180⟩,⟨Z2003,(R (R Z5865 u115 115) u127 127),Z2003,Z2003⟩,⟨(R u117 Z2848 117),Z7223,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z705,(R Z4418 u127 127),Z705,Z705⟩,⟨Z1472,(R Z5257 u127 127),Z1472,Z1472⟩,⟨(R Z2215 u59 59),(R Z6803 u111 111),(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R u64 (R u32 Z3284 32) 64),Z7357,(R u64 (R u32 Z3284 32) 64),(R u64 (R u32 Z3284 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3596,Z7502,(R u68 Z163 68)⟩,⟨Z924,(R (R Z4750 u78 78) u127 127),Z924,Z924⟩,⟨(R u64 (R u32 Z1626 32) 64),(R (R Z5508 u91 91) u127 127),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2461,Z6944,Z2461,Z2461⟩⟩,⟨⟨(R u4 Z341 4),Z3801,(R Z7679 u111 111),(R u4 Z341 4)⟩,⟨Z1105,Z4907,Z1105,Z1105⟩,⟨(R u117 Z1907 117),(R Z5745 u115 115),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2726 53),Z7118,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z590 68),Z4052,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1218,(R (R Z5101 u91 91) u127 127),Z1218,Z1218⟩,⟨Z2034,(R Z6728 u111 111),Z2034,Z2034⟩,⟨Z2904,Z7252,Z2904,Z2904⟩⟩,⟨⟨Z721,Z4528,Z721,Z721⟩,⟨Z1505,(R Z5303 u115 115),Z1505,Z1505⟩,⟨Z2299,Z6833,Z2299,Z2299⟩,⟨Z3382,Z7386,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3456,Z7425,(R u1 Z16 1)⟩,⟨(R Z755 u111 111),(R Z4629 u115 115),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5399,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2363,Z6870,Z2363,Z2363⟩⟩,⟨⟨(R u65 Z212 65),Z3679,Z7576,(R u65 Z212 65)⟩,⟨(R u4 Z987 4),(R (R Z4807 u78 78) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u106 Z1752 106),Z5570,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2503 u111 111) u128 128),Z7003,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z3876,(R Z7738 u111 111),(R u1 Z398 1)⟩,⟨Z1129,Z4975,Z1129,Z1129⟩,⟨Z1952,(R Z5812 u107 107),Z1952,Z1952⟩,⟨(R u53 Z2759 53),Z7161,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z647 u78 78),Z4190,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1311,Z5170,Z1311,Z1311⟩,⟨Z2073,Z6757,Z2073,Z2073⟩,⟨(R u124 Z3098 124),Z7293,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨Z35,Z3501,Z7449,Z35⟩,⟨(R (R Z808 u78 78) u96 96),(R Z4672 u127 127),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1566,(R (R Z5453 u91 91) u127 127),Z1566,Z1566⟩,⟨Z2403,Z6897,Z2403,Z2403⟩⟩,⟨⟨(R Z275 u78 78),Z3730,Z7634,(R Z275 u78 78)⟩,⟨(R u53 Z1032 53),(R Z4852 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1822 4),(R (R Z5679 u107 107) u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2607 u113 113) u122 122),Z7049,(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩⟩,⟨⟨Z514,(R Z3980 u78 78),Z7776,Z514⟩,⟨Z1163,Z5029,Z1163,Z1163⟩,⟨Z1972,(R Z5842 u127 127),Z1972,Z1972⟩,⟨(R u53 Z2807 53),Z7194,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z665,Z4298,Z665,Z665⟩,⟨(R Z1365 u59 59),(R Z5214 u91 91),(R Z1365 u59 59),(R Z1365 u59 59)⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u122 122),Z6782,(R (R u106 (R Z2185 u105 105) 106) u122 122),(R (R u106 (R Z2185 u105 105) 106) u122 122)⟩,⟨(R u64 Z3219 64),Z7333,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3568,Z7470,(R u68 (R u65 Z118 65) 68)⟩,⟨Z892,(R Z4720 u127 127),Z892,Z892⟩,⟨(R u32 Z1614 32),(R (R Z5489 u91 91) u115 115),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2419,Z6923,Z2419,Z2419⟩⟩,⟨⟨Z317,Z3782,(R Z7657 u111 111),Z317⟩,⟨Z1076,(R Z4887 u78 78),Z1076,Z1076⟩,⟨(R u68 Z1860 68),(R Z5707 u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2692 u60 60),Z7078,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4026 u78 78),(R Z7827 u111 111),(R u4 Z561 4)⟩,⟨Z1186,Z5059,Z1186,Z1186⟩,⟨Z2013,Z6673,Z2013,Z2013⟩,⟨Z2871,Z7230,Z2871,Z2871⟩⟩,⟨⟨Z709,Z4489,Z709,Z709⟩,⟨Z1481,(R Z5281 u107 107),Z1481,Z1481⟩,⟨(R Z2264 u42 42),Z6814,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3331,Z7363,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3620,(R Z7509 u111 111),(R u68 Z167 68)⟩,⟨Z938,(R Z4761 u78 78),Z938,Z938⟩,⟨(R u1 Z1674 1),(R Z5531 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2465,Z6972,Z2465,Z2465⟩⟩,⟨⟨(R u4 Z351 4),Z3809,Z7691,(R u4 Z351 4)⟩,⟨Z1113,Z4914,Z1113,Z1113⟩,⟨(R u117 Z1914 117),(R Z5752 u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2732 53),(R Z7125 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z602,Z4116,Z602,Z602⟩,⟨(R Z1230 u96 96),Z5113,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2044,Z6734,Z2044,Z2044⟩,⟨(R Z2909 u128 128),Z7258,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z725,(R Z4549 u127 127),Z725,Z725⟩,⟨Z1510,(R Z5320 u91 91),Z1510,Z1510⟩,⟨Z2320,Z6839,Z2320,Z2320⟩,⟨Z3390,Z7393,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,Z7430,(R u65 Z21 65)⟩,⟨(R u32 Z761 32),(R Z4646 u127 127),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u32 Z1554 32),(R (R Z5411 u115 115) u127 127),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u106 Z2375 106),(R Z6875 u111 111),(R u106 Z2375 106),(R u106 Z2375 106)⟩⟩,⟨⟨(R u65 Z219 65),Z3684,Z7592,(R u65 Z219 65)⟩,⟨(R u68 Z1002 68),(R Z4819 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1776,(R Z5579 u115 115),Z1776,Z1776⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7018,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3880,Z7748,(R (R Z436 u89 89) u105 105)⟩,⟨Z1141,Z4995,Z1141,Z1141⟩,⟨Z1959,(R Z5818 u115 115),Z1959,Z1959⟩,⟨(R u53 Z2763 53),Z7173,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z653,Z4230,Z653,Z653⟩,⟨Z1331,Z5174,Z1331,Z1331⟩,⟨Z2079,(R Z6761 u111 111),Z2079,Z2079⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7298,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3527,Z7455,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u1 Z814 1),Z4685,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1572,(R (R Z5463 u91 91) u127 127),Z1572,Z1572⟩,⟨Z2407,Z6904,Z2407,Z2407⟩⟩,⟨⟨(R Z280 u78 78),Z3737,Z7643,(R Z280 u78 78)⟩,⟨(R u53 Z1041 53),(R (R Z4868 u78 78) u107 107),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1831 4),(R Z5686 u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2611 u113 113) u122 122),Z7057,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩⟩,⟨⟨(R Z540 u91 91),(R Z3986 u78 78),(R Z7784 u111 111),(R Z540 u91 91)⟩,⟨Z1169,Z5036,Z1169,Z1169⟩,⟨Z1976,Z5848,Z1976,Z1976⟩,⟨(R u53 Z2817 53),Z7198,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z669,(R (R Z4349 u91 91) u115 115),Z669,Z669⟩,⟨(R Z1418 u60 60),Z5223,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2191,Z6787,Z2191,Z2191⟩,⟨(R u64 Z3267 64),(R Z7340 u111 111),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3577,Z7475,(R u4 Z153 4)⟩,⟨Z901,(R Z4732 u127 127),Z901,Z901⟩,⟨(R u32 Z1618 32),(R (R Z5494 u91 91) u115 115),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2426,Z6935,Z2426,Z2426⟩⟩,⟨⟨Z329,Z3787,(R Z7664 u111 111),Z329⟩,⟨Z1093,(R (R Z4894 u78 78) u115 115),Z1093,Z1093⟩,⟨Z1865,(R (R Z5724 u107 107) u127 127),Z1865,Z1865⟩,⟨(R u124 Z2707 124),Z7095,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4033 u78 78),(R Z7837 u111 111),(R u68 Z574 68)⟩,⟨(R u32 Z1197 32),Z5071,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2025 u111 111),Z6718,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u64 Z2879 64),Z7238,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z713,Z4498,Z713,Z713⟩,⟨(R Z1497 u125 125),Z5288,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2268 u42 42) u60 60),Z6820,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3352,(R Z7367 u111 111),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3637,Z7522,(R u68 Z171 68)⟩,⟨(R Z966 u115 115),(R Z4777 u78 78),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R (R Z1706 u105 105) u113 113),(R Z5541 u127 127),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2469,Z6977,Z2469,Z2469⟩⟩,⟨⟨(R u68 Z365 68),Z3833,Z7699,(R u68 Z365 68)⟩,⟨Z1117,Z4923,Z1117,Z1117⟩,⟨Z1925,(R Z5794 u107 107),Z1925,Z1925⟩,⟨(R u117 Z2740 117),Z7133,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z611,Z4162,Z611,Z611⟩,⟨(R Z1234 u96 96),Z5136,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2056,Z6739,Z2056,Z2056⟩,⟨(R u57 Z2917 57),(R Z7262 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z733,(R Z4594 u107 107),Z733,Z733⟩,⟨(R u32 Z1514 32),Z5333,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R (R (R Z2344 u105 105) u111 111) u125 125),(R Z6845 u111 111),(R (R (R Z2344 u105 105) u111 111) u125 125),(R (R (R Z2344 u105 105) u111 111) u125 125)⟩,⟨Z3417,Z7402,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3427,Z7414,(R u1 Z7 1)⟩,⟨Z742,(R Z4616 u107 107),Z742,Z742⟩,⟨Z1519,(R Z5372 u127 127),Z1519,Z1519⟩,⟨Z2350,(R Z6853 u111 111),Z2350,Z2350⟩⟩,⟨⟨(R u1 Z176 1),Z3645,(R Z7536 u111 111),(R u1 Z176 1)⟩,⟨(R u4 Z973 4),(R Z4792 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1738 u42 42),(R (R Z5558 u107 107) u127 127),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u64 Z2474 64),Z6986,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u68 Z373 68),Z3854,(R Z7715 u111 111),(R u68 Z373 68)⟩,⟨Z1122,(R Z4952 u91 91),Z1122,Z1122⟩,⟨Z1945,(R Z5800 u107 107),Z1945,Z1945⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z7142 u111 111),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨Z638,Z4174,Z638,Z638⟩,⟨Z1296,(R Z5157 u107 107),Z1296,Z1296⟩,⟨Z2062,Z6748,Z2062,Z2062⟩,⟨(R (R u57 Z2929 57) u59 59),Z7279,(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3489,Z7439,(R u65 Z28 65)⟩,⟨(R u32 Z774 32),Z4658,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 Z1559 32),(R Z5429 u91 91),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2382,Z6886,Z2382,Z2382⟩⟩,⟨⟨Z248,Z3694,Z7601,Z248⟩,⟨(R u68 Z1012 68),(R Z4841 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1790,(R Z5654 u107 107),Z1790,Z1790⟩,⟨Z2582,(R Z7031 u111 111),Z2582,Z2582⟩⟩,⟨⟨(R Z466 u42 42),Z3885,(R Z7756 u111 111),(R Z466 u42 42)⟩,⟨Z1154,Z5010,Z1154,Z1154⟩,⟨Z1965,(R Z5828 u115 115),Z1965,Z1965⟩,⟨(R u117 Z2784 117),(R Z7185 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z658,(R Z4252 u127 127),Z658,Z658⟩,⟨(R Z1340 u122 122),(R Z5182 u127 127),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u57 Z2100 57),Z6770,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u64 Z3174 64),(R Z7304 u111 111),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3534,Z7461,(R u4 (R u1 Z89 1) 4)⟩,⟨Z864,(R (R Z4705 u115 115) u127 127),Z864,Z864⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z5480 u91 91) u107 107) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨Z2412,Z6912,Z2412,Z2412⟩⟩,⟨⟨Z302,Z3756,Z7648,Z302⟩,⟨(R u117 Z1059 117),(R Z4876 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1838 4),(R Z5692 u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2666,(R Z7065 u111 111),Z2666,Z2666⟩⟩,⟨⟨Z546,(R Z3994 u78 78),(R Z7805 u111 111),Z546⟩,⟨Z1177,Z5043,Z1177,Z1177⟩,⟨Z1995,(R Z5859 u127 127),Z1995,Z1995⟩,⟨(R u53 Z2822 53),(R Z7212 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z676,(R (R Z4368 u91 91) u127 127),Z676,Z676⟩,⟨Z1469,Z5250,Z1469,Z1469⟩,⟨Z2207,Z6795,Z2207,Z2207⟩,⟨(R u64 Z3278 64),Z7353,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3593,(R Z7483 u111 111),(R u68 Z160 68)⟩,⟨Z915,(R Z4744 u78 78),Z915,Z915⟩,⟨(R u32 Z1623 32),(R (R Z5501 u91 91) u115 115),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2458,Z6941,Z2458,Z2458⟩⟩,⟨⟨(R u4 Z335 4),Z3794,Z7674,(R u4 Z335 4)⟩,⟨Z1102,(R (R Z4903 u78 78) u127 127),Z1102,Z1102⟩,⟨(R u117 Z1900 117),Z5736,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2722 53),Z7114,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4045 u78 78) u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1211,(R Z5088 u91 91),Z1211,Z1211⟩,⟨Z2030,Z6725,Z2030,Z2030⟩,⟨Z2897,Z7249,Z2897,Z2897⟩⟩,⟨⟨Z718,(R Z4510 u127 127),Z718,Z718⟩,⟨(R u32 Z1502 32),Z5296,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u124 Z2285 124),(R Z6826 u111 111),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3373,Z7383,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3445,Z7421,(R u1 Z13 1)⟩,⟨Z752,(R (R Z4620 u107 107) u127 127),Z752,Z752⟩,⟨Z1535,(R (R Z5389 u107 107) u127 127),Z1535,Z1535⟩,⟨Z2357,Z6865,Z2357,Z2357⟩⟩,⟨⟨(R u65 Z206 65),Z3674,Z7568,(R u65 Z206 65)⟩,⟨(R u4 Z982 4),(R (R Z4798 u78 78) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z1746 106),(R Z5565 u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2498,Z6997,Z2498,Z2498⟩⟩,⟨⟨Z387,Z3873,(R Z7730 u111 111),Z387⟩,⟨Z1126,(R Z4964 u91 91),Z1126,Z1126⟩,⟨Z1949,(R (R Z5807 u107 107) u115 115),Z1949,Z1949⟩,⟨(R u53 Z2756 53),(R Z7155 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z644,(R Z4185 u127 127),Z644,Z644⟩,⟨Z1305,(R (R Z5164 u107 107) u127 127),Z1305,Z1305⟩,⟨Z2068,Z6753,Z2068,Z2068⟩,⟨(R u124 (R u123 Z3086 123) 124),(R Z7287 u111 111),(R u124 (R u123 Z3086 123) 124),(R u124 (R u123 Z3086 123) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,Z7444,(R u65 Z32 65)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z4669 u127 127),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u32 Z1563 32),(R Z5448 u91 91),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u106 Z2391 106),Z6891,(R u106 Z2391 106),(R u106 Z2391 106)⟩⟩,⟨⟨Z254,Z3726,(R Z7624 u111 111),Z254⟩,⟨Z1018,(R (R Z4848 u78 78) u127 127),Z1018,Z1018⟩,⟨(R (R Z1816 u107 107) u115 115),(R Z5673 u107 107),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨Z2599,Z7043,Z2599,Z2599⟩⟩,⟨⟨(R Z487 u78 78),(R Z3973 u78 78),(R Z7763 u111 111),(R Z487 u78 78)⟩,⟨Z1160,(R Z5025 u107 107),Z1160,Z1160⟩,⟨Z1969,(R Z5834 u127 127),Z1969,Z1969⟩,⟨(R u117 Z2788 117),Z7191,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z662,Z4290,Z662,Z662⟩,⟨Z1358,(R Z5192 u127 127),Z1358,Z1358⟩,⟨(R u106 Z2177 106),(R Z6776 u111 111),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R (R Z3206 u122 122) u125 125) u128 128),Z7323,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3550,(R Z7465 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨Z887,(R Z4717 u127 127),Z887,Z887⟩,⟨(R u32 Z1611 32),(R Z5486 u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2416,Z6917,Z2416,Z2416⟩⟩,⟨⟨Z307,Z3776,Z7654,Z307⟩,⟨(R u117 Z1067 117),(R Z4883 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1854 68),(R (R Z5701 u115 115) u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2673,Z7073,Z2673,Z2673⟩⟩,⟨⟨(R u4 Z555 4),(R Z4020 u78 78),(R Z7820 u111 111),(R u4 Z555 4)⟩,⟨Z1181,(R Z5053 u127 127),Z1181,Z1181⟩,⟨Z2004,(R (R Z5868 u115 115) u127 127),Z2004,Z2004⟩,⟨(R (R Z2857 u115 115) u127 127),(R Z7224 u111 111),(R (R Z2857 u115 115) u127 127),(R (R Z2857 u115 115) u127 127)⟩⟩,⟨⟨Z706,(R Z4420 u127 127),Z706,Z706⟩,⟨Z1473,Z5266,Z1473,Z1473⟩,⟨Z2242,Z6806,Z2242,Z2242⟩,⟨Z3319,Z7358,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3613,Z7503,(R u68 Z164 68)⟩,⟨Z926,(R Z4752 u78 78),Z926,Z926⟩,⟨(R u32 Z1627 32),Z5525,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u64 Z2462 64),(R Z6956 u111 111),(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u4 Z345 4),Z3803,(R Z7682 u111 111),(R u4 Z345 4)⟩,⟨Z1107,Z4910,Z1107,Z1107⟩,⟨(R u117 Z1909 117),(R (R Z5746 u115 115) u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2728 53),Z7119,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z592 68),Z4096,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1221,Z5107,Z1221,Z1221⟩,⟨Z2036,Z6731,Z2036,Z2036⟩,⟨(R Z2906 u128 128),Z7253,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z722,Z4537,Z722,Z722⟩,⟨Z1506,Z5308,Z1506,Z1506⟩,⟨Z2316,Z6834,Z2316,Z2316⟩,⟨Z3384,Z7388,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3458,Z7426,(R u1 Z17 1)⟩,⟨(R Z756 u111 111),Z4641,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5401,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2364,(R Z6871 u111 111),Z2364,Z2364⟩⟩,⟨⟨(R u65 Z213 65),Z3680,Z7586,(R u65 Z213 65)⟩,⟨(R u4 Z989 4),(R (R Z4809 u78 78) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z1755 106),(R Z5571 u127 127),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2504 u111 111) u128 128),Z7004,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z3877,Z7739,(R u65 Z415 65)⟩,⟨Z1134,Z4977,Z1134,Z1134⟩,⟨Z1954,(R (R Z5813 u107 107) u127 127),Z1954,Z1954⟩,⟨(R u53 Z2760 53),Z7163,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z648 u78 78),Z4198,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1325,(R Z5171 u127 127),Z1325,Z1325⟩,⟨Z2076,Z6758,Z2076,Z2076⟩,⟨(R (R u124 (R Z3104 u122 122) 124) u128 128),Z7295,(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3503,(R Z7450 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z809 u96 96),(R Z4673 u115 115),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1568,(R (R Z5455 u91 91) u107 107),Z1568,Z1568⟩,⟨Z2404,(R Z6898 u111 111),Z2404,Z2404⟩⟩,⟨⟨(R Z276 u78 78),Z3732,Z7639,(R Z276 u78 78)⟩,⟨(R u53 Z1036 53),(R Z4855 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1825 4),Z5680,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2608 u113 113) u122 122),(R Z7050 u111 111),(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩⟩,⟨⟨Z515,(R Z3982 u78 78),Z7777,Z515⟩,⟨Z1164,Z5032,Z1164,Z1164⟩,⟨Z1973,(R Z5843 u115 115),Z1973,Z1973⟩,⟨(R u53 Z2808 53),Z7195,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z666,(R Z4310 u127 127),Z666,Z666⟩,⟨(R Z1367 u59 59),(R Z5215 u91 91),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),Z6783,(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,⟨(R u64 Z3221 64),Z7334,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3570,(R Z7471 u111 111),(R u4 Z147 4)⟩,⟨Z895,(R Z4729 u127 127),Z895,Z895⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z5490 u91 91),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2420,Z6928,Z2420,Z2420⟩⟩,⟨⟨Z321,Z3783,Z7658,Z321⟩,⟨Z1087,(R (R Z4888 u78 78) u127 127),Z1087,Z1087⟩,⟨(R u68 Z1862 68),(R Z5717 u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u124 Z2703 124),(R Z7079 u111 111),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4029 u78 78) u115 115),(R Z7830 u111 111),(R u4 Z563 4)⟩,⟨(R u32 Z1191 32),Z5065,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2016,Z6713,Z2016,Z2016⟩,⟨(R u64 Z2876 64),Z7232,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z710,Z4491,Z710,Z710⟩,⟨Z1487,(R Z5283 u107 107),Z1487,Z1487⟩,⟨(R (R Z2265 u42 42) u60 60),(R Z6815 u111 111),(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨Z3337,Z7364,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3632,Z7513,(R u68 Z168 68)⟩,⟨Z940,(R Z4764 u78 78),Z940,Z940⟩,⟨(R u65 Z1689 65),Z5535,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2466 64),Z6973,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u4 Z352 4),Z3823,Z7692,(R u4 Z352 4)⟩,⟨Z1114,Z4917,Z1114,Z1114⟩,⟨(R u117 Z1917 117),(R Z5789 u107 107),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2735 53),Z7128,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z603,(R Z4118 u127 127),Z603,Z603⟩,⟨Z1231,(R Z5114 u127 127),Z1231,Z1231⟩,⟨Z2046,Z6736,Z2046,Z2046⟩,⟨(R Z2910 u128 128),Z7259,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z726,(R Z4550 u127 127),Z726,Z726⟩,⟨(R u32 Z1511 32),(R Z5325 u91 91),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2321,Z6842,Z2321,Z2321⟩,⟨Z3412,Z7398,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3469,(R Z7431 u111 111),(R u65 Z22 65)⟩,⟨Z762,(R Z4648 u127 127),Z762,Z762⟩,⟨(R u32 Z1555 32),Z5413,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2376,Z6876,Z2376,Z2376⟩⟩,⟨⟨Z225,Z3686,Z7593,Z225⟩,⟨(R u68 Z1004 68),(R Z4822 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1782,(R (R Z5580 u115 115) u127 127),Z1782,Z1782⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7019 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z440,Z3881,Z7749,Z440⟩,⟨Z1146,(R Z5001 u127 127),Z1146,Z1146⟩,⟨Z1961,Z5819,Z1961,Z1961⟩,⟨(R u117 Z2780 117),Z7177,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z654,Z4245,Z654,Z654⟩,⟨(R (R Z1336 u89 89) u122 122),Z5176,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2080,Z6764,Z2080,Z2080⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7299,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3528,Z7456,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z840 65),(R Z4689 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1593,(R (R Z5474 u91 91) u107 107),Z1593,Z1593⟩,⟨Z2408,Z6906,Z2408,Z2408⟩⟩,⟨⟨Z281,Z3738,Z7644,Z281⟩,⟨(R u53 Z1043 53),(R (R Z4869 u78 78) u107 107),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1833 4),Z5687,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2623,Z7058,Z2623,Z2623⟩⟩,⟨⟨(R Z541 u107 107),(R Z3988 u78 78),(R Z7788 u111 111),(R Z541 u107 107)⟩,⟨Z1172,(R Z5037 u115 115),Z1172,Z1172⟩,⟨Z1977,(R Z5849 u127 127),Z1977,Z1977⟩,⟨(R u53 Z2818 53),(R Z7199 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z670,(R Z4361 u91 91),Z670,Z670⟩,⟨(R u124 Z1435 124),Z5228,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2194,Z6788,Z2194,Z2194⟩,⟨(R u64 (R u32 Z3268 32) 64),Z7341,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3579,(R Z7476 u111 111),(R u4 Z154 4)⟩,⟨Z908,(R Z4737 u78 78),Z908,Z908⟩,⟨(R u64 (R u32 Z1619 32) 64),(R Z5495 u91 91),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2454,Z6936,Z2454,Z2454⟩⟩,⟨⟨Z330,Z3789,Z7667,Z330⟩,⟨Z1097,(R (R Z4896 u78 78) u115 115),Z1097,Z1097⟩,⟨Z1871,Z5725,Z1871,Z1871⟩,⟨(R u124 Z2709 124),Z7098,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4035 u78 78),(R Z7840 u111 111),(R u68 Z577 68)⟩,⟨Z1198,(R Z5072 u127 127),Z1198,Z1198⟩,⟨Z2026,Z6719,Z2026,Z2026⟩,⟨Z2882,Z7243,Z2882,Z2882⟩⟩,⟨⟨Z714,Z4499,Z714,Z714⟩,⟨(R (R Z1498 u89 89) u125 125),Z5290,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u124 (R u106 Z2280 106) 124),Z6821,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨Z3353,Z7373,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3639,Z7525,(R u68 Z172 68)⟩,⟨(R (R Z967 u91 91) u115 115),(R Z4780 u78 78),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z1712,(R Z5551 u107 107),Z1712,Z1712⟩,⟨(R u64 Z2470 64),Z6978,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u68 Z366 68),Z3835,Z7700,(R u68 Z366 68)⟩,⟨Z1118,(R Z4936 u127 127),Z1118,Z1118⟩,⟨Z1935,(R (R Z5795 u107 107) u127 127),Z1935,Z1935⟩,⟨(R u117 Z2741 117),(R Z7134 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z615,Z4166,Z615,Z615⟩,⟨(R u57 Z1239 57),(R Z5137 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2058,Z6742,Z2058,Z2058⟩,⟨(R u57 Z2918 57),Z7268,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z734,(R Z4596 u107 107),Z734,Z734⟩,⟨(R u32 Z1515 32),Z5338,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R Z2345 u111 111) u125 125),Z6849,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3420,Z7407,Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39275 ok39275)
