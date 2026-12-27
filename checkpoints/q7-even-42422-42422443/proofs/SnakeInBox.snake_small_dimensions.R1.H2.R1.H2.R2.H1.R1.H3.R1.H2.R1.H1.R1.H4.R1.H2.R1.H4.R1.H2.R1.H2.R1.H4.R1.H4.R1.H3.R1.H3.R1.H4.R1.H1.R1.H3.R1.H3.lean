import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s43440 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 132507057856721) (lf 8560118002699601379364) (lf 90117)) (node (lf 17044242358287) (lf 3342697) (lf 17044242358287) (lf 17044242358287)) (node (lf 94300641436780481642561560) (lf 12482773050) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 48933972369429) (lf 6936714440123032567822) (lf 48933972369429) (lf 48933972369429))) (node (node (lf 1253521) (lf 8523604031) (lf 7969876246530466807864) (lf 1253521)) (node (lf 88255274414891845003001860) (lf 12483338298) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819325087) (lf 9372081008709192351820) (lf 12819325087) (lf 12819325087)) (node (lf 51133398278171) (lf 8560081965106489327636) (lf 51133398278171) (lf 51133398278171))) (node (node (lf 14026940557) (lf 3277083) (lf 14026940557) (lf 14026940557)) (node (lf 33538124898317) (lf 1135032459483644004) (lf 33538124898317) (lf 33538124898317)) (node (lf 127007486173379) (lf 846761398985261082) (lf 127007486173379) (lf 127007486173379)) (node (lf 811075) (lf 7674674279463350894614) (lf 811075) (lf 811075))) (node (node (lf 12416393365) (lf 3162439) (lf 12416393365) (lf 12416393365)) (node (lf 16174686377) (lf 112161729380396) (lf 16174686377) (lf 16174686377)) (node (lf 130306960629957) (lf 7969822179145682452492) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150666052578913616040) (lf 8560289133987883630618) (lf 9150666052578913616040) (lf 9150666052578913616040)))) (node (node (node (lf 1138823) (lf 13651140118577370775602) (lf 8560136018197622521894) (lf 1138823)) (node (lf 105014166282391) (lf 3375481) (lf 105014166282391) (lf 105014166282391)) (node (lf 32439015923739) (lf 126456320278586) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510330671253) (lf 7305793436785970806798) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 10403045515) (lf 8389533761) (lf 8117450201319434911804) (lf 10403045515)) (node (lf 10847144912192706764806) (lf 125353251864640) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 35738222010417) (lf 9371909876321398472788) (lf 35738222010417) (lf 35738222010417)) (node (lf 1810525) (lf 7969885233938512265236) (lf 1810525) (lf 1810525))) (node (node (lf 10182836929063844724740) (lf 3162407) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 130304007577765) (lf 9297969747952281223198) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973352521) (lf 882808887701962812) (lf 5973352521) (lf 5973352521)) (node (lf 130307497435301) (lf 7969876227838769135638) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 12550660251) (lf 3244369) (lf 12550660251) (lf 12550660251)) (node (lf 33538661720085) (lf 9297978767246163886132) (lf 33538661720085) (lf 33538661720085)) (node (lf 100949364644900102929465414) (lf 8191345237617185357836) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1663147) (lf 7674638256163890004000) (lf 1663147) (lf 1663147)))) (node (node (node (lf 1220741) (lf 8523800663) (lf 8117414165925346115632) (lf 1220741)) (node (lf 8191210140627843104918) (lf 3473791) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222026805) (lf 1135024762163740736) (lf 35738222026805) (lf 35738222026805)) (node (lf 122610110881991) (lf 5682272796012252938260) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 13758505101) (lf 3227913) (lf 8191291221909447508030) (lf 13758505101)) (node (lf 3825541157) (lf 1135020364855738446) (lf 3825541157) (lf 3825541157)) (node (lf 13624729795) (lf 125358956118106) (lf 13624729795) (lf 13624729795)) (node (lf 1135028616763703500) (lf 8117261029244364079126) (lf 1135028616763703500) (lf 1135028616763703500))) (node (node (lf 84023517546408279848181766) (lf 3424565) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11879669903) (lf 116558836432926) (lf 11879669903) (lf 11879669903)) (node (lf 6107553867) (lf 7969633027961332547596) (lf 6107553867) (lf 6107553867)) (node (lf 1071984270166769830) (lf 7305631313796454940698) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 12684845205) (lf 3293529) (lf 12684845205) (lf 12684845205)) (node (lf 65425170178103) (lf 131953475846196) (lf 65425170178103) (lf 65425170178103)) (node (lf 8781650092566125297862) (lf 6789077437138304417806) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177901) (lf 8560136014899087638560) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 598021) (lf 16711884985) (lf 8560226095687728234544) (lf 598021)) (node (lf 1335331) (lf 98964972503092) (lf 1335331) (lf 1335331)) (node (lf 16980091053) (lf 9298113888429124780108) (lf 16980091053) (lf 16980091053)) (node (lf 12691900403601495359512) (lf 6936696429023057936404) (lf 12691900403601495359512) (lf 12691900403601495359512))) (node (node (lf 2214731791) (lf 3408145) (lf 8191345275000580702288) (lf 2214731791)) (node (lf 1400875) (lf 15301927012) (lf 1400875) (lf 1400875)) (node (lf 117111747322053) (lf 136355548954736) (lf 117111747322053) (lf 117111747322053)) (node (lf 122610245099679) (lf 6936714444521079078934) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1253401) (lf 3391803) (lf 1253401) (lf 1253401)) (node (lf 1071961176731369614) (lf 139648580960286) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 51132727140365) (lf 7969714092754625363980) (lf 51132727140365) (lf 51132727140365)) (node (lf 108807751488355205353373736) (lf 7674674281662374150170) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 990879889287708812) (lf 3342687) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 101167352037526) (lf 1135007169977516086) (lf 101167352037526) (lf 101167352037526)) (node (lf 132505178579145) (lf 7674539167076483022862) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040911055) (lf 8117540257918819696672) (lf 16040911055) (lf 16040911055))))) (node (node (node (node (lf 155655) (lf 1085498367919587536) (lf 8117414159328276348964) (lf 155655)) (node (lf 52228882915343) (lf 3457387) (lf 52228882915343) (lf 52228882915343)) (node (lf 136901614280857) (lf 8855355991966666555450) (lf 136901614280857) (lf 136901614280857)) (node (lf 51133264076821) (lf 7674638246268285353998) (lf 51133264076821) (lf 51133264076821))) (node (node (lf 1646745) (lf 17114710206) (lf 8117504242315940200504) (lf 1646745)) (node (lf 125905692598437) (lf 112159112134720) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325175) (lf 117661569302606) (lf 17114325175) (lf 17114325175)) (node (lf 104576584825608357357895706) (lf 7969822183543728963604) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 7674638256168252850316) (lf 3244321) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538124849165) (lf 1135043454465704056) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486430125394151096454) (lf 846766896543399972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930430971941) (lf 7010609507207108591638) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 14564139161) (lf 3293511) (lf 14564139161) (lf 14564139161)) (node (lf 1080961228892078224) (lf 9371873825534146887724) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8707854109071898132676) (lf 7674692288364302270476) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909411) (lf 7674584212968361459744) (lf 909411) (lf 909411)))) (node (node (node (lf 1335435) (lf 2039989) (lf 8560280133385698639910) (lf 1335435)) (node (lf 122608365609119) (lf 3219847) (lf 122608365609119) (lf 122608365609119)) (node (lf 94905178115550791936065562) (lf 139650460008506) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232775721043) (lf 8191237152325639897102) (lf 52232775721043) (lf 52232775721043))) (node (node (lf 13624369291) (lf 3162371) (lf 8191246184813662093372) (lf 13624369291)) (node (lf 127005875314855) (lf 138547391594560) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362575921) (lf 131955623329876) (lf 4362575921) (lf 4362575921)) (node (lf 68725718556749) (lf 8191291198819703324692) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 10268876947) (lf 3309863) (lf 10268876947) (lf 10268876947)) (node (lf 103915460010125) (lf 102265185058846) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399367) (lf 990895278759051324) (lf 14027399367) (lf 14027399367)) (node (lf 65427989127239) (lf 7969930271034297679894) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 12550627467) (lf 3424597) (lf 12550627467) (lf 12550627467)) (node (lf 103916265447589) (lf 12080119860) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609573945547) (lf 5903624714399380570126) (lf 122609573945547) (lf 122609573945547)) (node (lf 8389533805) (lf 6936804522011184791584) (lf 8389533805) (lf 8389533805)))) (node (node (node (lf 188423) (lf 7986667575) (lf 8191210149419573297200) (lf 188423)) (node (lf 1318945) (lf 125353251864583) (lf 1318945) (lf 1318945)) (node (lf 68723570860085) (lf 15435874368) (lf 68723570860085) (lf 68723570860085)) (node (lf 122060287959238) (lf 6936651393026784149524) (lf 122060287959238) (lf 122060287959238))) (node (node (lf 43432789811215) (lf 3178765) (lf 7674737355146901635140) (lf 43432789811215)) (node (lf 7046897705) (lf 14228185172) (lf 7046897705) (lf 7046897705)) (node (lf 55531042021443) (lf 138553095848026) (lf 55531042021443) (lf 55531042021443)) (node (lf 52232909938719) (lf 6789122477532624715798) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 118207768879251) (lf 3359031) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819243151) (lf 8043744273325080887326) (lf 12819243151) (lf 12819243151)) (node (lf 13758980291) (lf 6493920523659648335884) (lf 13758980291) (lf 13758980291)) (node (lf 62129454243941) (lf 8191075029336124031002) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14832607387) (lf 3440987) (lf 14832607387) (lf 14832607387)) (node (lf 34638307581975) (lf 9372080995515052818484) (lf 34638307581975) (lf 34638307581975)) (node (lf 8781650092566125265038) (lf 7305586271203111387150) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484269) (lf 7674728328156437577760) (lf 16980484269) (lf 16980484269)))) (node (node (node (lf 335897) (lf 1040507) (lf 8560289146082511536176) (lf 335897)) (node (lf 87650737709102135901454371) (lf 1135006071204577332) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 35738356244511) (lf 119860458373196) (lf 35738356244511) (lf 35738356244511)) (node (lf 136903762043081) (lf 8117288049742616723476) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 3288473613) (lf 3277077) (lf 3288473613) (lf 3288473613)) (node (lf 3959775243) (lf 16644087928) (lf 3959775243) (lf 3959775243)) (node (lf 8412670170696942895236) (lf 139654620758136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140202699579599) (lf 6936723451720333836310) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 5972893719) (lf 3522875) (lf 5972893719) (lf 5972893719)) (node (lf 62125695672361) (lf 9297969755648862617644) (lf 62125695672361) (lf 62125695672361)) (node (lf 100344827939107644646129676) (lf 7969732107153134878732) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136905372803303) (lf 7674701303260138422298) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 990895282853150860) (lf 3457381) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 35737953558581) (lf 9371873831031705026614) (lf 35737953558581) (lf 35737953558581)) (node (lf 8855378520966094717072) (lf 8559982882616152113166) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1958095) (lf 6789149506826970382372) (lf 1958095) (lf 1958095))))) (node (node (node (node (lf 548875) (lf 1085498367650955440) (lf 8117504231320823922724) (lf 548875)) (node (lf 52231030431767) (lf 3359091) (lf 52231030431767) (lf 52231030431767)) (node (lf 9150418326558640242840) (lf 9371873833230728282170) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 12544200348022960848916) (lf 7969822180245194080270) (lf 12544200348022960848916) (lf 12544200348022960848916))) (node (node (lf 1006739467) (lf 8523849849) (lf 8191345261806441168952) (lf 1006739467)) (node (lf 8412526037914533249156) (lf 116557158711360) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738356260913) (lf 125358150811726) (lf 35738356260913) (lf 35738356260913)) (node (lf 122610379350171) (lf 7231970434992514236436) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 1812127763) (lf 3359011) (lf 1812127763) (lf 1812127763)) (node (lf 97318390292645) (lf 1144052852877934716) (lf 97318390292645) (lf 97318390292645)) (node (lf 1646665) (lf 846773495223779376) (lf 1646665) (lf 1646665)) (node (lf 13134568224772871192612) (lf 7969840199041750106134) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 50031738740763) (lf 3457357) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959873587) (lf 125355869110316) (lf 3959873587) (lf 3959873587)) (node (lf 8707854107422429315212) (lf 7674728317161321299980) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811051) (lf 6494001599448057430048) (lf 811051) (lf 811051)))) (node (node (node (lf 1597603) (lf 1876181) (lf 7969822198936891752496) (lf 1597603)) (node (lf 105014032031887) (lf 3441021) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916399583387) (lf 1144026463994478656) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232775720983) (lf 7969930266636251168782) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 9887652990688889487364) (lf 3293443) (lf 8191327249606954909756) (lf 9887652990688889487364)) (node (lf 15503646887) (lf 13691314252) (lf 15503646887) (lf 15503646887)) (node (lf 4362543137) (lf 119861129461846) (lf 4362543137) (lf 4362543137)) (node (lf 121510733455565) (lf 5903651740395191353366) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 14295441557) (lf 3457325) (lf 14295441557) (lf 14295441557)) (node (lf 6936768500368374268044) (lf 1134993975837982750) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14564270277) (lf 999903577525436478) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563847118798886) (lf 8191345243114743496726) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 120407194820747) (lf 3424599) (lf 120407194820747) (lf 120407194820747)) (node (lf 12416622757) (lf 112162266251316) (lf 12416622757) (lf 12416622757)) (node (lf 114912858267791) (lf 7674512145478718750734) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315693645) (lf 7969822190140798730272) (lf 7315693645) (lf 7315693645)))) (node (node (node (lf 1237127) (lf 66528440295481) (lf 8117450194722365145136) (lf 1237127)) (node (lf 1297054836638023696) (lf 1134993976576671774) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 68723839311917) (lf 17046683712) (lf 68723839311917) (lf 68723839311917)) (node (lf 122060220711062) (lf 5903651739295679725588) (lf 122060220711062) (lf 122060220711062))) (node (node (lf 9961593089371192508422) (lf 3293453) (lf 8191291225207982391364) (lf 9961593089371192508422)) (node (lf 15637749927) (lf 1144030862645379156) (lf 15637749927) (lf 15637749927)) (node (lf 55531042086981) (lf 131956697071716) (lf 55531042086981) (lf 55531042086981)) (node (lf 69825364418639) (lf 7305631311597431685142) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 118208171532435) (lf 3522871) (lf 118208171532435) (lf 118208171532435)) (node (lf 11476983951) (lf 119857371365406) (lf 11476983951) (lf 11476983951)) (node (lf 14698537163) (lf 6493929530858903093260) (lf 14698537163) (lf 14698537163)) (node (lf 62129454243881) (lf 6789194537325686030362) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 12684894349) (lf 3195229) (lf 12684894349) (lf 12684894349)) (node (lf 93696104730989123407855638) (lf 102266795671606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 44535523155985) (lf 8559964868217642598414) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523735143) (lf 8560172043696106668064) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 1187975) (lf 8389501021) (lf 7969840217733447778360) (lf 1187975)) (node (lf 93469629776035) (lf 12214919222) (lf 93469629776035) (lf 93469629776035)) (node (lf 69823350956063) (lf 126457528238156) (lf 69823350956063) (lf 69823350956063)) (node (lf 1117012018962530504) (lf 8117306064141126238228) (lf 1117012018962530504) (lf 1117012018962530504))) (node (node (lf 5436219409) (lf 3211543) (lf 5436219409) (lf 5436219409)) (node (lf 11611234443) (lf 16912449543) (lf 11611234443) (lf 11611234443)) (node (lf 47834058006599) (lf 846754801915494414) (lf 47834058006599) (lf 47834058006599)) (node (lf 1144036915530088654) (lf 6936768487716607623190) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 3825475609) (lf 3359043) (lf 3825475609) (lf 3825475609)) (node (lf 62126769446929) (lf 102266124582956) (lf 62126769446929) (lf 62126769446929)) (node (lf 112713566560397) (lf 7305703363693911605260) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803301) (lf 8560172040397571784730) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 34636831121435) (lf 3408231) (lf 34636831121435) (lf 34636831121435)) (node (lf 66524816023607) (lf 119858981978166) (lf 66524816023607) (lf 66524816023607)) (node (lf 5839167571) (lf 7010483402019495477262) (lf 5839167571) (lf 5839167571)) (node (lf 7584194609) (lf 7969786163542802956324) (lf 7584194609) (lf 7584194609))))) (node (node (node (node (lf 1138821) (lf 974899) (lf 6936804525309719674918) (lf 1138821)) (node (lf 88521357615247) (lf 3506547) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638710399003) (lf 9150548933142830039098) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564368581) (lf 7969840194643703595022) (lf 14564368581) (lf 14564368581))) (node (node (lf 9597722763) (lf 8523817025) (lf 7969849227131725791292) (lf 9597722763)) (node (lf 30239321546787) (lf 524293) (lf 30239321546787) (lf 30239321546787)) (node (lf 4362592313) (lf 139651802185806) (lf 4362592313) (lf 4362592313)) (node (lf 122060556427418) (lf 8117414150532183326740) (lf 122060556427418) (lf 122060556427418))) (node (node (lf 84672462880915) (lf 3227941) (lf 84672462880915) (lf 84672462880915)) (node (lf 95119232770189) (lf 810734798640676894) (lf 95119232770189) (lf 95119232770189)) (node (lf 7047028807) (lf 990893079735795768) (lf 7047028807) (lf 7047028807)) (node (lf 15638241477) (lf 7674701301061115166742) (lf 15638241477) (lf 15638241477))) (node (node (lf 10404368998033136959498) (lf 3457359) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 29140480991253) (lf 138550008840236) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523106831) (lf 8117504218126684389388) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941707) (lf 6936768493214165762080) (lf 1941707) (lf 1941707)))) (node (node (node (lf 172037) (lf 8121147495) (lf 7231970450385677025328) (lf 172037)) (node (lf 122606218043535) (lf 3359103) (lf 122606218043535) (lf 122606218043535)) (node (lf 855787295844155546) (lf 1144027563506122816) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 52232641372183) (lf 8117540248023215046670) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 9887797121270329483268) (lf 3547567) (lf 8191237178713918963774) (lf 9887797121270329483268)) (node (lf 3288670247) (lf 954876379760590926) (lf 3288670247) (lf 3288670247)) (node (lf 4765294659) (lf 136353804124246) (lf 4765294659) (lf 4765294659)) (node (lf 16980353243) (lf 7010456384819777716246) (lf 16980353243) (lf 16980353243))) (node (node (lf 47832447049751) (lf 3260721) (lf 47832447049751) (lf 47832447049751)) (node (lf 8707709974640019669132) (lf 7896134291938117009438) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638143177) (lf 5682236762817187397644) (lf 15638143177) (lf 15638143177)) (node (lf 131407277777063) (lf 6789122479731647971354) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10805797005) (lf 3178841) (lf 10805797005) (lf 10805797005)) (node (lf 1499191) (lf 117659824472116) (lf 1499191) (lf 1499191)) (node (lf 122609439694991) (lf 8559955861018387841038) (lf 122609439694991) (lf 122609439694991)) (node (lf 7315497005) (lf 7674692299359418548256) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 598023) (lf 66527500640313) (lf 8191246178216592326704) (lf 598023)) (node (lf 1297071879269580816) (lf 11543830572) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 139100906021037) (lf 1144052852273938496) (lf 139100906021037) (lf 139100906021037)) (node (lf 12691900403601495457864) (lf 8117261028144852451348) (lf 12691900403601495457864) (lf 12691900403601495457864))) (node (node (lf 13892837519) (lf 3244303) (lf 8560226107782356140102) (lf 13892837519)) (node (lf 12416589993) (lf 1144031961552699399) (lf 12416589993) (lf 12416589993)) (node (lf 97926681115943859833552900) (lf 131956831289446) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12913148743045081579550) (lf 8191075027137100775446) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 7895918115861830975622) (lf 3277113) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040583311) (lf 126454441230366) (lf 16040583311) (lf 16040583311)) (node (lf 8043708269824413548682) (lf 6493947545257412608012) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 108807751488355205487820840) (lf 7674638252865355120666) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 14832279693) (lf 3162463) (lf 14832279693) (lf 14832279693)) (node (lf 101717107859607) (lf 981884780365217846) (lf 101717107859607) (lf 101717107859607)) (node (lf 12396716465226405969936) (lf 6936669404126758780942) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17114734831) (lf 7969930276531855818784) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 1187973) (lf 16980484317) (lf 7674701319752812838968) (lf 1187973)) (node (lf 55528894308389) (lf 102263507386426) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216672799) (lf 139651667968076) (lf 69823216672799) (lf 69823216672799)) (node (lf 1117012018962432152) (lf 7231916391796985692180) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 11879456911) (lf 3326231) (lf 11879456911) (lf 11879456911)) (node (lf 12550758563) (lf 17046757502) (lf 12550758563) (lf 12550758563)) (node (lf 98531217821732469624815622) (lf 846759199962005526) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1144036915261587614) (lf 8117360108436166410262) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 10805780631) (lf 3227973) (lf 10805780631) (lf 10805780631)) (node (lf 91882494649641645356941328) (lf 1035922479140831276) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 114912724033677) (lf 8191147079233580695564) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803241) (lf 8117504225823265783834) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 52229017165847) (lf 3211625) (lf 52229017165847) (lf 52229017165847)) (node (lf 66524816023593) (lf 138550679928886) (lf 66524816023593) (lf 66524816023593)) (node (lf 6107619411) (lf 7969714093854136991758) (lf 6107619411) (lf 6107619411)) (node (lf 7583965233) (lf 7231952429390097743908) (lf 7583965233) (lf 7583965233)))))) (node (node (node (node (node (lf 155653) (lf 132507057856689) (lf 7305757420083579682852) (lf 155653)) (node (lf 34636696870935) (lf 3359083) (lf 34636696870935) (lf 34636696870935)) (node (lf 136901614297269) (lf 1135009369000771642) (lf 136901614297269) (lf 136901614297269)) (node (lf 51132995625029) (lf 6936768483318561112078) (lf 51132995625029) (lf 51132995625029))) (node (node (lf 1384593) (lf 115457101795695841518534718) (lf 8117450199120411656248) (lf 1384593)) (node (lf 88255274414894044227608580) (lf 12483354682) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325179) (lf 116562057658446) (lf 17114325179) (lf 17114325179)) (node (lf 52232909905947) (lf 6936804515414115024916) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 11879587985) (lf 3522847) (lf 11879587985) (lf 11879587985)) (node (lf 33538393350181) (lf 1144039658738401380) (lf 33538393350181) (lf 33538393350181)) (node (lf 127008023044291) (lf 828750299010629664) (lf 127008023044291) (lf 127008023044291)) (node (lf 811043) (lf 7969822184643240591382) (lf 811043) (lf 811043))) (node (node (lf 14563877013) (lf 3211591) (lf 14563877013) (lf 14563877013)) (node (lf 16174686353) (lf 8855355984270085161004) (lf 16174686353) (lf 16174686353)) (node (lf 121509793800333) (lf 8191183108030599725068) (lf 121509793800333) (lf 121509793800333)) (node (lf 893027) (lf 6493992592248802672672) (lf 893027) (lf 893027)))) (node (node (node (lf 1204359) (lf 2072825) (lf 7674701309857208188966) (lf 1204359)) (node (lf 122606352326807) (lf 3408249) (lf 122606352326807) (lf 122606352326807)) (node (lf 94905178124558541550665770) (lf 131953878499386) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14295802005) (lf 7674728318260832927758) (lf 14295802005) (lf 14295802005))) (node (node (lf 11476787339) (lf 8121098305) (lf 8191237177614407335996) (lf 11476787339)) (node (lf 10847144912192639614982) (lf 125353386082368) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 35738222010401) (lf 119860995244116) (lf 35738222010401) (lf 35738222010401)) (node (lf 51133398294605) (lf 8191246162823429537812) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 10182981044251920580612) (lf 3211559) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103915728511117) (lf 100066161770526) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047094345) (lf 891816086956720188) (lf 7047094345) (lf 7047094345)) (node (lf 15369543845) (lf 8117450180428713984022) (lf 15369543845) (lf 15369543845))) (node (node (lf 14698143899) (lf 3260753) (lf 14698143899) (lf 14698143899)) (node (lf 11363464596172608782372) (lf 837768491032854580) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 100949364644900102929465358) (lf 8560289126291302236172) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130857723052202) (lf 8117360113933724549152) (lf 130857723052202) (lf 130857723052202)))) (node (node (node (lf 1351813) (lf 8523800631) (lf 8191201142220318539824) (lf 1351813)) (node (lf 8191210140627843104910) (lf 3506559) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738222026797) (lf 1144031961552699456) (lf 35738222026797) (lf 35738222026797)) (node (lf 122610110881943) (lf 5903633724897170210836) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 13758734477) (lf 3260681) (lf 8191327250706466537534) (lf 13758734477)) (node (lf 7046766629) (lf 1144027563506122757) (lf 7046766629) (lf 7046766629)) (node (lf 111063963566275) (lf 126458467762266) (lf 111063963566275) (lf 111063963566275)) (node (lf 1826911) (lf 8191048005539336503318) (lf 1826911) (lf 1826911))) (node (node (lf 84023517546408279781031942) (lf 3473717) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819243175) (lf 8412670147600688250910) (lf 12819243175) (lf 12819243175)) (node (lf 6107521091) (lf 8117206980551277395980) (lf 6107521091) (lf 6107521091)) (node (lf 127558852591782) (lf 7674566195271317061658) (lf 127558852591782) (lf 127558852591782))) (node (node (lf 14832328853) (lf 3342681) (lf 14832328853) (lf 14832328853)) (node (lf 31339772698647) (lf 136351522422836) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191291231262545068174) (lf 6936651389728249266190) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906676941) (lf 7674701306558673305632) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 204817) (lf 136904835801273) (lf 8191327243009885143088) (lf 204817)) (node (lf 2617548835) (lf 954862085975212084) (lf 2617548835) (lf 2617548835)) (node (lf 1135011022429913260) (lf 9371900864724097204300) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 12691900403601361141784) (lf 7231844334202947633172) (lf 12691900403601361141784) (lf 12691900403601361141784))) (node (node (lf 3288473615) (lf 3178773) (lf 8560280156475442823248) (lf 3288473615)) (node (lf 3020251171) (lf 15436144742) (lf 3020251171) (lf 3020251171)) (node (lf 125908377247941) (lf 138554572243056) (lf 125908377247941) (lf 125908377247941)) (node (lf 140202699612367) (lf 7969732112650693017622) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1677910037) (lf 3440955) (lf 1677910037) (lf 1677910037)) (node (lf 1071961176731336846) (lf 6862999537914772619308) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 51132458639373) (lf 8191075021639542636556) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789404901) (lf 8191183115727181119514) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 990895282853200020) (lf 3514795) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 855785096552431766) (lf 112162400469046) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 132505178579089) (lf 7969687072256372719630) (lf 132505178579089) (lf 132505178579089)) (node (lf 1958119) (lf 8191327234213792120864) (lf 1958119) (lf 1958119))))) (node (node (node (node (lf 548871) (lf 1085498367919587504) (lf 8191201135623248773156) (lf 548871)) (node (lf 52231030431771) (lf 3506539) (lf 52231030431771) (lf 52231030431771)) (node (lf 833265998702641304) (lf 9298077849736501100602) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 48933972254741) (lf 8560081961807954444302) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 1646761) (lf 17114579134) (lf 8191291218610912624696) (lf 1646761)) (node (lf 125906229502117) (lf 112159246352448) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551833759) (lf 9371909873022863589454) (lf 140200551833759) (lf 140200551833759)) (node (lf 104576584816600607743361050) (lf 8117396136133673811988) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 1204243) (lf 3277089) (lf 1204243) (lf 1204243)) (node (lf 90673421238059478307651620) (lf 1135043454599921784) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8486466154191170060422) (lf 972867687720615972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731139018789) (lf 7231970436092025864214) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1269787) (lf 3342663) (lf 1269787) (lf 1269787)) (node (lf 3691421747) (lf 116559775957036) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 7969840193544191967244) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909387) (lf 7969732118148251156512) (lf 909387) (lf 909387)))) (node (node (node (lf 1597579) (lf 2072805) (lf 6936804530807277813808) (lf 1597579)) (node (lf 87421577519247) (lf 3375485) (lf 87421577519247) (lf 87421577519247)) (node (lf 94905178124557991190806554) (lf 9298185936127558189114) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 48934106587207) (lf 8560172033800502018062) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 1155085) (lf 3195139) (lf 7969930291925018607676) (lf 1155085)) (node (lf 12282290339) (lf 138547525812288) (lf 12282290339) (lf 12282290339)) (node (lf 4362575905) (lf 136353669906516) (lf 4362575905) (lf 4362575905)) (node (lf 1567303803656110156) (lf 8560226080294565445652) (lf 1567303803656110156) (lf 1567303803656110156))) (node (node (lf 12147925139) (lf 3326247) (lf 12147925139) (lf 12147925139)) (node (lf 130304812884133) (lf 8412553054010376405022) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564270279) (lf 999902478013808700) (lf 14564270279) (lf 14564270279)) (node (lf 65427989127207) (lf 8117504223624242528278) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 14698111115) (lf 3473749) (lf 14698111115) (lf 14698111115)) (node (lf 103916265447573) (lf 1026919677798383668) (lf 103916265447573) (lf 103916265447573)) (node (lf 114912858300559) (lf 6493920524759159963662) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194637) (lf 7231952427191074488352) (lf 7584194637) (lf 7584194637)))) (node (node (node (lf 319495) (lf 113039213253971785714155574) (lf 8560145030894435418160) (lf 319495)) (node (lf 35736342749209) (lf 10604290078) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570860077) (lf 16107044928) (lf 68723570860077) (lf 68723570860077)) (node (lf 122060287959190) (lf 7231799298206673846292) (lf 122060287959190) (lf 122060287959190))) (node (node (lf 43432789794827) (lf 3195149) (lf 8117459212916736180292) (lf 43432789794827)) (node (lf 11342766245) (lf 1026937272199315540) (lf 11342766245) (lf 11342766245)) (node (lf 46734412161093) (lf 139652607492186) (lf 46734412161093) (lf 46734412161093)) (node (lf 69825364451407) (lf 6936696430122569564182) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 118208171548823) (lf 3408183) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040583345) (lf 117658348077086) (lf 16040583345) (lf 16040583345)) (node (lf 14698520779) (lf 6936642381429482881036) (lf 14698520779) (lf 14698520779)) (node (lf 66527500755045) (lf 8560009910810986151962) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805747853) (lf 3473755) (lf 10805747853) (lf 10805747853)) (node (lf 65425170161703) (lf 837769590544482358) (lf 65425170161703) (lf 65425170161703)) (node (lf 8781650092016033906830) (lf 7674521152677973508110) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906480301) (lf 7969876233336327274528) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 598041) (lf 1007707) (lf 7010609525898806263864) (lf 598041)) (node (lf 11208532131) (lf 100064484130870) (lf 11208532131) (lf 11208532131)) (node (lf 69823350956091) (lf 9298140910026889052236) (lf 69823350956091) (lf 69823350956091)) (node (lf 136903762043033) (lf 8191075026037589147668) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 5435957261) (lf 3293461) (lf 5435957261) (lf 5435957261)) (node (lf 1417387) (lf 16644104312) (lf 1417387) (lf 1417387)) (node (lf 8412670172895966150788) (lf 139654889193596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 122609976598687) (lf 7305658333195195957270) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 2214797333) (lf 3350935) (lf 2214797333) (lf 2214797333)) (node (lf 35737416605713) (lf 819749694476828716) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724082885) (lf 8191093036038052151308) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789404873) (lf 8191210137324945391642) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1302559) (lf 3506533) (lf 1302559) (lf 1302559)) (node (lf 31339772813353) (lf 116560447045686) (lf 31339772813353) (lf 31339772813353)) (node (lf 1080978823360118928) (lf 6493974567954688507918) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1974385) (lf 6789194542823244169252) (lf 1974385) (lf 1974385))))) (node (node (node (node (lf 286739) (lf 1085497268139327664) (lf 6789194543922755797030) (lf 286739)) (node (lf 52231030431759) (lf 3391859) (lf 52231030431759) (lf 52231030431759)) (node (lf 1116994424628641944) (lf 116560715481146) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 121510599237829) (lf 8191183109130111352846) (lf 121510599237829) (lf 121510599237829))) (node (node (lf 1812045835) (lf 8523849841) (lf 8560280143281303289912) (lf 1812045835)) (node (lf 8412526040113556504708) (lf 116557292929088) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592317) (lf 131955220676686) (lf 4362592317) (lf 4362592317)) (node (lf 121510733373595) (lf 7305757411287486660628) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 10134659219) (lf 3424547) (lf 10134659219) (lf 10134659219)) (node (lf 103915728511147) (lf 94568603549726) (lf 103915728511147) (lf 103915728511147)) (node (lf 4899528773) (lf 846777891659677752) (lf 4899528773) (lf 4899528773)) (node (lf 15906709733) (lf 8117414151631694954518) (lf 15906709733) (lf 15906709733))) (node (node (lf 50031738707987) (lf 3490125) (lf 50031738707987) (lf 50031738707987)) (node (lf 1482805) (lf 126455380754476) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898083468) (lf 8191237151226128269324) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 614443) (lf 7674593220167616217120) (lf 614443) (lf 614443)))) (node (node (node (lf 7158066364012550996100) (lf 1876149) (lf 8191183127821809025072) (lf 7158066364012550996100)) (node (lf 122606218076303) (lf 3473789) (lf 122606218076303) (lf 122606218076303)) (node (lf 105015911211163) (lf 13825065024) (lf 105015911211163) (lf 105015911211163)) (node (lf 48934106488855) (lf 8117504219226196017166) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 9887797105876965343236) (lf 3326211) (lf 8560262131081817030716) (lf 9887797105876965343236)) (node (lf 8486322021408760414342) (lf 1144026463994478597) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362477601) (lf 9371927891819419615318) (lf 4362477601) (lf 4362477601)) (node (lf 14832853205) (lf 6493947550754970746902) (lf 14832853205) (lf 14832853205))) (node (node (lf 7822230218758660702340) (lf 3178801) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8707709976289488486564) (lf 112160789856286) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638012101) (lf 1044949469739376720) (lf 15638012101) (lf 15638012101)) (node (lf 108202919607636519910162470) (lf 8560280124589605617686) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 120409073901723) (lf 3473751) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622741) (lf 113261777895476) (lf 12416622741) (lf 12416622741)) (node (lf 122609573945487) (lf 7969660050658608447502) (lf 122609573945487) (lf 122609573945487)) (node (lf 7315693613) (lf 8191183119025716002848) (lf 7315693613) (lf 7315693613)))) (node (node (node (lf 1368199) (lf 8121032793) (lf 8191237171017337569328) (lf 1368199)) (node (lf 1297071879269629976) (lf 94566925991980) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 68723570810925) (lf 1135032458745249856) (lf 68723570810925) (lf 68723570810925)) (node (lf 1777753) (lf 6493947549655459119124) (lf 1777753) (lf 1777753))) (node (node (lf 9961593097067841052678) (lf 3326221) (lf 8560226106682844512324) (lf 9961593097067841052678)) (node (lf 11879653541) (lf 14362386518) (lf 11879653541) (lf 11879653541)) (node (lf 97926090784102505085681668) (lf 136354743648356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 52232641437727) (lf 7674566193072293806102) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 118209782145171) (lf 3178809) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819193999) (lf 8486484145493424947230) (lf 12819193999) (lf 12819193999)) (node (lf 13893197963) (lf 6936651388628737638412) (lf 13893197963) (lf 13893197963)) (node (lf 62129454227497) (lf 6936768489915630878746) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14832377997) (lf 3244381) (lf 14832377997) (lf 14832377997)) (node (lf 93696104730988573316399126) (lf 9150422830154240180278) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12396576851988690042896) (lf 5903651735997144842254) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7449927759) (lf 7969885240535582031904) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 1253511) (lf 8389500989) (lf 8117414170323392626744) (lf 1253511)) (node (lf 1351717) (lf 1116992772206690358) (lf 1351717) (lf 1351717)) (node (lf 34638576148511) (lf 131955086458956) (lf 34638576148511) (lf 34638576148511)) (node (lf 977398781112287384) (lf 8560027921910960783380) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 82209907429036952849072140) (lf 3227927) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1400995) (lf 16912539772) (lf 1400995) (lf 1400995)) (node (lf 56630687948871) (lf 936826794463068174) (lf 56630687948871) (lf 56630687948871)) (node (lf 1004422578034032798) (lf 7231916392896497319958) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 5972959257) (lf 3490115) (lf 5972959257) (lf 5972959257)) (node (lf 11215908654132547092496) (lf 9297996777246626889772) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 121509793849485) (lf 7674638245168773726220) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789388489) (lf 7674737332057157451802) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 52229017165851) (lf 3424615) (lf 52229017165851) (lf 52229017165851)) (node (lf 35737953542185) (lf 125356540198966) (lf 35737953542185) (lf 35737953542185)) (node (lf 6107603027) (lf 7231844330904412749838) (lf 6107603027) (lf 6107603027)) (node (lf 7584161873) (lf 8191147092427720228900) (lf 7584161873) (lf 7584161873))))) (node (node (node (node (lf 1204357) (lf 811091) (lf 7674674288259443916838) (lf 1204357)) (node (lf 105014166282395) (lf 3539315) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064487979) (lf 119859250413626) (lf 33539064487979) (lf 33539064487979)) (node (lf 119311307415701) (lf 8117414147233648443406) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 10403029131) (lf 8523751489) (lf 8117423179721670639676) (lf 10403029131)) (node (lf 10846928731713944436742) (lf 1089600) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 35738356162593) (lf 9372081009808703979598) (lf 35738356162593) (lf 35738356162593)) (node (lf 999920078253801626) (lf 8560136008302017871892) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 1220629) (lf 3260709) (lf 1220629) (lf 1220629)) (node (lf 103915460059277) (lf 7896017198347805163550) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436416069) (lf 990893081346408504) (lf 5436416069) (lf 5436416069)) (node (lf 15638241445) (lf 8191210135125922136086) (lf 15638241445) (lf 15638241445))) (node (node (lf 10404369013426501148690) (lf 3539279) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 33538930286629) (lf 139649520484396) (lf 33538930286629) (lf 33538930286629)) (node (lf 61029271347279) (lf 8191291194421656813580) (lf 61029271347279) (lf 61029271347279)) (node (lf 1941675) (lf 7010555469509138186272) (lf 1941675) (lf 1941675)))) (node (node (node (lf 303109) (lf 8121147479) (lf 7305757426680649449520) (lf 303109)) (node (lf 122608365592727) (lf 3383707) (lf 122608365592727) (lf 122608365592727)) (node (lf 103366643761306) (lf 14227767360) (lf 103366643761306) (lf 103366643761306)) (node (lf 103367511432038939215151174) (lf 8191327224318187470862) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 11610988683) (lf 3383707) (lf 8560172060188781084734) (lf 11610988683)) (node (lf 3825541159) (lf 963883579015348302) (lf 3825541159) (lf 3825541159)) (node (lf 97322144410151951708749891) (lf 138552827412566) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14832804045) (lf 7231817313704694988822) (lf 14832804045) (lf 14832804045))) (node (node (lf 84022336846697872777953286) (lf 3309873) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8707709976289488437388) (lf 8043708244528061857822) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1663051) (lf 5903597691702104670220) (lf 1663051) (lf 1663051)) (node (lf 128108608413863) (lf 6936696432321592819738) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12684894363) (lf 3211609) (lf 12684894363) (lf 12684894363)) (node (lf 31339772796951) (lf 8412679166894570913844) (lf 31339772796951) (lf 31339772796951)) (node (lf 131406606491847) (lf 5682272792713718054926) (lf 131406606491847) (lf 131406606491847)) (node (lf 16175177957) (lf 7969840204539308245024) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 139269) (lf 13872496543862660726840) (lf 8560181059691454447664) (lf 139269)) (node (lf 10805829785) (lf 1116987274514333740) (lf 10805829785) (lf 10805829785)) (node (lf 16980091067) (lf 113263388508236) (lf 16980091067) (lf 16980091067)) (node (lf 12691760790363645214744) (lf 6051252713483388846100) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 7600770206283894702214) (lf 3260687) (lf 8191327255104513048646) (lf 7600770206283894702214)) (node (lf 15637815465) (lf 14630821978) (lf 15637815465) (lf 15637815465)) (node (lf 97926681115943860034904068) (lf 136354877866086) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 12913288357382309134366) (lf 8560009908611962896406) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 7896026202252887867526) (lf 3309881) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 855780697633505422) (lf 131951999451166) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1679437) (lf 8559982881516640485388) (lf 1679437) (lf 1679437)) (node (lf 108807456308923179341512744) (lf 8117360110635189665818) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14832607381) (lf 3244383) (lf 14832607381) (lf 14832607381)) (node (lf 105015642742935) (lf 12214337590) (lf 105015642742935) (lf 105015642742935)) (node (lf 132505178595533) (lf 7010456380421731205134) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194319) (lf 8117504229121800667168) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 1253509) (lf 16980353213) (lf 7969849224932702535736) (lf 1253509)) (node (lf 55528894341157) (lf 102263641604154) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325111) (lf 9371981929517390020684) (lf 12819325111) (lf 12819325111)) (node (lf 1117012018828214424) (lf 7305703368091958116372) (lf 1117012018828214424) (lf 1117012018828214424))) (node (node (lf 14026940559) (lf 3162395) (lf 14026940559) (lf 14026940559)) (node (lf 12550758539) (lf 1035953267681312868) (lf 12550758539) (lf 12550758539)) (node (lf 98531217821735768226848774) (lf 936831192509579286) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9371950412022486253726) (lf 8191147084731138834454) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 12416393367) (lf 3260741) (lf 12416393367) (lf 12416393367)) (node (lf 11879686313) (lf 1116987273641459756) (lf 11879686313) (lf 11879686313)) (node (lf 130306960662733) (lf 8560081960708442816524) (lf 130306960662733) (lf 130306960662733)) (node (lf 8855486620552901755048) (lf 8560226083593100328986) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 34636831121423) (lf 3228009) (lf 34636831121423) (lf 34636831121423)) (node (lf 94298575369917379513745432) (lf 139650191573046) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 6107586627) (lf 8117288046444081840142) (lf 6107586627) (lf 6107586627)) (node (lf 132507192074449) (lf 7305739405685070168100) (lf 132507192074449) (lf 132507192074449)))))) (node (node (node (node (node (lf 548869) (lf 132507057660081) (lf 7674692301558441803812) (lf 548869)) (node (lf 52228882915351) (lf 3391851) (lf 52228882915351) (lf 52228882915351)) (node (lf 136901614297257) (lf 1144016568389730362) (lf 136901614297257) (lf 136901614297257)) (node (lf 46734814781461) (lf 7231916388498450808846) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 1646737) (lf 140203773386943) (lf 7969885253729721565240) (lf 1646737)) (node (lf 99517413499043) (lf 1080966174210916410) (lf 99517413499043) (lf 99517413499043)) (node (lf 140200551866527) (lf 9298113889528636407886) (lf 140200551866527) (lf 140200551866527)) (node (lf 104576584825608357357961290) (lf 7231952420594004721684) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 14027071633) (lf 3178785) (lf 14027071633) (lf 14027071633)) (node (lf 26941055082509) (lf 1144040757645852679) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023109831) (lf 846764697520144416) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 8191183113528157863958) (lf 1876069) (lf 1876069))) (node (node (lf 12416458905) (lf 3227975) (lf 12416458905) (lf 12416458905)) (node (lf 132503030833321) (lf 9371864818334892130348) (lf 132503030833321) (lf 132503030833321)) (node (lf 130305886822541) (lf 8560117989505461846028) (lf 130305886822541) (lf 130305886822541)) (node (lf 893003) (lf 6789140497428692369440) (lf 893003) (lf 893003)))) (node (node (node (lf 1597575) (lf 2040037) (lf 8191210143922015158310) (lf 1597575)) (node (lf 105014166282383) (lf 3449251) (lf 105014166282383) (lf 105014166282383)) (node (lf 94905178124558541550665754) (lf 136351925076026) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 990910679573102740) (lf 7969876223440722624526) (lf 990910679573102740) (lf 990910679573102740))) (node (node (lf 13624270987) (lf 1729451534465302592) (lf 7969885255928744820796) (lf 13624270987)) (node (lf 12282306727) (lf 131950321729600) (lf 12282306727) (lf 12282306727)) (node (lf 4362575929) (lf 125358553464916) (lf 4362575929) (lf 4362575929)) (node (lf 68725718605909) (lf 8560181044298291658772) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 83418980840614172431630340) (lf 3227943) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 130304812916909) (lf 8486322015906839314462) (lf 130304812916909) (lf 130304812916909)) (node (lf 7047159881) (lf 936852083230507068) (lf 7047159881) (lf 7047159881)) (node (lf 1062977070777794724) (lf 7674737329858134196246) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 12550627475) (lf 3342673) (lf 12550627475) (lf 12550627475)) (node (lf 11363464596172608782356) (lf 102266661453876) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 100949364644899552838074382) (lf 5534689832924518449166) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 8191147090228696973344) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1613957) (lf 7986798679) (lf 8560136023695180660784) (lf 1613957)) (node (lf 8191210140627843072142) (lf 3539327) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723839311931) (lf 14630469696) (lf 68723839311931) (lf 68723839311931)) (node (lf 119311441649815) (lf 6493929535256949604372) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 7527046280383705464964) (lf 3293449) (lf 8191345265104976052286) (lf 7527046280383705464964)) (node (lf 3825606697) (lf 1144027563506122759) (lf 3825606697) (lf 3825606697)) (node (lf 1613893) (lf 131956025983066) (lf 1613893) (lf 1613893)) (node (lf 52232909938767) (lf 8559982887014198624278) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 87421443301523) (lf 3506485) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879637135) (lf 9150539910550412492830) (lf 11879637135) (lf 11879637135)) (node (lf 6107521035) (lf 8559928838321111941132) (lf 6107521035) (lf 6107521035)) (node (lf 130857387475110) (lf 7969714100451206758426) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 12684845197) (lf 3359067) (lf 12684845197) (lf 12684845197)) (node (lf 65424767508519) (lf 138550545711156) (lf 65424767508519) (lf 65424767508519)) (node (lf 8781587041621250719886) (lf 7010438366023221690382) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 15906676909) (lf 8191210140623480274976) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 335889) (lf 136904768684216) (lf 8191345257408394657840) (lf 335889)) (node (lf 2886000675) (lf 1080962875676033076) (lf 2886000675) (lf 2886000675)) (node (lf 1564735) (lf 117661435084876) (lf 1564735) (lf 1564735)) (node (lf 136903762043093) (lf 7674566191972782178324) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 5435957263) (lf 3195157) (lf 8560289163674697580624) (lf 5435957263)) (node (lf 3959791659) (lf 16107217008) (lf 3959791659) (lf 3959791659)) (node (lf 7822338331541218279556) (lf 139654083887216) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 122610245034143) (lf 8560027923010472411158) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 2214797335) (lf 3473723) (lf 2214797335) (lf 2214797335)) (node (lf 1071961176328683662) (lf 810742495222071340) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100344827939109294114947140) (lf 8560009903114404757516) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835916005) (lf 7674692296060883664922) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 990895282853200012) (lf 3375461) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 104465886920854) (lf 9371864823832450269238) (lf 104465886920854) (lf 104465886920854)) (node (lf 1080978823360118984) (lf 8117261024846317568014) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17114718415) (lf 8191345248612301635616) (lf 17114718415) (lf 17114718415))))) (node (node (node (node (lf 155659) (lf 8892402629997261095088) (lf 8560136017098110894116) (lf 155659)) (node (lf 34636696838159) (lf 3285391) (lf 34636696838159) (lf 34636696838159)) (node (lf 1116994424628740264) (lf 9371864826031473524794) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 51132995510293) (lf 6936804512115580141582) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 7379454317793767374980) (lf 140203706269886) (lf 8560226100085774745656) (lf 7379454317793767374980)) (node (lf 6641602578041397330052) (lf 113258623778880) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325151) (lf 119860592590926) (lf 17114325151) (lf 17114325151)) (node (lf 104576584825607806998102042) (lf 8560117993903508357140) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 1543675923) (lf 3293473) (lf 1543675923) (lf 1543675923)) (node (lf 90673421238059478307651596) (lf 1144050653854679160) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8486466157489772093574) (lf 846767996055027750) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13134568226422340206660) (lf 7305757412386998288406) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 50029859659795) (lf 3375437) (lf 50029859659795) (lf 50029859659795)) (node (lf 3959857203) (lf 117659287601196) (lf 3959857203) (lf 3959857203)) (node (lf 8707800064226900869260) (lf 8191201122429109239820) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909355) (lf 8191093047033168429088) (lf 909355) (lf 909355)))) (node (node (node (lf 1335443) (lf 2072789) (lf 7231952435987167510576) (lf 1335443)) (node (lf 105014032031895) (lf 3391869) (lf 105014032031895) (lf 105014032031895)) (node (lf 105016045559979) (lf 9372080998813587701818) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232775721031) (lf 7674737325460087685134) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 42334217674763) (lf 3227907) (lf 8117504244514963456060) (lf 42334217674763)) (node (lf 15503515811) (lf 139647037456448) (lf 15503515811) (lf 15503515811)) (node (lf 35737953509409) (lf 138552693194836) (lf 35737953509409) (lf 35737953509409)) (node (lf 1567320846287716428) (lf 8191345242015231868948) (lf 1567320846287716428) (lf 1567320846287716428))) (node (node (lf 14295408787) (lf 3375405) (lf 14295408787) (lf 14295408787)) (node (lf 130303739076749) (lf 9297996769550045495326) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012103) (lf 1044938474623098940) (lf 15638012103) (lf 15638012103)) (node (lf 57731273252903) (lf 8560226081394077073430) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14698373275) (lf 3490133) (lf 14698373275) (lf 14698373275)) (node (lf 12685090997) (lf 1135006070465888308) (lf 12685090997) (lf 12685090997)) (node (lf 122609573945543) (lf 6936642382528994508814) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584194605) (lf 7305739403486046912544) (lf 7584194605) (lf 7584194605)))) (node (node (node (lf 581639) (lf 2039929) (lf 7305793455477668479024) (lf 581639)) (node (lf 35736342749201) (lf 10604306462) (lf 35736342749201) (lf 35736342749201)) (node (lf 35738221977645) (lf 16643981376) (lf 35738221977645) (lf 35738221977645)) (node (lf 118761685827734) (lf 8117243013746342936596) (lf 118761685827734) (lf 118761685827734))) (node (node (lf 9961376916589078724614) (lf 3244301) (lf 8191246189211708604484) (lf 9961376916589078724614)) (node (lf 11879653543) (lf 1117009264746889300) (lf 11879653543) (lf 11879653543)) (node (lf 55530505183301) (lf 9372081016405773746266) (lf 55530505183301) (lf 55530505183301)) (node (lf 52232909873183) (lf 7010483406417541988374) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 118209782161559) (lf 3424567) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040468623) (lf 8486466131094915432478) (lf 16040468623) (lf 16040468623)) (node (lf 13758980235) (lf 7231790286609372577804) (lf 13758980235) (lf 13758980235)) (node (lf 57731273498697) (lf 6493992588950267789338) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12684894357) (lf 3490139) (lf 12684894357) (lf 12684894357)) (node (lf 93694038668630720082395158) (lf 7600896327959819272246) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1712209) (lf 8117243010447808053262) (lf 1712209) (lf 1712209)) (node (lf 7584211047) (lf 8117450185926272122912) (lf 7584211047) (lf 7584211047)))) (node (node (node (lf 598057) (lf 1007675) (lf 7231970454783723536440) (lf 598057)) (node (lf 11476967587) (lf 927841587856785462) (lf 11476967587) (lf 11476967587)) (node (lf 35738356211743) (lf 9371927886321861476428) (lf 35738356211743) (lf 35738356211743)) (node (lf 136903762026697) (lf 8560009907512451268628) (lf 136903762026697) (lf 136903762026697))) (node (node (lf 3288604689) (lf 3326229) (lf 3288604689) (lf 3288604689)) (node (lf 11611234467) (lf 16912449541) (lf 11611234467) (lf 11611234467)) (node (lf 8412670172896167501956) (lf 828739303894351884) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 140202699579551) (lf 7674593214670058078230) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 3825410069) (lf 3522881) (lf 3825410069) (lf 3825410069)) (node (lf 62126769446957) (lf 100067101294636) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510062301387) (lf 6936768482219049484300) (lf 121510062301387) (lf 121510062301387)) (node (lf 132506789404841) (lf 7969876230037792391194) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 18144022454295) (lf 3539301) (lf 18144022454295) (lf 18144022454295)) (node (lf 66524279136309) (lf 117659958689846) (lf 66524279136309) (lf 66524279136309)) (node (lf 1080978823360086160) (lf 6789122473134578204686) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 62129856913489) (lf 6936768495413189017636) (lf 62129856913489) (lf 62129856913489))))) (node (node (node (node (lf 548899) (lf 974947) (lf 6936768496512700645414) (lf 548899)) (node (lf 86441664369572614550765582) (lf 3424627) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1116994424494424216) (lf 117660227125306) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14832836821) (lf 7010609502809062080526) (lf 14832836821) (lf 14832836821))) (node (node (lf 2885787659) (lf 8523849793) (lf 7231979464182001549372) (lf 2885787659)) (node (lf 8412526040113757855876) (lf 119855693643840) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738356228145) (lf 136353267253326) (lf 35738356228145) (lf 35738356228145)) (node (lf 122610245001371) (lf 7674692292762348781588) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 10403094675) (lf 3178789) (lf 10403094675) (lf 10403094675)) (node (lf 97318390292621) (lf 6715425577628246376478) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436416071) (lf 972878681226281016) (lf 5436416071) (lf 5436416071)) (node (lf 130307766132933) (lf 8191201127926667378710) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 50031738707979) (lf 3408207) (lf 50031738707979) (lf 50031738707979)) (node (lf 31339638579221) (lf 131952938975276) (lf 31339638579221) (lf 31339638579221)) (node (lf 1695823) (lf 8560172032700990390284) (lf 1695823) (lf 1695823)) (node (lf 109412288176133264657432618) (lf 8191102054232423186464) (lf 109412288176133264657432618) (lf 109412288176133264657432618)))) (node (node (node (lf 1089541) (lf 1745077) (lf 8560118009296671146032) (lf 1089541)) (node (lf 122608365592731) (lf 3506557) (lf 122608365592731) (lf 122608365592731)) (node (lf 104466222637226) (lf 1080977167783411776) (lf 104466222637226) (lf 104466222637226)) (node (lf 65426915254295) (lf 8191291195521168441358) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 8191345264005464424508) (lf 81000834017446539126980612)) (node (lf 1384489) (lf 1144026463994478599) (lf 1384489) (lf 1384489)) (node (lf 96716463925156082222497824) (lf 125358687682646) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 139103053766861) (lf 6789095455934860443670) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 1237015) (lf 3211569) (lf 1237015) (lf 1237015)) (node (lf 8707655931444491223180) (lf 9298077834343338311710) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564335817) (lf 990910671921840216) (lf 14564335817) (lf 14564335817)) (node (lf 108203214782563297027211302) (lf 8560289131788860375062) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 8043618172539877081226) (lf 3490135) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12148056213) (lf 9371873829932193398836) (lf 12148056213) (lf 12148056213)) (node (lf 131405666967695) (lf 8117234003248553295886) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389501005) (lf 8560118000500578123808) (lf 8389501005) (lf 8389501005)))) (node (node (node (lf 1630343) (lf 8121032761) (lf 8560172052492199690288) (lf 1630343)) (node (lf 1297071879269629968) (lf 94567060209708) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 12685107381) (lf 1080990361923141696) (lf 12685107381) (lf 12685107381)) (node (lf 48934106603593) (lf 7231817312605183361044) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 9961593097067773902854) (lf 3162383) (lf 8191345268403510935620) (lf 9961593097067773902854)) (node (lf 12416524453) (lf 14362402902) (lf 12416524453) (lf 12416524453)) (node (lf 97926681079912863791333380) (lf 138553766936676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69825364418591) (lf 7969714098252183502870) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 118209782210711) (lf 3211577) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819161231) (lf 9371927861033094037534) (lf 12819161231) (lf 12819161231)) (node (lf 14698504387) (lf 7674521151578461880332) (lf 14698504387) (lf 14698504387)) (node (lf 66527500738633) (lf 7231916395095520575514) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14832607393) (lf 3277149) (lf 14832607393) (lf 14832607393)) (node (lf 105015777091751) (lf 927841584031465526) (lf 105015777091751) (lf 105015777091751)) (node (lf 101553901283135817486237712) (lf 6493947546356924235790) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523735119) (lf 8191246169420499304480) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 1384583) (lf 8389369917) (lf 8560136028093227171896) (lf 1384583)) (node (lf 29140078338083) (lf 1135007170716205110) (lf 29140078338083) (lf 29140078338083)) (node (lf 69823216705591) (lf 136353133035596) (lf 69823216705591) (lf 69823216705591)) (node (lf 1117012018962530456) (lf 6789194534027151147028) (lf 1117012018962530456) (lf 1117012018962530456))) (node (node (lf 9731956877) (lf 3277079) (lf 9731956877) (lf 9731956877)) (node (lf 1532075) (lf 17046741118) (lf 1532075) (lf 1532075)) (node (lf 98530627489893313900199942) (lf 828743701940862996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1144036915530088606) (lf 7305703369191469744150) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 5973155865) (lf 3178821) (lf 5973155865) (lf 5973155865)) (node (lf 11216124835161333661736) (lf 963864884029161516) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 121510062301381) (lf 7969786150348663422988) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789388457) (lf 8560181047596826542106) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 18144022421519) (lf 3457383) (lf 18144022421519) (lf 18144022421519)) (node (lf 66524816023605) (lf 131953610063926) (lf 66524816023605) (lf 66524816023605)) (node (lf 5704933443) (lf 7305631307199385174030) (lf 5704933443) (lf 5704933443)) (node (lf 7584161841) (lf 6936804524210208047140) (lf 7584161841) (lf 7584161841))))) (node (node (node (node (lf 1335429) (lf 811059) (lf 8560118003799113007142) (lf 1335429)) (node (lf 122606352326811) (lf 3252619) (lf 122606352326811) (lf 122606352326811)) (node (lf 33539064422427) (lf 9298140900131284402234) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564368533) (lf 8191201123528620867598) (lf 14564368533) (lf 14564368533))) (node (node (lf 11476770955) (lf 8389599345) (lf 8191210156016643063868) (lf 11476770955)) (node (lf 10847144904496058220550) (lf 524295) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4362592305) (lf 117661971955796) (lf 4362592305) (lf 4362592305)) (node (lf 120960977551514) (lf 8191210134026410508308) (lf 120960977551514) (lf 120960977551514))) (node (node (lf 46732801122323) (lf 3309861) (lf 46732801122323) (lf 46732801122323)) (node (lf 103915728511141) (lf 98966650126366) (lf 103915728511141) (lf 103915728511141)) (node (lf 5973286981) (lf 999900278990553144) (lf 5973286981) (lf 5973286981)) (node (lf 128108474179749) (lf 7305793441184017317910) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10404369013426501148682) (lf 3178833) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 33538930286613) (lf 9372080991117006307372) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232238784527) (lf 8560226075896518934540) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958091) (lf 7231916398394055458848) (lf 1958091) (lf 1958091)))) (node (node (node (lf 565253) (lf 8121147447) (lf 7674692308155511570480) (lf 565253)) (node (lf 122608365592719) (lf 3408255) (lf 122608365592719) (lf 122608365592719)) (node (lf 104466155389082) (lf 14362001472) (lf 104466155389082) (lf 104466155389082)) (node (lf 103367511432038939215151126) (lf 8191345238716696985614) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 13758472331) (lf 3178761) (lf 8191246185913173721150) (lf 13758472331)) (node (lf 7046766631) (lf 981897977524863054) (lf 7046766631) (lf 7046766631)) (node (lf 13356277955) (lf 139652339056726) (lf 13356277955) (lf 13356277955)) (node (lf 16980353237) (lf 7305604289999667413014) (lf 16980353237) (lf 16980353237))) (node (node (lf 84023517438318590189256710) (lf 3375413) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879669927) (lf 113260301500446) (lf 11879669927) (lf 11879669927)) (node (lf 5302231115) (lf 6493893502061884063756) (lf 5302231115) (lf 5302231115)) (node (lf 130857454854342) (lf 7010483408616565243930) (lf 130857454854342) (lf 130857454854342))) (node (node (lf 14832378011) (lf 3227993) (lf 14832378011) (lf 14832378011)) (node (lf 34638441930791) (lf 119858847760436) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609439662223) (lf 5903633721598635327502) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980517101) (lf 8117414157129253093408) (lf 16980517101) (lf 16980517101)))) (node (node (node (lf 204805) (lf 16712016089) (lf 8117504237917893689392) (lf 204805)) (node (lf 10805829777) (lf 1135001673158066220) (lf 10805829777) (lf 10805829777)) (node (lf 12685058221) (lf 9371873843126332932172) (lf 12685058221) (lf 12685058221)) (node (lf 12691900403601495457816) (lf 6493974571253223391252) (lf 12691900403601495457816) (lf 12691900403601495457816))) (node (node (lf 1187857) (lf 3293455) (lf 8560289158177139441734) (lf 1187857)) (node (lf 15637881001) (lf 14630838362) (lf 15637881001) (lf 15637881001)) (node (lf 117111747289283) (lf 138553901154406) (lf 117111747289283) (lf 117111747289283)) (node (lf 122610245099727) (lf 6493992586751244533782) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 7896026205551489900678) (lf 3326265) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1071961176731369638) (lf 136350046027806) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 51132727140421) (lf 6493974566855176880140) (lf 51132727140421) (lf 51132727140421)) (node (lf 108807751456828358694338600) (lf 8191147086930162090010) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14832607373) (lf 3277151) (lf 14832607373) (lf 14832607373)) (node (lf 104465954168998) (lf 1035927976698970166) (lf 104465954168998) (lf 104465954168998)) (node (lf 132505178595529) (lf 7231817309306648477710) (lf 132505178595529) (lf 132505178595529)) (node (lf 1974511) (lf 8191291205416773091360) (lf 1974511) (lf 1974511)))) (node (node (node (lf 1384581) (lf 139104060407996) (lf 8191210153817619808312) (lf 1384581)) (node (lf 88253503491431971867082756) (lf 927843786880041018) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911309471) (lf 9372026965513663807564) (lf 105015911309471) (lf 105015911309471)) (node (lf 1794139) (lf 7674638249566820237332) (lf 1794139) (lf 1794139))) (node (node (lf 10805715085) (lf 3195163) (lf 10805715085) (lf 10805715085)) (node (lf 1417261) (lf 1080989263955099748) (lf 1417261) (lf 1417261)) (node (lf 98531217821735768159698950) (lf 972859989528608790) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 827491) (lf 8560081966206000955414) (lf 827491) (lf 827491))) (node (node (lf 14563877015) (lf 3293509) (lf 14563877015) (lf 14563877015)) (node (lf 11879686289) (lf 1135001672419377196) (lf 11879686289) (lf 11879686289)) (node (lf 121510062301325) (lf 6936804511016068513804) (lf 121510062301325) (lf 121510062301325)) (node (lf 9150634525732254580904) (lf 8117540254620284813338) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 52229017165839) (lf 3260777) (lf 52229017165839) (lf 52229017165839)) (node (lf 94300641405253634983526424) (lf 9372080996614564446262) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6107586579) (lf 8191075022739054264334) (lf 6107586579) (lf 6107586579)) (node (lf 132507192074417) (lf 7674674287159932289060) (lf 132507192074417) (lf 132507192074417)))))) (node (node (node (node (node (lf 90119) (lf 132506789224625) (lf 7969840206738331500580) (lf 90119)) (node (lf 34636696870927) (lf 3441003) (lf 34636696870927) (lf 34636696870927)) (node (lf 136901614297241) (lf 112162668904506) (lf 136901614297241) (lf 136901614297241)) (node (lf 51133264076869) (lf 7305703364793423233038) (lf 51133264076869) (lf 51133264076869))) (node (node (lf 1384601) (lf 17114710238) (lf 8191246182614638837816) (lf 1384601)) (node (lf 125905692565667) (lf 1135009369739460666) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819292319) (lf 8043744299713359953998) (lf 12819292319) (lf 12819292319)) (node (lf 104576584825608357357961242) (lf 7674674278363839266836) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 14027202705) (lf 3211553) (lf 14027202705) (lf 14027202705)) (node (lf 33538393350157) (lf 1135039056553410672) (lf 33538393350157) (lf 33538393350157)) (node (lf 7896134315035445444742) (lf 972865487086747680) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 59930430971973) (lf 8560117995003019984918) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 14563942553) (lf 3260743) (lf 14563942553) (lf 14563942553)) (node (lf 132503030833297) (lf 113261241024556) (lf 132503030833297) (lf 132503030833297)) (node (lf 130306960629901) (lf 7010609501709550452748) (lf 130306960629901) (lf 130306960629901)) (node (lf 892971) (lf 6936714450018637217824) (lf 892971) (lf 892971)))) (node (node (node (lf 1204363) (lf 2040021) (lf 8117450189224807006246) (lf 1204363)) (node (lf 122606352326799) (lf 3187075) (lf 122606352326799) (lf 122606352326799)) (node (lf 94905178124558541550600218) (lf 138550948364346) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1761367) (lf 8117450176030667472910) (lf 1761367) (lf 1761367))) (node (node (lf 11476885643) (lf 1729451534196801600) (lf 8117459208518689669180) (lf 11476885643)) (node (lf 15503532199) (lf 136348502523968) (lf 15503532199) (lf 15503532199)) (node (lf 35738221944865) (lf 126458065109076) (lf 35738221944865) (lf 35738221944865)) (node (lf 68725718605901) (lf 7969930269934786052116) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 10182981059645284720644) (lf 3260711) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 130304007577741) (lf 837756396404949022) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490512069) (lf 972880880249536572) (lf 13490512069) (lf 13490512069)) (node (lf 1892455) (lf 8560181045397803286550) (lf 1892455) (lf 1892455))) (node (node (lf 14698111123) (lf 3375445) (lf 14698111123) (lf 14698111123)) (node (lf 11363464594523139899412) (lf 9371783757939645825076) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 114912858300615) (lf 5682263785514463297550) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194661) (lf 8560081971703559094304) (lf 7584194661) (lf 7584194661)))) (node (node (node (lf 122887) (lf 7986798647) (lf 7305766433879904206896) (lf 122887)) (node (lf 8191210140077751713934) (lf 3309953) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 33539064504365) (lf 15301640256) (lf 33539064504365) (lf 33539064504365)) (node (lf 122609976533143) (lf 6789077440436839301140) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 1171471) (lf 3326217) (lf 8560289153779092930622) (lf 1171471)) (node (lf 7046832169) (lf 14228168788) (lf 7046832169) (lf 7046832169)) (node (lf 46734143692867) (lf 136354072559706) (lf 46734143692867) (lf 46734143692867)) (node (lf 69825364451415) (lf 6493974572352735019030) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 100615582834835) (lf 3522869) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040468647) (lf 9298113863140357341214) (lf 16040468647) (lf 16040468647)) (node (lf 13893214411) (lf 5903624713299868942348) (lf 13893214411) (lf 13893214411)) (node (lf 1908841) (lf 8117288053041151606810) (lf 1908841) (lf 1908841))) (node (node (lf 14832328845) (lf 3391835) (lf 14832328845) (lf 14832328845)) (node (lf 65424767508503) (lf 139650057355316) (lf 65424767508503) (lf 65424767508503)) (node (lf 8781650092566125297806) (lf 7231799294908138962958) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980484301) (lf 7305793446681575456800) (lf 16980484301) (lf 16980484301)))) (node (node (node (lf 598033) (lf 1024123) (lf 8560280138883256778800) (lf 598033)) (node (lf 3422871587) (lf 1116991672560844852) (lf 3422871587) (lf 3422871587)) (node (lf 35738356244535) (lf 9371909871923351961676) (lf 35738356244535) (lf 35738356244535)) (node (lf 119311441764505) (lf 7969714097152671875092) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 2214731789) (lf 3227925) (lf 2214731789) (lf 2214731789)) (node (lf 3959775267) (lf 16107233392) (lf 3959775267) (lf 3959775267)) (node (lf 8412634141899923931268) (lf 138555109113976) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140202699612319) (lf 6494001593950499291158) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 3825410071) (lf 3506491) (lf 3825410071) (lf 3825410071)) (node (lf 1450033) (lf 98967589650476) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947084) (lf 7674584201973245181964) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608659625) (lf 8117414153830718210074) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 990895282450497676) (lf 3424613) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1515577) (lf 113261912113206) (lf 1515577) (lf 1515577)) (node (lf 941365585509941392) (lf 8191048001141289992206) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2089199) (lf 8560289137286418513952) (lf 2089199) (lf 2089199))))) (node (node (node (node (lf 286731) (lf 1085498367919390896) (lf 8191210142822503530532) (lf 286731)) (node (lf 52228882882575) (lf 3482023) (lf 52228882882575) (lf 52228882882575)) (node (lf 1116994424628740248) (lf 113262180548666) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 12544200349672429731908) (lf 7010591488410552565774) (lf 12544200349672429731908) (lf 12544200349672429731908))) (node (node (lf 1138699) (lf 140203706269886) (lf 8117540271112959230008) (lf 1138699)) (node (lf 8412490009117514285188) (lf 113258757996608) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1144019321196298398) (lf 9371927887421373104206) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 122610379350219) (lf 7010609506107596963860) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 1812111379) (lf 3326241) (lf 1812111379) (lf 1812111379)) (node (lf 90673421238057828838834188) (lf 1144052852273938439) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8486466157489704943750) (lf 846773493613166640) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13134568226422340206628) (lf 7674692293861860409366) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 50029859659787) (lf 3440973) (lf 50029859659787) (lf 50029859659787)) (node (lf 3557187619) (lf 119858310889516) (lf 3557187619) (lf 3557187619)) (node (lf 8707854109071898132620) (lf 8191210129628363997196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811083) (lf 8560027928508030550048) (lf 811083) (lf 811083)))) (node (node (node (lf 1597587) (lf 2072757) (lf 7674674293757002055728) (lf 1597587)) (node (lf 122606218076311) (lf 3416479) (lf 122606218076311) (lf 122606218076311)) (node (lf 105016045559963) (lf 13690830912) (lf 105016045559963) (lf 105016045559963)) (node (lf 65427317923927) (lf 8560181040999756775438) (lf 65427317923927) (lf 65427317923927))) (node (node (lf 42334217707533) (lf 3260675) (lf 8117540273311982485564) (lf 42334217707533)) (node (lf 127005875298467) (lf 13691297868) (lf 127005875298467) (lf 127005875298467)) (node (lf 4362543153) (lf 139652204838996) (lf 4362543153) (lf 4362543153)) (node (lf 1567320846287667276) (lf 8560289130689348747284) (lf 1567320846287667276) (lf 1567320846287667276))) (node (node (lf 117110136283283) (lf 3440941) (lf 117110136283283) (lf 117110136283283)) (node (lf 130304812884109) (lf 10603724830) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027399365) (lf 972881979761164350) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563847118798918) (lf 8117540252421261557782) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 120407194820755) (lf 3408215) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973625493) (lf 1144013269854847028) (lf 101716973625493) (lf 101716973625493)) (node (lf 131405666967751) (lf 7231790287708884205582) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389501029) (lf 7674674284960909033504) (lf 8389501029) (lf 8389501029)))) (node (node (node (lf 1171591) (lf 66528440295513) (lf 7674728336952530599984) (lf 1171591)) (node (lf 10625612834976808763408) (lf 1080950781048127518) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 68723839311925) (lf 16912449600) (lf 68723839311925) (lf 68723839311925)) (node (lf 999917878962077846) (lf 8559964871516177481748) (lf 999917878962077846) (lf 999917878962077846))) (node (node (lf 81605370651179753903570950) (lf 3260685) (lf 8560181070686570725444) (lf 81605370651179753903570950)) (node (lf 12416524455) (lf 1135023663390621780) (lf 12416524455) (lf 12416524455)) (node (lf 55531042054213) (lf 126459138850916) (lf 55531042054213) (lf 55531042054213)) (node (lf 69825364451359) (lf 7231844335302459260950) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 100615985488019) (lf 3473719) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819194023) (lf 9371909846634584522782) (lf 12819194023) (lf 12819194023)) (node (lf 13893198019) (lf 8559955859918876213260) (lf 13893198019) (lf 13893198019)) (node (lf 66528037642343) (lf 7969732114849716273178) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14832378005) (lf 3539291) (lf 14832378005) (lf 14832378005)) (node (lf 93696104730989123407855654) (lf 7896044233139708969014) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62127843434573) (lf 8191029986742780477454) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211023) (lf 8191237162221244547104) (lf 7584211023) (lf 7584211023)))) (node (node (node (lf 79791760605869320014184452) (lf 2072701) (lf 7674692312553558081592) (lf 79791760605869320014184452)) (node (lf 11476983971) (lf 12214902838) (lf 11476983971) (lf 11476983971)) (node (lf 69823350956087) (lf 125358016593996) (lf 69823350956087) (lf 69823350956087)) (node (lf 136903762026649) (lf 7674584206371291693076) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 5436088337) (lf 3162391) (lf 5436088337) (lf 5436088337)) (node (lf 12550774955) (lf 16912523388) (lf 12550774955) (lf 12550774955)) (node (lf 1630279) (lf 846753702403866636) (lf 1630279) (lf 1630279)) (node (lf 140202699514015) (lf 6789194535126662774806) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 5972893717) (lf 3547567) (lf 5972893717) (lf 5972893717)) (node (lf 62125695672337) (lf 837764092986343468) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912724082829) (lf 7231916387398939181068) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835915945) (lf 8117450182627737239578) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 18144022454287) (lf 3359079) (lf 18144022454287) (lf 18144022454287)) (node (lf 35737953558569) (lf 9298122883533751631926) (lf 35737953558569) (lf 35737953558569)) (node (lf 1080978823225868432) (lf 6936696425724523053070) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7584210993) (lf 7674638258362913259556) (lf 7584210993) (lf 7584210993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 974931) (lf 8560081975002093977638) (lf 77978150488493595035746308)) (node (lf 88521357615255) (lf 3473779) (lf 88521357615255) (lf 88521357615255)) (node (lf 1531963) (lf 8486466146488078221370) (lf 1531963) (lf 1531963)) (node (lf 121510599237781) (lf 7674692289463813898254) (lf 121510599237781) (lf 121510599237781))) (node (node (lf 1812062219) (lf 8523817073) (lf 7674701321951836094524) (lf 1812062219)) (node (lf 1368103) (lf 119855827861568) (lf 1368103) (lf 1368103)) (node (lf 35738356228129) (lf 138552290541646) (lf 35738356228129) (lf 35738356228129)) (node (lf 122060556427466) (lf 7969840197942238478356) (lf 122060556427466) (lf 122060556427466))) (node (node (lf 10403111059) (lf 3195173) (lf 10403111059) (lf 10403111059)) (node (lf 103915460059301) (lf 6862999530218191224862) (lf 103915460059301) (lf 103915460059301)) (node (lf 5973286983) (lf 972878682836893752) (lf 5973286983) (lf 5973286983)) (node (lf 130307766132901) (lf 8560136009401529499670) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10404224882845061103626) (lf 3440975) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 33538661834773) (lf 136350985551916) (lf 33538661834773) (lf 33538661834773)) (node (lf 52232238784583) (lf 8560181039900245147660) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958125) (lf 6789194540624220913696) (lf 1958125) (lf 1958125)))) (node (node (node (lf 106501) (lf 8523817079) (lf 7010609521500759752752) (lf 106501)) (node (lf 105014031999119) (lf 3539325) (lf 105014031999119) (lf 105014031999119)) (node (lf 104466222637210) (lf 1135020364117164096) (lf 104466222637210) (lf 104466222637210)) (node (lf 65427317907527) (lf 8560226076996030562318) (lf 65427317907527) (lf 65427317907527))) (node (node (lf 9887797121270128132100) (lf 3514795) (lf 8560280145480326545468) (lf 9887797121270128132100)) (node (lf 2751782949) (lf 1144026464598868044) (lf 2751782949) (lf 2751782949)) (node (lf 1597507) (lf 131955757547606) (lf 1597507) (lf 1597507)) (node (lf 14832853197) (lf 6936669408524805292054) (lf 14832853197) (lf 14832853197))) (node (node (lf 30238650343447) (lf 3244337) (lf 30238650343447) (lf 30238650343447)) (node (lf 8707709976289488486540) (lf 9371864810638310735902) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638077641) (lf 999920070199853148) (lf 15638077641) (lf 15638077641)) (node (lf 131407277777095) (lf 6493974574551758274586) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10805797013) (lf 3539287) (lf 10805797013) (lf 10805797013)) (node (lf 846777897163456660) (lf 116560312827956) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 122609439695047) (lf 8191020979543525720078) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389500973) (lf 7010609512704666730528) (lf 8389500973) (lf 8389500973)))) (node (node (node (lf 204807) (lf 8120901689) (lf 7674737344151785357360) (lf 204807)) (node (lf 10625612834976808763408) (lf 954857687928700972) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12685107373) (lf 1135033558256894016) (lf 12685107373) (lf 12685107373)) (node (lf 66526426882133) (lf 7674539170375017906196) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 10671497359) (lf 3211535) (lf 8560289157077627813956) (lf 10671497359)) (node (lf 15637749925) (lf 1117010363385823237) (lf 15637749925) (lf 15637749925)) (node (lf 97926681115941660810297348) (lf 139653278580836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69825364353055) (lf 8117288050842128351254) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 6715326495144419672198) (lf 3227961) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040386703) (lf 125354929586206) (lf 16040386703) (lf 16040386703)) (node (lf 14698504331) (lf 8559964867118130970636) (lf 14698504331) (lf 14698504331)) (node (lf 66527500738601) (lf 7305703371390492999706) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 12684796045) (lf 3342685) (lf 12684796045) (lf 12684796045)) (node (lf 105015777091735) (lf 963870381587300406) (lf 105015777091735) (lf 105015777091735)) (node (lf 12396716465226540187664) (lf 6789095451536813932558) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175194343) (lf 8560181050895361425440) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 1646727) (lf 14020088513050138345532) (lf 7305766438277950718008) (lf 1646727)) (node (lf 55528894275619) (lf 1144014369366392839) (lf 55528894275619) (lf 55528894275619)) (node (lf 69823216705567) (lf 138552156323916) (lf 69823216705567) (lf 69823216705567)) (node (lf 9150562459341049888920) (lf 6936768486617095995412) (lf 9150562459341049888920) (lf 9150562459341049888920))) (node (node (lf 10805715087) (lf 3293463) (lf 10805715087) (lf 10805715087)) (node (lf 1400971) (lf 17046683655) (lf 1400971) (lf 1400971)) (node (lf 98531217785703672605851654) (lf 846758100450377748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144036915530023070) (lf 7674638250666331865110) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 10268893333) (lf 3195205) (lf 10268893333) (lf 10268893333)) (node (lf 11216124835161333628944) (lf 11543248940) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 130306155323589) (lf 8117360102938608271372) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803273) (lf 7969930273233320935450) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 34636831121431) (lf 3178857) (lf 34636831121431) (lf 34636831121431)) (node (lf 66524279119897) (lf 136351656640566) (lf 66524279119897) (lf 66524279119897)) (node (lf 5704933395) (lf 7674566188674247294990) (lf 5704933395) (lf 5704933395)) (node (lf 62129454063665) (lf 7010591500505180471332) (lf 62129454063665) (lf 62129454063665))))) (node (node (node (node (lf 1597573) (lf 679987) (lf 7010609516003201613862) (lf 1597573)) (node (lf 88521357582479) (lf 3309943) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638576115739) (lf 125356808634426) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832804037) (lf 8191210130727875624974) (lf 14832804037) (lf 14832804037))) (node (node (lf 13624254603) (lf 8389599297) (lf 7969876248729490063420) (lf 13624254603)) (node (lf 88859811120682653817520134) (lf 1105984) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592289) (lf 9150548947436481200212) (lf 4362592289) (lf 4362592289)) (node (lf 122060489179290) (lf 8560172037099036901396) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 46732801155093) (lf 3326245) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318390243469) (lf 9150395795362336374814) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047028805) (lf 855787289937690684) (lf 7047028805) (lf 7047028805)) (node (lf 15906676901) (lf 7674728322658879438870) (lf 15906676901) (lf 15906676901))) (node (node (lf 10671579283) (lf 3211601) (lf 10671579283) (lf 10671579283)) (node (lf 31339638464533) (lf 100067638165556) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232104501263) (lf 8560262104693537964044) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958059) (lf 7305703374689027883040) (lf 1958059) (lf 1958059)))) (node (node (node (lf 1155205) (lf 8523800679) (lf 7969840213335401267248) (lf 1155205)) (node (lf 8191075032088930599054) (lf 3441023) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548349) (lf 1035945568885194816) (lf 1548349) (lf 1548349)) (node (lf 103367511432038389123694614) (lf 8560289127390813863950) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 11611021453) (lf 3211529) (lf 8560181067388035842110) (lf 11611021453)) (node (lf 3288670245) (lf 13825531982) (lf 3288670245) (lf 3288670245)) (node (lf 13624713411) (lf 9298194958719975735382) (lf 13624713411) (lf 13624713411)) (node (lf 16980353229) (lf 7674539171474529533974) (lf 16980353229) (lf 16980353229))) (node (node (lf 84023517546404981246148614) (lf 3391797) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819243179) (lf 9371873817837565493278) (lf 12819243179) (lf 12819243179)) (node (lf 6107537483) (lf 6936615359831718608908) (lf 6107537483) (lf 6107537483)) (node (lf 130857454854310) (lf 7231844337501482516506) (lf 130857454854310) (lf 130857454854310))) (node (node (lf 10403094669) (lf 3277145) (lf 10403094669) (lf 10403094669)) (node (lf 34638441930775) (lf 125356405981236) (lf 34638441930775) (lf 34638441930775)) (node (lf 131406606491791) (lf 6493929531958414721038) (lf 131406606491791) (lf 131406606491791)) (node (lf 16175177933) (lf 8191201133424225517600) (lf 16175177933) (lf 16175177933)))) (node (node (node (lf 335877) (lf 16712016057) (lf 8191291214212866113584) (lf 335877)) (node (lf 88521290481808) (lf 819754097153851444) (lf 88521290481808) (lf 88521290481808)) (node (lf 16980091061) (lf 116561923440716) (lf 16980091061) (lf 16980091061)) (node (lf 103972048106303450790821912) (lf 6789122476433113088020) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 1140973581) (lf 3326223) (lf 8191327260602071187536) (lf 1140973581)) (node (lf 8560118009301034123428) (lf 1144034161180262490) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 125908377182403) (lf 139653412798566) (lf 125908377182403) (lf 125908377182403)) (node (lf 140202699612375) (lf 6789140491931134230550) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 7896026205551422750854) (lf 3359035) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1071953479747289230) (lf 138549069316126) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 44535388872717) (lf 7674566187574735667212) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205487591464) (lf 8560081968405024210970) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 846764701211852940) (lf 3318163) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 104465954168982) (lf 1116992771199598646) (lf 104465954168982) (lf 104465954168982)) (node (lf 132505178595473) (lf 7305604285601620901902) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114718439) (lf 8560226086891635212320) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1646725) (lf 2089087) (lf 7674728341350577111096) (lf 1646725)) (node (lf 88255274378863047984037892) (lf 954865384510095418) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551866551) (lf 9372062994310682837068) (lf 140200551866551) (lf 140200551866551)) (node (lf 52233044189211) (lf 8191147083631627206676) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 11879456909) (lf 3244315) (lf 11879456909) (lf 11879456909)) (node (lf 26941055131661) (lf 1117018060839911524) (lf 26941055131661) (lf 26941055131661)) (node (lf 118211393151171) (lf 828747000475746330) (lf 118211393151171) (lf 118211393151171)) (node (lf 843875) (lf 6936804516513626652694) (lf 843875) (lf 843875))) (node (node (lf 10805780629) (lf 3342661) (lf 10805780629) (lf 10805780629)) (node (lf 16174686381) (lf 1144008871808335916) (lf 16174686381) (lf 16174686381)) (node (lf 130306155323533) (lf 7674674273965792755724) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052579047833768) (lf 8191345245313766752282) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 52231030448159) (lf 3309929) (lf 52231030448159) (lf 52231030448159)) (node (lf 94300641436780481776779288) (lf 927843783054721082) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1744981) (lf 8560009904213916385294) (lf 1744981) (lf 1744981)) (node (lf 132507191877809) (lf 8117396144929766834212) (lf 132507191877809) (lf 132507191877809)))))))
set_option maxRecDepth 524288 in
private def p43440 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfc021837f05d60cd2936c30b24d7279c512892ea4d30e2c1f483cea4cf1e7c407510ba216208291cd23900dd499603792390171498e3ec8888a4c31f5c39f525f8dda46ba4f9c9f3144a265a92eca0f13d123560238a2711aa033a92dc48717f5034602380d081a7011c06952599216095a92bc5d704ae268c506890a91832874460806ea4ab2694128896b121d47fe2eb91ff00dd494e4f38a25146149460bd808ca49f2cbc926c89516c1492e4dc88ef944e23ba906c1852419284e5178a13104149265d18b6f08922d925d1c44b08a62e8a923c251242b4854479524581da0962921c03d0c1648ec09192419376239651488e4a47f32bc44a8c3aa47b1344617513199961a9c63c48cb919644c41bc523b8a3a198a91cd211117d48de4848258a46b328c3548c68a4671a9c3528c5ea463043409e4c89991232643628cbc99131b1c3658c88a45f332c64686d1196148b66288c450d8e30f2915c06f1182287449b8376a45331143528c3aa44f332463b86a3195948960be8156a4470ddc1ff8957126d48866758cc90d8e32ea0cec19d1195487e8ad835c97430e341c88ba0929b28944a64a15944a2854410493f945e24fa4deca1d13794876482921b944e235290cc251242f26f490aca1d121145fe41f87d10b8e171436184ef110645fc3975213921209424cfc99f242328a4465520f830e4836081808ca417225457c5209820a0232903c04911e204f249dc4b306f224ec12c89df121948162598256a3fb47f466b520392c2252a900c663118701bc46189bea3ff230450e89a09233287448c51fd912a311a8fdc0fb011947e60c4808c939b210436385f90d0e27344f189671486109c3c68882a3ef0b942258426a3eb0dfc8f9c7dd06c147c621391e70d1947be1f283dd022e05ec0ac51ed834247ae22b90f6a3131f9c8c451e990d60e440c891010d0e479e4b4896f139d47963ef8888a39b21248e651e38206097a4d8ca25136128163e785cf0f2a28142d051e1820e02328efc96f12d127d650789f4a2db21b423a916ca3bb21b41c884730845476e282873ca3b3441451551d790da119c8b6511790da11a40c891d1084a1e4c88b51d5820e17bc8e9c08b0711474623490eca39f03e406d51cd82720f4a8e5c4f30e5d472616c8414a38f176c2e251c58a6602328e1c54b0d621a728e0d1b9087546fe1288197120a23ee51388faa37b242c8ddc8c300dd46e63d0869ca36f24244abca1d12ad28165028a2f1329256e4ef895aa36b17e431e51b38e761df245dc8bb125946c63df8808941328243ca51af8fb2221a8d6c7c10aa2463a516c7dd06b922d645a8a2ca3570bd43d151a98906469e3f3888ea34b03642e351a18f9646828d1c2ef08ae46860618336938b28ec4e2519f8a0a43aa8cec45b23371f1c35f887ca3331f644465197822e057a33ac47d086d19c633880890ce94656242888aa32706cc8be519182aa0f928c7c7db0f4546362a9854f0065462e282874506aa172a39ac6ff0e6945ee2a3917aa313120c444518789122222501c8bb14061e5245bc8b7139946160618338a30728bc4e351818a9a152401945eb8bd6271a8bfd171147d45f6370869e9323283c4c8517b8f96450a8bcc5f30d461a128bbc7c30f4545d606c82f509020d828b9c15507bd45c651289f2881f103c3ca49b393ea283c4d9516f8f2a272c5078a08a2db0e44211516b8dc2055432845678d0a159c4e28a3b131945a63fc87f320d1459e4e28a3b145545963f182b2a2c7044c0995161892a0fea8afc3ff00de2564461ca0d1185457625e8508a2b7010c165826b052145661eb840aa2af23940ceca29120d066e0ce800d03354556073824ea2a71fe42eb515180820604046512f8e7614b4897514f84d60a3c419828ca29b09ac147514b876e20a441982d70ef9452602a84c10a8e141a8a3c5a90bcd3f1e7e38fd70a263f427e3c5190a3e3f1a2dbc5b70982141a8a2c5270a5216228a1c2ef0f4545060c48539227144fe3f0913d8a8e1e8a89dc03f065a15fc062512f80a644ba89cc053059e023289bc7e7091d44d617587cb2267152c3d15131945224d2897c2b30062142a896c5290b5a17b2895c0550a5a02327efc7f50ff23f7a894c3230711449e1d8840d104a0a42892c4131052102a891c935122f28a448b511f8596447a890c18504bd447e029826b0565007602982cf05660074046511d8022001c000806f09ea22f44c0ca271301446e4338689138a22ec5158876a233219c4af8967117622dc51589cd0d121e1443b5117903e1a2a88ac2ef0672071c21d511390d2210c23c8882a22314dc046510fa21e21dc51588bb12be284421187911041443e3c18787221b2084211910b942a28944b15109810219ca0d8c7e90b9506be0d781b10065441e879869f0aaa1422882ca3b12bd17ae45a8a3c8bcb179404285eaa12b42546c3855f212d43e637e87b321f1440e4e285f309a222ec4d3860e861b0d9c186496d8a961a7245cc8b912d944060c8842aa1ff1b742a88696a1fb1b7487950fb947a25865178960a1f309ec38850f785de10e287ac8d5144e2672879c5510d3d103e5178a04881b103c043840ca1e321ac2f986a50d0943be25e8527104a209c27450ed90d606442134a39947628e2875c7e305621d12874c4c10a1d439e04080870711) (q (ReplayFast.packedGroup 6 0x19ea96ec2ef08754b6e16e877ea5b3115421d52d785b2102a96ac92905354b4e15e88c0a5a30bd421a52cf88ee25a451752cd871a1092965c74b230b1ec48c251cb8d46472c4fe52c9947a460c4fe5167a2ce21da963c7b710ed4b1645588d6a58704fc47788b2a57702848e752b18142036a93ec7e7110d499638692318c1e48364d689eaa3ff17e4353853f0d0947de1698294a3e30b6c3bd51ef8be647a62a08684a397183c4d489c8a317045c0ab518589a21c328bfc7af10ed45e6392883305a61e8c188828ca2c30b6c3bf51598fca221a2e1c79d0b85454e25e850aa29f22a445949fd8a7e27f2894c86922fd449e3f0918aa21f01348ff5107806e4992880c86d23e1281629e8a048acf21ac2b34ecf90ce443a5d1c2e52575291e1be92b0947711cc8f44a299d9e47ba4e6c86d1399289e021914e944b21148e54a1f858a458250ec52122a5286e16a9126943301548834a1790da4402398c6ff0e6128462288ba2941f01249184a0d85b24832505c86924f9282643691f6940f05ec8ac4a018f9646124fec86b22f127ee07f91288e671bfc399442790da109a386c6fd0e19048601c81208e5f1bfc397427f807609fa140c03b050109f601d827c89b300f426c44d5807a1352269c03d09a5135e01e84d6816b00dc05a40b7806e02da058c037016102ce01b80b2817300dc05c413f809204fa09ec0490279050e0248142828301240a0413b809204ea092c0390249033602380cc819f011c06740d5808e035214ec04b05390a7e025829e8537012c14d42a380960a8a093c039024d136e01e84da850700ec14142a180960a82091c039024513de02684f689f3013427c44f5809a13d227ec04d09f913ee02684fa922328ec48848c79476231a462ca3b118927be51d89ee929328ec4a448af941a22ba4bdca0d12f5249e50689269237283448d48cf941a233a4f1ca0d13f924e6506893891b7283446d49a3941a268a4c3ca0d130d22b650e88ac930b28744fd4979943a25e2492ca1d124923ce50e88f291cf2874473496f943a26124a8c96f12a1251e4b78946920725bc48144bb93c612ea4dac9e3136926b64f189ac9327278c4c949e7941e2822134ca2504d125065128940935328944d449e1944a279a4b5c96b13c1275e4b589d692ff25ac4bf49df92d628024e1c96b138526964b589a4931725ac4c5484b93be212a4ffc9df13fd24a64ef8928923b277c48e49d993be291a455ca291155274651489d092ef28a44bb48fd945223f2454ca27115125ce51389d89243289c490484b943e212a410ca1b104125c650c88209227285c4104911942220823caca0b0f2923865038794897725cc25d48c792e212ea134c91304d12316488826881e72384079406f918e01ba45fc8c500dd22f645f806e916722f403740179166005a457c8af002d22c64588016915b22b400b48ab9156005a960c4d10f6215a40558339257f09cc388496992d225bc5228882945f1b3c23b8191084a207c43484270f2620643c68883138f28f451789c70d19108e4368422885721b4215442590da1092214c86d085121de4338876910721a4441468990d61a22346c86b0d191a1643586848d0f21ac343468b90d61a2a387c6fd0e1d1c4637e87108983015426052af80aa4aba956c04f255948960289224a39f013c8e7529f8bb64a7a94cc7bf2531468e3e591a2a3eb0bac8fa516580a645928b1c04122c5457602a915ca2eb1fa48ba519780a2465a2dbc0550b6d4536165914ca25f0b44897513b820244ea159c0530565142e02a850a8a1f0154287450980aa1422283c0550a0d143602a850ca1d30154874428f80860a3a95ec6b512d90566028815882b701440ad415f80a2057a0aec05102b9036e02780da818b00fc0624133808204ca0abc05102ad0a36021828c852b010c14a429180860a42149c0430525139e02284e689cb011427244eb808a13aa274c04509d113b602284eca567013c9594ccd90ce3332937c7c124dd43be02290eea577112c95cc191223243b2454c8a9002d47fe28a91fe814b02943d152b780de048447288bea48705bc92152b5a02a40ac1e18ef0a4eb49d47d484af1f3149d625884b320553fee0f481e3013603127f4c3e924ea09ec7fd872d1fd11cc63e88730a56703ec2d592aca5630bac07d810106be447c19a52af8b4e13062608508a55b029406d52ab85624a22954c7b304f60c2a953ccc90d9e2d7a666c86b10d23332952c7db0ed2476a94ec08d2256013c2e44407880e4a72951c407029a0f82950c18908154a7e3ed85470b8d4a76202808c9d53315c2798c409d473e34735839f1f6536de7548db70b323a8a79fce1f2182166485e4ecf80a2014c1f24df39be63b3c1008f3ea5373d1c76b82011bf54a663ed85db101d4a5e3ed85df101d4a562b6914692bf05b48af48bb9176257a949c7af0dfa219c4f2893d14561c441d3860d10ed4a464a18931941e24c2947c54121e14a3603d807904bd4a2e7648ded04023ce2944c76924c14a0e9418aeea50f0c4c3d15285846a06d2941c89515354a063b487d7101549fe23f9262a4fb17e436386869333283c4cc527b808200fc00d801903d2077c93cc691036949d613d9274a4ef0e341d152758f661bf4226838b07d21c3c939c3a313d327a45078942a4e30b9422191d6a4df) (ReplayFast.packedGroup 6 0x520607280b3119a25bc2cc84f4a8ff0bcc156947d8fc60d72a3dc02d043e05e41558156a8f305f43228158a8ef182c08681248b271d143bd45878b261e642c545738b0e15cc3d1525581de49542e9547585f210eaa39c12128e30feca37c95b11d551b628984b9024650b4269546b8e5a0a72a34c0ef1212268412885d303d616549df5467800e02caa32c17b059e0f6420854638e5a0a7427d898b125544f627484e50f8644f2a30c67b010e1d143bf545f806e03ac459545d8a6616ac3d1945b8e2a15dc273545981ce00dc024810d28af4f9445e54558f361e842c75453830a03dc8e254518a6e17bca27c8010ff61e8aa26c3af0265512e13c84d6a893262c47c45c98c1612e426945c38b861722a23d40f122951160438678a887041c2f75441810219e2a1fc57d0bdd50f608085eca87750742f754398276004c14d5437a85a048aa1ac52d0a1950ce3f3888d891a2232a18c7970f3a163aa17c7cb26c950b64bf88eca857061c33c54298116020c2f654278e921352a12c8630efd508e28c88c0a8431f8c158873ea83f1e643d08332a83b15bc2bf87a2a8370b0401d804902ce46eaa0cc16f021a18cc09f54178cf250564138672a813058c086820f02465024067541393ea244aa08c5110ce5503e490829ca81b03d465f540b84124e9c091940991ce2362a03c71d09d150160868122876b0b5c01683b528071c6c14854018e3a1e029ffc06b00ce01b413e891d11d623449fec12127f7003405853f180d6019c007801327e14fe69e9827ca7ef218c33d53f58c4e19ca9f9c4af08014fc6058939da73a048a9f7c10f02454fb62d686470a0d4fae28487630bd94fa650793e791e24f964728122a7c719fc9e253e18a121d8c2f453df801a02ca9eec06b00da0a049edd3d3024d4f6614093d7853e4f564908914a7a7247447553d18786098c14f53cf8ce21dc42f753c181224f029e6d21111ad4f2e4488c4ea79302042f3512380ce01b4141912306f14f1e04880d0a783033c9e088d6a78b04440cc813d11e623fa9e1c7190c3213a29e0d21101654efe04c80f501b54ef62a886e50d3d4eee1c583e907454ee60819120a76f07d40b293a702222364479813ca76b098c140829f0e0a1c9c3be51c5808a47129d9c71d09d932fe04c80c4987f329c3528cc2982f30fc60b8445197d4ec65b88451184d4ebe41e883b17dd4eb642483911d9d4eae088813aa75306041d58414a74f025c06753a585720a829d1c3b908254e863048122a7370f5c0ae5391917e27fc3b051538a4e454a924c26304f92d8e18f828e942349245088445089e2d8a604c045007e163221bc43718121ae49c7cce326fb4df4672538b871e09d41d3537d912a312a9bcc17902b94d2e1578744a68f23944784437886e1ae46044b8388da4e2a21bcc090d6e1acc36f869119c64d2c5fa86a110ce120c8f291eb26a610dc5c1843f10ee28c465b8ca919b22f042f8934698133024662535585ea4d529a7c5f10c794d2623f937926f53026350934f27221af435f8c0927224d249a78c4b271e312c9be934f27224e6c625539f8f624d6a9cec8cf11d14e6e4e791df184620bc5e09399871a1104212537d88da4df29cbc47b272b0bd421e53938a7e15a29c8d189269e312c9c7cce51132208c670538d9782334413d8b94a71704e4424938287cb0ac41f2532b83224caa9c4c99f01694e1e08b8158a70b2254672534f98964d649a7538387d24e061c583d0a6b32254671534f99ca312c9ac9349269d4dfe09c83d0a69f1a849a7937da30e2fd29a7c46d18464d3c671532b888a11a4995537b88fe22229bcc79f08794d3e222934e981332a42f989fd18121a1a8edc7e123b54dde13d870ea6eb0e2c50a53738f2610aa9b8c6fd14294dbe40c8882a30f1f9c8c3536d907228529b5c78710ed4da61758336a6cf0bac1b0536585d61e8a9b1c0e701714d860c8842898130644604535f84f60e8a9a5c47f269622225c1c7b517054d762f98686a6b713443885359a31233929abc45526094d5622a8434a6a7115421b53518fbe1d1299dc39108e64cea49bc93712ae10029a7c39126554bfe3f092fea69b1e3c34253398f6e4ce29a5c79f087a072421a53498322308a9a3c38b266d4d163ea9112a6871ed443b463d8272195c31e53418f6a459a99fc13909e618fa99ec17702ad4cee4e788b723be290c50b878d22252e0e3db8b82a673114c43b53378dfe211c50a533599c2224467251dd85ca112c8ee51bda37a093a999c8c111b147361c891cca6634bb431e51b5827246d2997c7a1066d4cb61c88424a6574464212532982fa0572993c94710414c962a386f2a6471f9c4445321810a139a98fc08504bd4c76418852709cd4c6e31293199062139a98bc7930d194c560c28412a627115c96e432b86561e8a988c17902ad4c3e040867aa61b152c97d530b88860b9421353098fd21e8a983c54b0d6e1a72982c2f508754c0e1778434a6030a1419952ff8a0a170297ec7df110d4bee3e580c30b1d4be626887b11396497438652f58eca4bd297bc1ad23814bd63f1873ca5e712f428352f189a2183c2b292ef932226aa976c9b512e14bae2fc865723954ba63ef852b0a721cf2973c4d312fe01ba972c86908ee0e344418a1314794b8e45b8970a39713448e552e1822e05ec0ab52df8312))) (q (ReplayFast.packedGroup 6 0x3e64afa90432bf6037407380ef01c235b481e8e030132579c0f195ed04623bc45a580db0c7216c481d55e7809e14d401f90432082060c0df95e70cf202347a986991de219fc6588639207616c42f6850d054e4a22afdcf992bbe17fc30e8f991cee078caa795ef02163bc40be822d02b157d67cc95df2be9541e07380e11ada541c70155f59f3257ec81e85352bea037407380e11ada380c2d993bf0bce17b4119823d2386498c37855f5abf640f429a90411f3217fc12895f5120a241c48481830c36486c4bb89d112ae19e481c95fd0ab6158c6b681bf29ee3d4c2ca85b3274e380aafec5ff0d5619f4afe84d32be612e42d6903aabfb213429a806d0a3e144c822903b10c616b4286902b24ea1bcc37891e50e760ffc11d92b4abf741047cc85ff01de0944483890b12ee268cafa861b20721574afcc51b2be657de2ca85d2abeb3e6473b81e32bde56c477855f389a612dc25c903b2be314ac28355ef821a553aaf6c22b2b3d57ae2ca85b1207612e4af4c63909e9579e089823702b1579616b912aabc71c9c14e55e1920e2394482921b024656cc085800d021a3d4c77881590456033470155db83d607cc0fc95daabbf05acaeec61d1ced576e778959f1ea5576616e8414abaf14d433c5423809a508aaeac01b00460232ae9c01900420232ae8c5150b2e174aad8c22f2b614ff690893fcab9f51bc09355cd8ac602caae5c535020a179a4f8c4bf09cd1cd650989f10e69572629a85ad0c82141aae3c5830c261392ae2c04d09724b9aae1c2eb21cd5706036830527e209fc48c891b119a23a4058800d024556fe16e877cab7b0ecc09955bb83f2543aadcc7e10e7d56de08085792b5a00ac25f95b5818a0c64a2855b382d64fba04fc09d013e1e8aad8c6432b3d56be29a817d0c8619ca004c03904b2241c48488e51182002409155ad8e3a139aad5c59d03fa033aa03c533280d402e165900aab53166406755a78106022c062802b09c9569610093a6a8af00e4a2b55a3807205bc2909456ab4312e439684f6816b02442af80b4aa071f04a81559f82fa4e1aacec03f01fa02329c4c51b01ca157c04893890ba9566e08385ef0bda0e242a385af285d32fe2bf8cbeab3316acacbc5b50f455656088856301264f140cc80631202233c05955938a2612e427a84d32b2325dc4c1558f8fca223aac6c5470fd2170291ac6e922b1489eac69235244d56369199226ab171b9434b558990561b02ac3c341069a1e8aac2c10f0c1a51b2ac1c22f270d5606319813c8adf04042b7809f018955fe087839f024155f618280b4aaf7020404485ed0f7e179aa9cc2bb2a7150062999400a42f094490b865aaaf31c6c8ad557782fa190c0ac55758096146439688bf12520a7aab9c031005a13a40448132aae3021404184e900620a42ab7c165022207b4923813aaadb043c0b786092ad7048cab4d2410cb5559e2dc92acaacb045c91255638582125c1df83faaac316f42835109810a4422aafc187263e50aaaaec5510d39556e15b8263050155662de92b0a7d3058c086820527d1555e4c391bb000a13d2aaad2e30d15554e2f685e72aa31efc2c8554f84a2455c091554d8a4e16f49795111820e4442aa5c03d0a3a46eaaa4c52f0aea18842725547812e0332aa2cc470e9231229dbc0e1276d5506aa08c00aa872fec2338c28aa8311d42358bdaaa7f260427b553d82c654ee086813aaa730ef41fd553787b20acaa9ac8e9024554ce021803f067154c6073952f812602c2a96c1830c2e19ea9fec8e527f954ae07380932a3554a60879242aa4f279c4b284289187230c91d55258106020420a55238112022c20a5521827a492c32d551fa4360332a8ec0e7012607b4a8dc0b12a3306741285517920a23bc09d551587e22e7aa89c74b0e9e3342a88d1051279543e0b2813caa1b25ec47a550b83121052a84c7930d1549963d884d124c9541e11e95058b664efaa81c387101d54064ff88bea9ff14bc27354fd870a0b7440554fb8a5e13a2a7cc52f020215e42f7543f820250faa7bc1010bcd53d63bb8808a9e71c2c1d154f186fe202aa77c9cf23be1092a76c537100e53ae08385eca9d306ac0d38032a9cf1f94377888ea36714b48d954e59186196aa71c987137d53860be864502b5537e0be86450a5619da8d9c2d12365537625e84e8a9b725ec4df54d98e4613a2a6bc90729ab239409054d39212095aa68c2cf0565458e0bb9162a01709ac14642f985f210d26c6cd8d20160c1482154cf835a1adc8e054cd900a1ffc3d154cb89a252aaa64c5470bb64bfaa63c54b0d2d53160168290a9871f5c3b48808a68347fc3539340902709ec993481190261e5c4084a258dfe2892a60c20d1bdd52fe0bc8158a97b1fcc2d054bb82f6057291bc5050c91464e46092368367464c0d987a1087952e6262870ca96f0db4185527787ea49daa5ac5650b9a2022a59c8530c1d52c64f38912a64f4eec1c59326a95f49744e554ada95215a2a55c70d0aca52a64c989eaa94f0b5c14a54a58a6613b2a51c38b1221528629984e6a93f06449cc549d85ca108aa4dc711098a1642145c28b0f8a0ccaa4cc187292f041412f549588060f7aa49c1ad260d52460ac848b02b5523e5c58b8f0d4a2e62a46c5ed0ed21432a45c1490c9552261cf827ca90f151c3f4942ea90b13d4a41c98b11bd) (q (ReplayFast.packedGroup 6 0xec47f6562f82f60ad48925567aace380ab16c2c305923fb41d8902aac57036c7015629805a0ec4a0155f5856640521fcc16f005e588c085812311ca241c47689c300da019412c865b2a9e198c313962707f2380c8159561207618cc778811702f657d47a9562783ea07bc77881171ea5588e2ff860b09ca40e247fc4bd0a4e139230ac18711fe3bc411186430c2a442412f48ffa072061cb118e7711fe18340b1810d2c3e14d4295903d2c0e40eab11c1cb1ada06dc7a980932c46380c0c39626ac47037c066561f8c2a19ca47fd61f11fe233408681630236189c50788f111ca048c304860d207e40e40c396231c06589e07b822704bd588e320903b2c36588c7a981b91ada037c05995a9019e156c81e96258b2a572ab11d61b0c8240ec29886a1031606640f386a301fa588c072903d0af22ccc37595caac4756a4067903d0b2a58862bc85e6ac3f04340b188e711e6048c09e85ff0c121834313903f2072061cb0ec5310ce5586e04880971ada585e0dc8f52ac2303f46b680f71c060244082903d036e57747a988c90222080447d8198abbb073cb0b9040ab2703ac2af80b28cdb19b43138615207e18cc77881790c5a410c1118159022639dc0b7810b0bfe048c47689c30a2a20d4331882710ae214c81595d9208919b62ff95dd207e19b430a8ef10c86410c2cb95932c224102aeec5150bfe5774b0d9041039e06f473b8f532ad24fbaaeec1692bba3bc2b0dc65b1376484447296171cee55b40918f53001a06e46b680eb2c3315840595617839606dc6b68f5301d61584b0ac0930165577628a85ff00c6577481f816f1cee072c0db81cf1ada3d4c8208561012602cc46688d3137a26944eb86590bb2227435755dd8c2a190c82185972b26585482055938bfe184c0e990391ada5774ac956158bfe5846b0a94698c3240e2336c5ff28d24104b0a90390c3639dc0b185ff28d24104b0a90390c3639dc08685cd0246238c4778a0f0cda35b4aee96108cdb07ac07e81b90cda3d4ab08c5ff28d24104b0a90390c3639dc086812311c623bc50781eb11d2233c6b680eb0166024470180f72c21585628a84b90aba585426985950b32165c4bc8e032086233407b822701b64efc0478d6d01d602caa34c5ff039e184c0e98e77207235b40869468ac2b1574ac956138dd2563ab08c6150cce097ab07c51509e9581633f8b508cdb40f430a86650c4e20b4336902b22423e6407795951de2190c821927d03e62d845af889116b956560b281ed248e04f2a34c1632bba51b294ec2dd011919b630a866707ce19b477886432086097c7cc927503e62cba336c3e704be3e6493a81ed165d1856a348187253a3d4c30a8ef10cda565410096051c055836359869cac17061cb02c0f704bd5656336929d1ea61854778811128d2565406e810501ee03f481e8e031ada025caee80b3278223242ca859d11f6410c0cc95f38cfa1bcaaeec5610abe41043099038ab2b19b4a34953b830e097a336c6151de251a4aca9043045240dca9d83b9077e0f248159015059e57743369314abbb209ca15553ba53a3d4ca3495952086089c701809703d6185477881110bfe4f9c73b81cb0c2e186c6b690412072037c2b195cd278223342ca88f312f257cc035813aa7cf058c9f3953aab2b51a412e81eb253a3d4c30a8ef10222061c2ff9595039e074c73b8d6d02c6024c09188e311de23eca9d8a0f0332065c31c86c5207614acb029037044a57747015605877e0f24233902b202a2a6c89c5595a8d209740f5929d1ea618547788111030e17fc820867f2b2a00fc0e58e7702c64fa4091863911c640ec47788fb0a5654ec0cc80971c06089481b83bf079240ac89c9014ab2b4a747a990410cfe185477881110bfe35b40f380930c36066481c88ff1202158caca8979119e18e4ae6903b00ce03ac06f95f3207a57f62d88e028c2b51a40c386150396185c30d812d1ada410481c81590ac607ac12e8223043e410c70195fd01be40f49e085350b2a167c2f39553229240ea30ad29d1ea651a40c385ff1cee18546b680fd03a64104b02825eac131bcc37a87e51111581e2ae946cac0b043c0f58223043e410c701867f012e066447f890111ce236c091960380c60332b00c3d9059e102a30ad29d015618540f355ff8f32172aafec0df0abe16749e0529da8d2061c0dc81bd036e35b494e8ef12bf3085c9c3529d9cee41040c385ff009204340b1812311d2268c467897b2bfa40f407585610166023c0488e03009e03dc10c80db0fd24a74aac903b0a2a51b4a2b9039056a0114ae8c53101194a762ca903d030e17fc82185d32bf257442888523207240eca159045008a454c3b7929cabfb061c41395d6abf7087412f55e18b2a16cc70195df8122037c06755dd81be5022aedc1eb04bd559e1aa9036a8d357747cc95e12bb6410c0f595df0bfe046c30a81e903c6026cad88ef1009207d40fb810d1c0640dc07a9559277e559c81d85bf0b660d541a9903d202a1e8c28a80ef0246239c07a946928ae156c15b80c5065a3fb2afac1eb03da07c4778939b206d579e4838250abc31854af051b7849e46dc1ff55e18c3a579c81b8f992bbe17fc73b81e903c600fcafa82512bde3bc40be95e0abeb037407780e1207a380c29a95ed1de2043409188e311de04ec1df83c9205640540c49138abcf) (ReplayFast.packedGroup 6 0x2040c4902b256a0efc15990370e4e1d8c1aa84f71c0616542cc85e92079310e28b8513207e1ce481c43b59cee058c024803907660ed481f85390e7240e425c92c32056592462186392086545c037897f2c621c1426b85ff0ce619c40c3884d24ea457ab18c02d2c620a42a8bc0270046006c06e808d030e3e6407380ef01c235b481e8e030b66036ca7b82330ab615f47a995852081310eb2492c3205612e429c80490766042c011801b005a04fca8b88f711ea1c9c4ad8987237613d406e808d030e49d45eb83fb07fe461c1c98c43052222444158ea8ac9312e429c80490766042c011801b0c4e04fca8b88f111ea1c9c4bb8987237613d406e8595011a061c3358f990efa039c07787051ada40f426a855b29ed4b0e29c80490766042c0c488632baa58dc06e8627258558c673b83b5207e1ce481c84b90a72058c08588350762452c41487272a2e55a63138670aa2f04fc9c4d44909f11ce601783f98c32501a1dac163021600b4017941911e223941da9039280e1c742ff8291072604921dad41911e223940b1938928ee1c141c98290876700b415a806d07f23bc41d9902b05820b247f690450e7214b429c8533207640fc81c83b51cee55a41c983eb05221c149c443b5876640ac164904505820ed47f64739876640ac164904505823fb41da8738aa1b008c00d80f50252023239cc3b320560b2482282c11fda0ad4016873928054e2630584b92832543426b4a1b830e567239cc02f076640ac1608fed0592411439c9407207239dc15d901507f23bc4036806902160e4c8a588290e4e1cec81d84b92ad240fc3388627271213e239cc835005a0ecc81582c9208a0b047f682b528051c4e39c87dd0efd0ece15a802d07661c4c82282c31fda286c418829094371c4c82282c32c611c4e01683b30e260ad40968e77143640eca259015056e3fb441a940294371c4c1fc8ef1056a286c1c99641207e18cc15a87132c8240fc1d985ff00da01a4085840d109a4f9250dc3b30bfe0fe4778806d00d2042c09288ed1386286c81c9517207e18cc32d55178a6600bc9e14a1b87661c4c1fc8ef1056a55a481f88352c811c7e431964687670ecc73b8a1b2a2e0e4c38f903b07f23bc40178829106658fc81c9569207e0624b23c5390cf50ece1d99516aad318cc036806928ee182cab454dba9b6196ab20c18910c61042a8bc71f0e2600b4a8b885f081958f627c959109ad545e15a9045057a4054a6bc2b322ca1cf238fc71f10be286aa25c73b0565286e389801b005a41141618a1b1fd94b6ea6b82508e3f1c4c20683b110663fb415b82c3202a46cc8224713803600bc38f8fed056e0b0c80a904528961cec296850910be46cc96d87132a2e4a5c8a055178e3e3fb415b9015005e0b0c822944b0e7658e442f91b30e3240e4419810b07f23bc41dc80690c4e545c09f544b8e3e3fb4161904510be40ec38f8fed058641141dc83f91de201b403482b5021600bca2581890a7258dc313813f11ea4f0c4c39039097213e4393877d106219eaa25d03b07720fe4778806d00d2042c81f8633027e23e44e1944b0bfe196aa25c10b07f23bc41dc80690c6604fc478897711ca1c7c7f682c3208a5904b239039097258f4036806928ee182ca255647805e5916299871909d1590e2c196151ad9590638f8fed058641141fc8ef100d200bc1c98833076639dca3b90392c7f14cc274563d9cee0604aec56398a5a142ab1bc1892c6b14e433c471f87720fe47788069056a042c01683b10522209439190390e3e189c09f950b2a2f58dc81f471faa2e00b415a83b105221c8c81c870510621c7c412828d208a0af480a83d5206e0ee41fc8ef100da01a408580270ce240fcb1a903b2c7204fc09d863103d607dc10690431f32380c07b963b8b7a036ab1cc02d056a0a443919039104a58de47888e500d2042cb1b8e770c16048ab1bc2b503021052b1ac4b90c6604fc478897709ae181c30590411cee0bac0ec8336ac5f0e4c09055178762545ab16c18910c614e433b5517856a00b4a01531faa2e093a1fcc2b507f24c7c81583d9202a0af415b90452c523fb298fc3f9263e0aec16082c9202a3fb4abc904487f30ad41fc902b02f658bc20552f5a5ea0acaa6ac023003614bc90453e58cbe4f944dd43f9822639dc03482b5021600b401782bb05820b2480a8fed208a0acc39d903b2af220d4a0390392c5a02240be8179207e3e6430594d528da18b42ad83f9208558b61649045056a00b415d901505661cec81d802f05823fb4abc8835280e40e425c83930e4e044c51387391cee01b4034810b2c5a40fc305812511c6260427c86270c5a0574821823b04724d9ab16c02f05823fb4164904505764054abc8835280e40e441485392c5a19dab19c861082158b615a802d0c4e5354815962f0822217c412904505220b0c7f654d5822639dc0368069056a042c01682bb05820b2480a8fed208a0acc39d8727207612e4abc84f907264e26a6a8982a63f0ad4089962f076e00b4419828f05fa00bcb169045106a501c81c902b0576405441483931cee045c7a9806900ca042c0a3814f07b640dc98f8f9903e2125c8abc12122ae093a98fc2bb202a46cc81d82b5263e008c00d808d0f02567407b81050fd635b4701903d0b324e22b17d62d208a0ad4b1783d9202a58a415b8fecac63)))) (q (q (ReplayFast.packedGroup 6 0x48c475895b0e2640fcab3886324ea40ac1cf84008e27042c73b812311da270c426833b005e1c4c81c85330cc6197428b85210c4e40ec81e96390af21d9427347139cee042c09188ed1386213491d433b9cee042c0178d6d28361c4c81f816f024623b44e1833b109a209c412963f247640e219dce772c9235b4a0d8713207e05bcb1b810b024623a41d9802f28b2522c19d94572b46552c28b903d207240ec38c85070f02176c273433babaa40fc0b7806701ce03ac06f8f99207a380c0bc81852c8a0cec81d56378766042c28885372ad2515aa45c6271ada506c0858e770e2640fc0b7812311c623bca2c95d50292522c7788119027a04fc32683b903d600b4aac944b1c064ad4b1381851f315166085816f024623a4b2483b3005e0374ad1954b207a40e438c87810bc6139a389d6490766042c011801b005e14e442e93c320721c4c77881630246238c4779459011a19e406e862728ae144c28d903b207a1904b1790432b763e62a2cc1630766061cb2a8f992076144ca2c47138a7259241d9810b0046006c0be808d01ba1c4ca2b85132076520632286788e27045c7a98093003614e4011817d011a01ac0b5816d1f3240acb17964f01ee58dc81e8e030c4e191481d84b929010cee778853711da270c47188ef0072042c013802f0c665604a0c833b0cbe07ac95a84b9109a036c38983512cbf517481c5645804e00bc2d8850701b6089ca4544cd8ab6144438284cd09ce40e2a0dce77005e17fca0d903f0c16591481c564980925924778541b8bfe051c7f68e77005e14e4a0d90410c1a4f0c81c541b8a72506c778817d27d5506e29c83b3021600b409a81632cbe2134431902b073e048447488eb12b60ff420083b92a2e4ad493a944b283658bc81d85152079597e0b185390072042cb2e8f9901ce597c090839f25be40aab2fc0490a720ecc01788e311d223bc8dd867b2caa40ec2898515207240f42ba84e4acbb061c33d55678a72286a621c60b2c46160c81c4739909a103219dc5172acd0cc6198879b06750ed6ac085950b321ce20a3ce77076a3bc40a38f99188605e401785ff280e40e4305903f2c532174b234c439cee0ed477896292c92051c7cc817918860ecc08580230036457ca2b903901ba02348958537207640f4a3680eb2cb715746b6964d83a64102b14c16d2c5240aab24c02d005e0134025965b207640540a9852d0e76142aaf3c04d28ad051e016802f2c9239dc1da8ef1022e05ac1248c430766042c0138023003600b4af3964d207a14dc046817d028a051c81f860b2cb6515c07380e11ada380c89d80db2566078c3f487a30afa0c64062565b809a012c81d944b20295936af38c43076a3bc408b8f531cee03bcb2c903f02fa14e4b26565981de05ac1d9810b004e182ca2b954f009a011c0f581f3207658ee701963b2085579e73b83b51de2045c7a9816b18860ecc085802f010a020406e95e7207a593481f860b28ae553c026804703e640ec70190430c8e5582b26ce77076a3bc40b58c430766042c42e964d0bfe515c33c804d0c8a40eab26c3b51de221746218e7700720ecc01694df0cee40ec3138643009a58a482188b32806452c2cb89810e4e13eaaf3c0dd010202140b583b3021603ec701804728ae17fc305903f27d7217433d4c43876a3bc42888c432076457c81c851d207e05f4961c645282d0ed673b83b30216006c017813502c60ed481d852d22be40e4961851d0a3640fc81e95c9208658bc7cc95e722560624b2a88f712524fac70185b12c9a14229f5c1630a3a40fc00d810b005e146c81e95c9208614b4b178f992bce44acb2a88f1004e00b4b2b8d6d22764fac2d385af0f460c64b2853eb8a5a00b401785090e6e4fac2f3828f06325072b2bc0912c95579e0fc851b207a019c0b180fb0202380c6b680912bce592e033921111ca02cc2658122ac5f061c08295d4a5870ed481d915f207214b473b8163009200e41d98023005a592cb17808101ba22cc46088ef119a4b0cb298f992b3a041407b8d6d207a380c05a82fd2ca30a34419828ea587218c96183b907621042b17c163009200e41d9810b003600b4017912b2caa23c447a88e523765944b178290acab061c7cc81892ca714b409a810b005e594c82186410a16558439d8e03256a589c09d5653826a07e4add813b0c4e0ee489792b4aca3061c7cc852d01de038481e8e030b624faab25d64b207d593e040959d020a35b42af903cac971c6c1da903b22be40e42968e7702c604d41d9802d05220e4ca3b88e31242592c8a5964d8e4e1cec80a92b50541592e016963187620a428afc02d005e58c21dace77005a00bc62183b5207e457cb24d0392c63501c38e8835052155a6075903ca2bf18cc0b1804900720ecc0858027005a12e4305956728ee0e4c148870509ae25d44bb898111de457c45e55678c6601241d9810b004e238c474898111de46ec8afc4f52b0203742ca80c90e7307acb1543b598860ed473b8163009200e41d9802d0a721ce481c84b92a2e22cc8af8981052220d41d8914b0e4e20a4ab484f8aa2f04d4011801b01ba02340c4818720564ad47cc83bf01c2559a8afc705097214e41dc8163009204d401c83b3005a22cc037898112fe135426b855b0bfe457ca8b82b327ee4ad2a8bc5390e4e1d9427c86270ced457e29c83b9026a) (q (ReplayFast.packedGroup 6 0x578cb15562f87723bc40248147208a13c481f85250b9239dc01c83b302164ad4b0394d5081640f41c980eb256d57d6393872d2be9578e10081bd1ea5565e29280390766042c017808501ba03f407b942328ae35b470188cd2a2f588c048855b0165522e4298660a6671c1438582911fd948e607794e48eb3141c2d69561207a039470144f1828e41143ac903d0a4613c47cc80ef247240ec29586530b9239dc01c83b3005e565c283859529163bc408b817d1ea65754a8b8e03008e589c99993a6a91703bc81d80390766042c0178d111a1e012445991bb28ae23bc47481212916410cab08e032c4e04f409d85f1109218ec1c592eca91703bca45559781de19143208ef12916410aa8bc0f51f3203bc73b8039076616f4821948b1de2536608b81dea91701240fc9469a3764a8648582508eb348e481d852b09e2051c0138023003600bcae4875901f616c4046850901b605f43f1873f06aa067c12047599cee13c47cc9239207600bc29585c9028e411401c83b30216008c00d8e03008e589c0708759011a05f40c48ef120564a84337866b0a0e1654a0490390a3e46f445991bb11de23a409d83e902415026272855b0af24f046b652a19f32380c07080471cee0624815817d1de20ecc08592a10bfe515c28f9468a54300bcae490430a5600e41d9810b0ce2189cadd88f111ea23948dd81210a3e0e7c81c94d91fd91d669508ef1020235b4048808101c2589c023802f2b92410c29580390766042ca0485950a0e142431387272b7623dc47888f5236627fc90891bb109a02cc26687590ab651b63f585e4a813033ca0488d90bfe23cc8848627141d4a86040948aa47313c47cc85c9028e411473b80390766042c0268519254240f429a92391de2045c0be8f532baa037407d942328ae380c46c85ff2c4e4e9c2cf95af208548e60138e7709e23e64950903d0a6a17240a390450766042c011801b005a558c91c80dd01ce545c070808d1ada04ec701818911ee23c4815892911ca04841c9839f1fda44ec14683192b32565c1ab946cab2f14d4a0e880b0bd156169df92b32b2d48e62788f99254240f4ab18e77028e411428c804d0b9200e41d99238aac707ac01381f92c4e410c70185b301f6036a950c5c9028e411473b8039076613c47cc80ef2846242428c804d021646ec474812107264a8412c546da02a1cb415052a1a4ea06244308414a47322cc477810b02760ee402683b3028e411428c85c91cee00e48dd88e909e23e640858121237a0e4c1f492a1205513c62e48147208a39dc1d980230036061ca39903d0a4648e477880492ac640ec278959d011a35b406e80f728be380c90d8599278d13c60858531207256140758d6d09e251b2ac2c52300720ecc085942328ae2334306904103a606f46b68f530126564aa36c1d328da18348205563a4723bc40248147208a51cc81e8523030e17241d98023003614acace808d1ada037407b945f1c06486c04895372086083c2ce80ceaa6f14ac0c38641282d48e60c392392076522e29592c2a473045c7a98147208a51cc81e8523030e172473b80390766042c011801b005e01342ea90390a6256740468d6d01ba024ca119457119a17fc059855b09c9175602681171ea6148c01c83b30baa35b4389c09301d648e4ac945d5822e3d4c27895852c9917260a390451cee00b40b0806b02d6058c0b7816d1f323bc481f902b022e3d4c2e48d6d01261c4c81c946f207612e42ea903d28e714d4b17546f8a5619149dac8610cf11c4e01785310c32218427486771066054cb1945d58abe564c466897909aa1c1438596311fd9172673b81631de205b4815816f207e05ac7cc806300d605840a39045004e008c01680fd2b3a14ac2988535207640e481e833b09e217244c0899d0fe617522e4c4b92b4213dc80a87272a6d13c62ae964c867716542cb85992086380c11c80da828f39dc011833b028e05ac0b78f992ace40fa0a3c33b2c92051c7f68e7700720ecc085802300361c4c2e4903f0a72559c7cc84f1011a19e406e80f50202189c701903d2c4e46cc5078ef1022e19147a9903b012e145499995a8a36723c447281230bfe19ea278c0232ace3e6429c964900720ecc085817d03123bc4815839f0242238c47488eb243623bc490891b12b6594cab1903b206e46cc9da951723760d54701962701a613c450753b5821640ac1d9927528e546ce80a92b527691726389833b1cee0ecc085802f2836048c47188e9124225eca45855b28de40e428e85c909b6134c81d8705002a14b48d9877d2bc64052b03c179030a4ad2a45ce772c920cec017941b2c6e042c32983b3291640f4ad180ef1f32074c82096390a5a14cc81d9607207158e619d802703a6410406281472c7240e4312855d18bd522e0a3833b1cee5924017941b2c6e009c0628713291614dc3e288010f0159160bc81b9023158e601784e70e2a522ab1bc3b30216037408095a32079522e1758332a8df042c017941b024623b44e196490766008c2bc903d2b46148407280dd01de380c32d91c51f32189c0bc8ef128b318c431990432a9a40eaa0dc5ff28b11c4e19d81471fda39dc01787130bfe506c81f94598c16182481c90410a66160c272541b909a0ecc08580232ace218c93a902b073e0484a3784008e27213419d81471fda39dc1d9810b0046) (ReplayFast.packedGroup 6 0x35b4077816503da008c016921b11de04ec09e83b90c4e512c28392b50b2a4544ad280f51c05519628894648b9300dc1ddc0ef02ca07b40249468876b0514011802f02fe0eec81e83b52baa56746b685c928cb148c28d85212667411481c93c3207d172608a8f53012600dc2e452f58b2a189c28345c9822a3d4c0898ef101ee380c10080dd00920ecc0e795dd2c22410446688c90cfe230490d904302d256a481f953720750ed61dd903d028a00b428883b5207e14e42958531208a40ec81c84b90256073c0e595dd208235b4466856112f24ccc26a43b58a2202141dd903d028a044c7788049022a3d4c1d98027005e05a41da903b0a4e40e401e84f125ea189c31890430e72172445e52f582263bc40b4810b12f704f43acc8f10b934844aee44f183d60814100963a876b05140898ef102d2144404283bb207a04547a9810b004e00b431983b5207214cc82284f1130223bcac0813f03d608041dc8e032bea036c2ca84fa876b044c778863302d21444042810b004e12e4278898111de0ed427a44f1919257721ddc14502fe044c7788023003651cc08294d5207e023481c81690a2214dc2949045207618cc25c83bb12ea051c30381cf20810eee0a281131de2042c016898111de13e409f8275877257d20a3c145005a135c382870b1fda04ac14841458766042c011801b1cee051c82285c909e240fc29283bb0eb205140bc8275207a0414a6a808d207214a430595e7207509d61dd814502f213c481f8e7712f6182c81c8275009a011c81d8e030a4e03dcaea42759cee0eec08b8f53028a13c481f897b0eb2051c82285250b9200e41d9802f117a484413a808501fa588c6b6855b2c2909d673b810b0776045c7a9814509e240fc4bd860b2072182482085c9028e411429283b30eb200e48dd88e902420e4c45e9211116624842ff81790046006c016802f011a074c2938d6d2076024c05980b10ab60bf4275828d1fda0e7c13a902b28d640541ec92f528c9443e10395a892f70eec0a281790eb2051c82284f1207e14942e48e770766042c011801b28ae048c0268047000e002c474903b1c06233c4bd80f7011a149c81c95932cb6134a0a2c7590776045c7a98147208a13c481f85250b9239dc1d9810b1f32051481e910f2072182cb2c924328ae02044268859009640ac80a83d90825443e08b8f530a4a0ecc085910f28ae553c026804703e640ec70190430c8e5532887c0390766009ca6b80850a4e40ec19d87f3221d535e3049041022e3d4c2928039076600bcb118c430ab635b404980b3119a234c9089423134a241c81d85d304a216540f985070c8e410a0a2c3bb022e077c73b83bb0eb2051c82284f1207e14942e483b30216009c011801b0202535c81c860b28ae0134023903b1c0614a42d8808d028a036aa6bce770766042c017852f0af2588ca2b804d008e53dcafe903a8eb30eec278903f1cee00bca6b860b0c1240e482087591f3203bc073903d1ada14bc621475982f253540e98758a83303bc07080e7207a380ca0c8d6ca9af051c82284f1207e14942e48e770216048c47689c310a6198aa0cc2392a0948e62ff860b0c1240e4820852711fe310c2ba8759aad235b23a7c5290b62141a300c6470e710eee0a3904509e240fc29285c91cee0ecc085802f1de201241dd90390c16515c30086270c6218cc821903b0e731d64294903d01de03ac0728f991ada380c39ac5bd044e4efa300c52510a64f921ddcef10092051c82284f1207e14942e48e7700720ecc08587350c023e641dd81232472238c81e88ef2ac6283a1ddc5250e9e1cd4024873907751d3e39a804900720ecc085852f207a03bc45991bb232623bc47489bf027e048433083e907262134a91902a8e731824820852500720ecc01796231886156c2ba8d6d207a039ca2f94232376260446689a1137e02cc2ec866100221d3c27c43bb8c1241042ff85250e6a012401c83b3021600bc81d852711fe310c2ba8d6d207a039c1dd945f237640ac47788e9137e04fc090866107720e4c39c4735809200e41d9810b005e189c3188633208640ec29385070eb216542d688c128ae40f44d096230ab6174a300c147208a13c481f85250b9239dc0858023283240ec29386011ada074cace9041030a1824815885927c91806a0c903b0a4e3bc40248147208a13c481f85250b9239dc01c83b3021600bc1dd902b030a575406e80f7117a515c70192112a2d0eee81d85270a4a00e41d9810b005e3444687885927ca17fc300962309d21c141dd8609207a0f1e2ba904087770124075945f117e23bc4ff813f0eba1d841dd83c3078e1f3439a54199de201240a3904509e240fc29285c91cee0ecc085802f29ae506447888ef11ca048c304904103a635b4a2f903d0a5e15d4b1154d79cee051c82285c909e240fc77880490a4a00e41d9802d077257d4acb8d6d29ae380cb03903d0b32039427d962f931601bab03d64529a9535e0168147208a0ee4afa8ef109e240fc29285c91cee042ca6b9015256a581c1e49037081608941c993bf02421654471898109f5535e1dc814709de00b4a6b5597805a051c82283b92bea3bc4278903f0b9239dcb17959701d6037c81e8e0329aa0d540c295e3a06e0efc81555978092565c29280390766042c01388b328ae2604477860909f6283c820859503d6))) (q (ReplayFast.packedGroup 6 0x140b18e7702ce40ac0948f990eb2020c08583b9028607ac890401d82523e64085801d1cee04547a983b512f61d9e0028083004e07ac100962a876b007473b81291f32042c2ca83b5207225ec08a8f53000a022c0178201040a080c7019043206e16fc1a9812d22790ed63b3801d1cee04547a980490766042c01e814711ea04f41da813e8ecf007473b81291f3203ac0e58d6c828b12e4b07401d82523e64002808b0766042c017801d028a03ac0728d6d1c064efc0f58219044e089409e8f53208640dc47b88f111ea24a44728987236640541e482a105361c9c00a8509207613c62cb960e828b007401c8049000a0ecc085814509e20b3c16582d120563fb4822839f0a464ada2e4c8e90241051647888f511ca0512278c039009204d400283b3021604fc27892b5119a0b7446085232089051601c83b3028e46ec0a2903889e300740948f99000a020c0138a0f03d6036c70182012c363d4c0dc81bd1ada58648204145800a022c085802f0a461454822903b05ae0b742848fed20561d9c1cf963f0bfe049200ec039009200141d9810b005e172448d801d028a051c8dd88f12072148c472904505a20b5c16e90151fda40ac131839f0502049438285ff2c7d00760948f9901d635b4b0b80e51c0603ac6b680670b92261c4938595003a13c28d9c005059e0b2c815957f1fd913c6085813d11e223942ca81291f32001404583b3005e074c3f48123208217fc3069039227a0d4c1a89037202a0f2414d800f002a4f1427a867f207616f4821401d81ca380c033800501060ecc013820309e240dc81d8355003a583c80a8015053517260948f99000a022c085802f11d223d4507814501d603946b68e030372074c3f481231ea641042ff860d040640e481b835322790ed6024800501060ecc013820109e2380c81d85152c5e00720a2ca0f021604fc08d803902523e640248135076600bc08c9465118222cc4668981028a380c13ac1bd208206e46b68561012202ca0a2c1eb0b2a04a47cc8135000a020c00e903b0b7a410c108903706aa448495a401d826a13ec393801d202a4ad439682dd208900761dc80870106022c00e83552bc504a60248135000a020c1d9810b004e00bc0b281291ea6045473b8039028a40f40779465237622cc47a8981141e04fcadd81eb03ee589c82190371c060d5406d9559202a4ad42ca903b05ba172427d414582523d4c08a8e7702ca012408595632a1e23c447a88ef11ca241409185ff04ea0ed40a29038876b17fc01c8005010e020c04583b30c16183481f90412852179c33d857d0ef235b482280e70a3e46ea13ac165021623c447281230bfe23bc48288f5130e558c01c8049000a021c04583b3005e165413a8e0301c250248dd90390a3a147c81f904510ba46ca13ad56302ca16c481d81452072144c97a4145800a022c01784e50af235b4073825082530594085818b03da543c47b88f111ea23bc49488e5130e24140a28e0304ea40f40948067282e16542d985b125ea410c81d903909ea0ed400893e32081505e0738d6d02ca092409a80050106022c1d98253282e541c81b849720560b3c16a90151fda0f24a2cc2630535505e01380db04820d641a9941d0bcd4bd62d995eb208517263969044876b0014045802f0aea55242728e770bfe56ca13ac10b01de56520a3c03d0a3646ea0a2c0e10253042caca4005876a3e640a281151ea6001481f818304ea051c70181131de2042c0948627282d04a60709594800b09d41da8f99028e380c0a281131de204547a98005025240ea1ddc5950a0d04a6070816503da042c01782512b2a2414313921b0a0e16549d34005876a3e640a38e0301c2001481e814502263bc40b281151ea607b402483b30216560428b88f52376552c01b90391ada04040944275876a3e640a38e0301c2001481e814502263bc40b281151ea607b402483b3021614a429a852f207640fc81c95812a9623d20a3c005207a051407d812920720eec81f851d04ea35b42e488f112ee4bd481d84b92a1a14dc0ec90452082181c0a352f58a5254322e4c145000a40f407d83bb207e044c77883b51f32059408a8f5303da042c017813d2b02189c318903b208614a4ab04275828a044c77883b51f32059408a8f5303da039c13a82508777008c00d81830a6a023213ac129207200f40a281131de20ed47cc816500920ecc484890b1182552c288903f03065752094c005207a051429781292ba904bea8c80b2800b0ed47cc814502263bc408a8f530766042c01780ef28ca17246b683bb007a40e400280f5025e40fcaca862728b104be011801b03065742002c3bb000a04bc822802f028a51941da8f9901de044c7788165022a3d4c0f6810b005a380c97a903b28e6166446c896f11e613dc13a813aa5eb0eec01e9039028a00bc29392f5025a139297ac3bb007a40e4293810b028a04547a981131de20ed47cc802f28ca03bc0b281ed0ab6495497a9594a9af14ac04643bb8766051408a8f5302263bc41da8f99005e51941dd5473812e56a2097c02f028a51941da8f9901de044c7788165022a3d4c0f680490766042c09788b311de51cc09e903b0c4e560481f81830a72217433c412f828a00b4017803d007640e47f694070e3a04bc14854738a5a042c1d98145022a3d4c0898ef1076a3e6401794650b92) (q (ReplayFast.packedGroup 6 0x40e4382874b09d217fc32f8619207d054602680050106009c2ca859f1c06054406d4265803a3bc40898e770e720014079901505963fb4167902b022e3d4cabf801d1de2044c73b80390766013439c88e9237650647cc8223000a0516043808304bd03ce0268739003a3bc40898e77000a021c04183b30216009c19d8e0302a2036c2ca8683205603cc0a28fed05ae411439684fb130626244c088e5125226e409082a107da0ee40ae86430cc240fa0a2c33b1c0601340a880050106009c06d80f30b6640f4341902b0b2a1ce400e8ef1022639dc04583b3021600bc1cf812111c623a44c0891b2aae0514aad941920721c147cc866d09d103ce341902b0e72007477881131cee045c7a9800501e60b5c7f6957f000a03cc16b8fed04c6007477881131cee1a0c815839f0676380c0418027009a054406d87e90b2a13bc04583b3005e238c47489811242246c27a829b2ab612e41de8705207240dc27383530a8e51742e040f3a0861a0c815833b1c0600140418027009a054406d87e90b2a0a5c39c801d1de2044c73b8039022e0ecc085802d208a0b7c396946309f6003c13389831312260490888e5125227fc45982a1077a0f1481b90f306a60994090839307da1d7438280f305fa0a4a079cf990e72007477881131cee0014045810b005e344468781230bfe44f481c860509a2284c05b85d501e51a0e19d8e03004e0014041804d02a2036c2ca83b305aa0b747f6904504c6518a132c01d1de2013419d8e0302a2009c0028083022e3d4c0f9875902a6036c2ca83b3021634446878767208a476c3969463164a13ec5a9800f04ca099c1de83c513061a0c47e910d032d1d9e1f3801d1de2013419d8e0302a2009c00280830eb2054c08b8f53022639dc06d87e90b2a1ce41d9802f05ae3fb41db839f2afe2c5447188e9077a2604aab903709ea03bc1a984b92cbe40f23acc4ef003a3bc40898e77000a021c045815d21d62d34396904505ae0b748a58fed20560e7c58d41518e72007477881131cee00e41d981eb02a2087c7cc94691f321ce400e8ef1022639dc08b8f53000a021c04580ef207a587c81f82470cb64904ad9433b803a3bc408b8f53012e0cec0f5876701c23e6411190430b3e1d6406a801529091d9e0f5801d1de2045c7a98097009a1ce40898e7700720ecc46088d901990cee00e8ef1000a020c01387670b2a0cec2cf903d20861ce400e8ef1022639dc08b80050106022c08594290bce1efc98386f70de61f64321880b207e0b7412393e510ae40aa3b3c01d1de2045c7a98097009a1ce40898e7700720ecc0858759002a13d44c1898112de239445988d901ca40f409185ff048e40fcad79043041203523acc04d0e72007477881131cee00e408b8f53000a0ecc3ac84fb09ea1cb425c904520720b5c16e8fed20560e7c3b391bb11d255fa3b3c739003a3bc40898e77000a020c1d9810b004e039406f903d1ada15e4062812105fa4fe23acc01d1de2045c7a98097009a1ce40898e770072001404583b3021600bc4c1898111ca22ac45984b901ca037c81c903d1ada15e427285ff02451ce600e8ef1022639dc08b8f53000a021c041808b0766009c035806302de05b481f902b059e51bc16a82dd202a40ec7f690450e5a098c43086790c4e054432190430252380c10480970b3e033ca4184fa8253036c2ca9462803b0014043808b003a189c094816702d240ac9da903e8b77021c045961e84eb54043ae4129803a189c002808b010e04a4b0f903e8287141cadc850a825300743138049000a022c1d9802f0c6618c481d90430a0e16ec28587392ac216b4701903d0a4204a47a981151cee00e446088cd04ea050c16782dd0e7d09d6b1382751f3118562b083c7812246ca0a1d02b003a18c48218633207600bc002808b0c4e141c2d6903d0a420ecc024873902523d4c08a8e77007246ec47a88e9026a042c09d92b5077e0b2c16890371fda0edc8228235073e216458f947721de40e2094c01d0c62410c319903b005e001404586270a0e16b481e85212ac2380c2ca8739009204d41d9810b04024e9c46c88f3118204ec01d8fed05aa0b2c95a411981be35b200ec119207e05a400e81291f320014041808b0216009c0a18e77022a073c0e58f53208235b404983c7027a4f1447888f50cfe484446d90432bc2179c2ad91b31c06089c06d43c7840208143b38e030b66410a0a1c119207e05a400e810b048e048c47188ef0285091e002808b005e182c3049623078e40e20a1c119207e05a40948f99000a021c041810b2bb604f208cc1432056059c0948f99003a04d400280870106022c085825f033e587c0f58f53027a23c447a921111b625ec1238227208604646b680930eb24f1208cc1291f3204d40e58118848f3d4c0f58e03048e025c37595cb0ab646cc6b681d30af2185482051b381be02ca4bdc1eb044a08a47019043012e4f1433f904103a635b406f80b3019e156cb12414382523e6409a8005010e020c045810b028640dc890821b044a07ac1148e0312f604f40b18e7710c204b433d497b9ea6025c821810b11e223f40cc87598cfe41040e7811882870014167901505aa3fb413183b30792050c1dad2d511ed050e085813f0286058c1018e77022a3d4a00ed03d003a058c0b381691cee40ac81f83b510c204ac20643b5803a) (ReplayFast.packedGroup 6 0x370c18281fd0122546a349d01502361a4c71d84bd00aa011428887371a22516c8d9c7a3014e0bcc0194b15820a17ba349ce3b097a14442b585a7015223fc97990db0ab21a4c58a4d118a2212f471d8737202a354c1fc8ee1008a00b48a5855b1a22457e2b585770f451cde39b85af0a11344602a806b00ce344447488cf078e02e46e1830506823bc28a5c4bd0a223d4a886d5c11de143ce4039160a02b38ec25e85110af23d4e98c88fe9c7712f42888f0f0a423c4429193c31e2d32ce1a987a2991f019c0368511012e0a7406887270b2a1422645c263288e556a3bdc30527fd0fe625e877b1e1e14842918f1107f23c5a3bdc5110ef61c8ca6e477b9916144425e914b1c76354c02285ff1966323c2d384e30bb61dec78b85251e22186c80a8e488ef70b5c886877a991712f428895ad21e6322a647ce3b0a224bcc7a98c8f21b6192a7a9c51122ba32cc25e914b0ad6443478b85251ea5443625e8055008a0b5c39b87a304da457c0194cb38a2212f48a58e3b005232cc979915d221a0bc419b810705a6574c3338f110c9614946478f170ad61cdc3d1514b8aee1c84273510d808a1444979915d221a192c87984e3051e4534a1482d724c1443664784e3106a0a4a659c08f1c76354c03385950b5e16b42d885a70f463c546e180a71d6e082406788d919664f02879c4bd1c76354c022851111fe139c2ff861b0e42392480a90daa1bf082406750db91fe186c30985110bce40e608281e8a02b015403580670b2a16bc2d885a70f46370c13680911a22238c90d80d09c7712f42888e3b202a3c3c2bc9318a02b12f471d85211ea718647884e3b8a221394a0385791e2e148c7874cb38ab623fc25e85112b5a3c5c2928f110c36392427387210bfe0154022806b11ce32cc2d785a70f4609b4688d3ef02463adc08580a7006532ce2ad88ff097a1444ad68f170a4a3c44309861b0bce041408081e8991f144425e95c92b5a322e78885251e2d310e048806b00ce2eee128951f12092d5608385e696a712f4aa44b4f8b662d3607d85e6964b010c2ba81051e16147c2898f172bca3c3258fc7db0a8e2c6e3df87a2962b189498e864c92f705e490443d387220f4c90184228ecf1f9c24688888eb31efc2a39587253d1ce629e85648d071a0c5a78b3f0d8a2d52341c68319161b3465946838da61b24647466d81c223640694363810a51021adc3630f3e0d6a32fc6ff0f9a280a302c8230c0320bc5e145d5912e338a2c5c58b0b1e1f0ca6e45bb81ee4ac2285c6df0d2d133671d90df0b32436a1ddc27b1fd90ece370869686771b9c44542a9821a4f9a133c51b0972165caf4424782c650120a8d58909d903ce8dd80d5937e198200ec4e511fe12fc2e04005803a40fc07986270b76001200ec0f30c4e1ce400e8ef1022639dc01c81171ea6001404583b3005e054406a82472c46182481e855b2082310c6b680eb2c2a233446988c1134a01342e983bb2075054628b8267207503560798739003a3bc40898e77000a021c04183b30216035481d804d0c5a410ca2b94191f32088c12f40d581aa001439c801d1de2044c73b83b30216048ca2b88ed0096270c80a8663059e0b44815885920890356002808b005e03cc313850b0e4e1ce400e8ef1022639dc04383b30216035481e80ef01ca3e64701821f02ba0ee41548123202a238c49082a081ab00bc002808b01e6189c28385b11c06054406a82cb02850356079802f003a3bc4300904302a2045c7a98209012e001404586270a0e165439c81131cee042c7f6833b059e035219dc005011600bc079862702850546017801d1de2180482181171ea6082404b8005011603cc31385070b2a1ce40898e7702160b5c16e8fed01ab40ac1cf812511c6486c06a40f38e72007477881131cee001408580f32076099c19d904505ae0b740a88fed205640fc1cf84cd024a23b44e188570cbd1336002833b208a0b4480a804b01e640ec0a8903f04ce1ce400e8ef1022639dc01c81171ea6022c1d9802f2472506cb1188bd1ada156c1e2d2112c290cee079903b04ce1ce400e8ef1022639dc01c81171ea6001404583b3021600bc19d903f078a40e426682d5059640ac80a885900964f9491c96230c1222f42ad90412422590a266c3c520720cec81f80f32076099c39c801d1de2044c73b8039022e3d4c002808b076600bc7f684cd2472588c304855b2082160c6b69615119a239c460957f009640ac1679014899b0cec81f80f32076099c39c801d1de2044c73b810b2ad50f1600e8ef1067640fc0898e770c1603cc81d82670e72042c9f2833b10a640fa19dc74701e640ec00e8ef1022639dc0028087011600bca378645205619e4283850b0fc21cfc877882510520b2c81c8fed0e160e7c5dd4267803a3bc400280870116099c82285250a3e40fc81c86450c3219ca133c02f003a3bc4a32903d00ce1ce40898e77022e3d4c00280830766042c01382d105ae0b7480a8fed20560e7c0a8903f048e049447488cf12364924aad82fd099a585428e8d6d207209962bc80c482a300747788005010e022c42e948081e70014045802f01e6145c2898519266503ce00e8ef1022639dc00280f3202a0b3c81582cb1fda0e7c16890450e72045c7a9808b076600bcabf88e311d223b44c0891b13860994821815109f613d400a84b90502))))) (q (q (q (ReplayFast.packedGroup 6 0x3b8433f8eff076e0e7c5de477587f23c3428a8f0f0cde04142888067014e3adc28b8f110aee186c724806b0bfe043c09188e9119e1c542f3859511c6486c04b80d08e2b156c2bc96151aa519be053857707f23c3428b8f110c26310a2bbc51107f23c3428c8f170a2e3c442bb8ecb030e4faa2bbc51107f23c3428a8f0f0a323c5c2bb80a71d6e01ac33787151aa61dd477884b322aa07ac0f981ef03e23c546e18f0901f64acc2d985ed0fba32ca3bac3f91e1a145478785191e2e201c08387150492144405385ef0aea079238ac3f91e1a146478b85151e1e1444adb81010af23b8427684e5004a00ac13282fd0e2a3bc440385ee8e2b0fe478685151e1e144438a85ee8e9b12cc12c47158e0a0fe478685191e2e145c78880450a221fac3ba808d096606240c191231dfe0e7c724466f87f23c3428c8f170a2a3c3c28b8f1100ce01b4288890b127219bc6a9857929f213b427287eb100e1dc40158ef10cf609940c482fd06f212b477f466f8cde241c90880a71d6e0fe478685191e2e145478780670a22024ca9880b30ab617bc9d988071dc20c14778466f920a486c0538eb707f23c3428a8f0f00ce03ec6e184e383de551a10dc4b104b105463cb879f0665029e1fc8f0d0a323c5c28a8f0f0a2e3c4428880a70ad627c425f87050e3a139477085ff0c36392433788071de2507c3a6856f1aa5029e1fc8f0d0a323c5c28a8f0f0a2e3c44035806d02a217fc30d8e490e323b8405382dd05a20b6c77f8ee91de20e7c131877b1aa6026c13282fd27b64922053c1510bfe0fe478685171e22186c72487191dc2146478b85151e1e086c38284e30e2a19bc40387fb1de21e8c053874d1aa60bac132474d80d6019cae0466f87f23c3428a8f0f00d6019c28894f9288644346a9421b82a217fc1fc8f0d0a2e3c4430d8e490e323b8428c8f170a2a3c3c035806d0e9a213433788631dfe0e7c09388eb12b61004257849909623bc47848ecb020e086c12f474d8a220fe478685151e1e146478b806b00ce01b43be87810fd6201c3eb88011de21e8c053874d04ca06e417e893b1d95283649c890a8e9b0fe478685151e1e146478b85110f02201c778877d1dc2145c788861b1c9217fc6a9830527e24ffc1c9839f1dfe062487584108e330fe478685191e2e1454787806b00ce01b428895b70e3a0b5c6a987190efa50043f588070fae200477887a304da0a3c14882fd07264ff449a8379095e0ec477f47198a2e3c4428c885d1e2d05461fc8f0d0a323c5c28a8f0f0a2e3c4403385110aee0544adb871d05ae501c9d98d53004a00bc018855b0aea0a3c17e8693017223344ab874c8d27061c08291c48aef15dc38a84ec82a30fe478685191e2e145478785171e22144434984ed02a23c4c4158719244d054677081c3037a392476581510d2228340c48eff076e0e7c2588ba8941b194433947198e320204884867b21fe1dc42f247198bce43fc9e746939dc20fe478685151e1e14442ad85790aea1c642748025005e354c1fc8f0d0a323c5c28a8f0f0a2e3c44022806b00ce01b42888693119a255c3a68187020a06dc33d808d1c92213443182db1dfe3bc41cf93f28e9b146478b85171e2201ac03685111d9607a40c181330cf60e4c42688631dfe12c4200471987f23c3428c87191e2d1a4e05c83c7060a370cac38ef087f3144425e8e3b0d2617fc27285790aea3c4c1fc8eb70e9a39243048f1121de19ec0c381e887f338ec28884bd0d2617fc27285750af2062c0f3851100ce38ec25e86930bfe13942bc8d530126156c05988c9243640548ae8727119a24941fc8ee100da2834788852521be3c5a506c18321de19ea349ce3b097a019c28886931d6e283478b85251e22572478a8f531aa6024c86d855b0aea3c4c33f88d38166234c4eb86aaa1b71a4c75b85111c76283478b85251e223d4c6a9809300d6019c47f90db0c36405472488d911ce4fba7a9c5791ea5310e30d81e2941b144450684bd1c76516c39b8c4305e61e8a132c10104c9283628884bd1c76516c39b86931d6e0154022806b00ce28346a981010af2027c47f84e700664f84085812d0b2a16b42d88e491e2a502c6e14a0d8a2238ec3498eb707f23b84033806d012628342ad80b3119a2324492921b202a457439390df8e763ba4131829ca02b16542d685b11e2a437c6e14a0d8d263adc0498e3b07f23b8402a804500d6019c50685950b5a16c478a8dc30412033c46c88d72436239c908890527de39240588251060a3b2c778817f1a230b6c8884a0d897a14442738e3b141a4572621ce3b0a2215ac2d389f1255e28363b185e48d271a4c724914b0e9b144425e8e3b0e9a3c442928f1728b61cdc08a8055008a15ac8d9474d822a186c0c194dd106604ca349d0151aa61a4c78b85251e22344471d83f91dc20154022806b00ce01b42888c431d96061c91c89231ea6156c92088cd11ce048c0938013073e3bfc50691391de23ba4ae0874d053949061e380b31b86023c2d8821901b53d4e25e8f52a47301ac0338511242223940918127001a0e7c0588eff060a28347784c43a02a354c3498f170a4a3c4468884bd1c76572478a806b00ce4824aa78251001a241c90880b30ab6310c86d85b11b8548260f581fd1b8616c49584d11897a38ecae48f1507f23b840358067020e041407d8ef11d96) (q (ReplayFast.packedGroup 6 0x19be11992b08b931e642e345b78a664eca2d3c71d0521132e087816f2741131e2ce85d287f30b240ba88c081a31f04406400b807a25e4460800b09a5029e87a85d280b3016475b80a71e16144c786851d1e22147c78b851b1e1e019c28884c71aa6169c2658e490082070c0c18f130ac60fe42db85950b62370c04883c7279a03421fcc0a71e16144c786851d1e220fe428885a7099639240c186790c823c542638d5300b23adc0e18f130ac6146c787806b00ce041407d8ecb1b8607f4a8c83c68b6f015404685ed2aa61db495745a7898e354c1fc80591d6e029c785851d1e22144c786851f1e2e146c787806b00ce01b4288867b0ce202040c386411d963c5490485b722aa2414485921b1272169c77885c90bda1fac1bb45c9814e3c2c2898f0d0a363c3c03385950b62370c04880ce8b6f029c785851d1e220fe4288867b030e3b2c04385131e1a147c78b851b1e1e12cc77888072b35132e1fc80a71e16144c78680550a3a3c4428f8f170a363c3c03580670a22132c02182d70b92241c2db867922564444320810501f63bc478a8ecb1b8607f412784ad1dfe0ec4a9245b7814e3c2c28e8f1100d6019c0c481871dfe3b2c2db86678962093a2e4c5ff098e354c0358067242223942e4812305fa4fea2dbc0a71e16147478881871d96199c04084c700b23adc2898f0d0a363c3c28881eb24123c542d685b70bce554c35886f28b93029c785851f1e2e132c2ff806b11ca049c1c9871b294d132e2ff84c71aa60fe40538f0b0a3a3c4428f8f170a363c3c2888ee10996021c0c48eff073e1724778830527e24ffa2e4c80710621e02265c3f9014e3c2c28e8f110a263c3428f8f170a363c3c288867909963bc42d3d4ed0a0a43ca265c4c71aa60fe40538f0b0a3e3c5c18293f127fe0e4c1cf95d91dfd131e1fc80591d6e029c785851d1e22144c786851f1e2e146c787806b00ce144401f8101099619ec263912b0bfe3c5416b82dd1dc23bfc0df8e490aee239448381b91d9648241284577873e049a265c0a71e16146c78780591d6e071c789810107f2147478885131e1a147c78b806b00ce14440c48183030e3bfc7248ecb0c1a132ca7685e70bda55ec778855b095a21f46268c3b04b24f2c333890718a214344e891af23ca1aac11a95f28997029c785851b1e1e016475b81c71e26147478881831c9218340c38ecb0202144c786806b00ce16542d685b11e2a370c90482512a9e241400688d487f3029c785851f1e2e147442e8f1086f3209c6574059814e3c2c28e8f110a263c3428f8f170a363c3c288818b00b23924020818307f244ac16e82db1dfe3bc42638f1509960de43b792af039e12bc789869b0aed0de628880a71e16146c787851f1e2e144c786851d1e220164724818307f2131c78a95d72a5a189c789867f0b4e16542d883791b86237c104896b0db1169e28880a71e16146c787851f1e2e144c786851d1e220164724818307f2131c78a952d1e2619fc0c5867b0d3217b48d7882d198e332c4488cc8899714440538f0b0a363c3c28f8f170a263c3428e8f1100b239240c183f9098e3c54020912b05b63bc416e8eff03163b2c25684cb2a5a1a6478985778cfe3112265cecb0a22029c785851b1e1e147c78b85131e1a147478880591c92060c1fc84c71e2a07cc020912b05b63bc416e8eff095a062c3bc85ed0b6208fc59744c78b5a1904a46867887f30164724818b014e3c2c28e8f110a263c3428d8f0f020a04041fc86412212185c0f243f9814e3c2c28d8f0f020a3b2c07d8dc303de041c778818b047e12cc597405980b2043c0538f0b0a363c3c0358067020e041408080fb1de23b2c6a98dc303de595c483920480b3029c785851f1e2e146c787806b00ce0fe4765805911c6239490d890706f253b43a68ef086f3029c78585131e1a146c78780670b62405404b8dc280b30fe476580a71e16144c786851f1e2e146c78785112b66183478985771dc201646a9943f0afa1fec40085e7013e169cada4059814e3c2c28f8f1707f23b2c2bb8ee105ae043c0358121072656cc26384cb0a263c3428d8f0f00ce018402c806d0a22024cb0a964b119a235c49a88ad202a0984a7685ed051a3bc43f582fd09660de22bbc0a71e161474788806b0cde55fc0c48efe87f3029c785851d1e22144c786851b1e1e14440c383f91e2617246e185b10aee179c4748b250cde3b822e4c0a71e16147478881870a263c3402a851f1e2e146c78780670a22025c2e4808d2ace010c6a98ee10cde238c474921b119e4054059855b0bcd19be08780a71e161474788851f1e2e01ac28881232afe17fc9fb8efe8b93043c0538f0b0a263c3428f8f1700d60b5c16e82d11dc23bfc774839f04c6172404b806100b2249c46d88af096e323a1fcc0a71e1614747888187021e144c78680550a3e3c5c28d8f0f00d6019c03685110c1a048c47188e9243624e446785771b86025c80a95cd29da17b46a98ef10fd60fe22bbc8cf1272029c785851d1e22061c2898f0d00aa147c78b851b1e1e019c03685110b6253b42f385ed1de2156c3f596151aa60fe6ace82dd1dfe12bc1bb40a780d6019c28883f91e1a145c28a85191e223c3c78b80a71d6e15dc2ff861b0c263924789810f024623a4467866f020a1c542f387751b86013c2d58b4f0d261a7c38c8f1505ba) (ReplayFast.packedGroup 6 0x174ab33c2730669599629e89e6acc7080471e566190923b3ab2fc3e90749596e493890aacb344144e284450d4a445ab2bc05300aa1d12b2ac7a10669594e49388f4ac9f1b348f755bd8be656f2b26c18b272d267e4cf85d2ac97546c0f989fcac9309ac1f056458f8a1c92595c8331655590e0679641a43a0942097c09301ce04ba96dc10f02d64b6ab1fc039007a1842b1dc6db12e62672b1cc1912afd574637f95d0ac6f24a445856338322546c8f39398ac6317342b2562b8b9e1ce2906d20d0e21589e436839124e221248855625890e0f92b11c9b512cd587e2439172ac37182c7f0410981ae0422b0cc7b30e194cb6233932ca95352a49c9561793521842b08c60f135a25c293bc7b9088209ec268927713d21c42b07d1e7084d581e3e98a02a7271a8c9c955fd85ca1104185929124ed57d634595f38f26109aaf7c7e90aa21e8aaf5c44124ed579e2748586991f323ca8d55e3a81a0782af0d5892bbb258c345878f1429576e268906cabab5624a8d55d1908a285241cc6ff10725402ae3c7df0e7d571617089e6ab830454099558990da27244e78a1523be1e44215556b8a621392a8dc6a32ad53a16ac48e852a3556f62a0868a86731e643d08338ab6f110c17285f30322150488052e3872220f497155b5836a04540f4441b88362852ad6c7e70912223a86dc5f303221a8c29f90db21d956ae2a3858eab5300bc0da55558dfa204a899c7bf2265346e08d81db074a346c49e4cff90d633fcaaa55a18d4613aa9bac83d26e9567607f80c4ab373e9479b82051d8d565e3dc89e6ab2b3f943048fe2ab1737bc765820f1f7d5626a8d86090c1a4202ac0cdfb1dae083c7f24f15ab023c540fe8dc2ab0307e40fa8e1c9d0b3a143038e88a0c74194831860720a555fe2f986cd0a821a322c2c6cd13f915c62b885850f4555f64a583d089d71344275956b8be655aaabdc38b25c555d692e8991258155ae29f868aaad33a0c838860b20d9558eab19072aacf24444f244eba95e1c4225fc4bf09d5558e2ff8e830c1a182483690712ac314c427447658eca1cfaaacc1e901fe3feaaabc47b25a1553e25f84e4aa971204968554983da3e8aa9bc1ed1a0509d62918274aa4f060c099450380aa140c01943bb889a0eeaa7ec2d329f9547e0be8158aa3b382c2cf905aa8fb0ac4a3e4d1b9a363464488551ba11e3a2c3059082aa3317cc345551780a2013c122550d820e0e22a83c35d239e0d92a82c2ab06bd153e2a7913caa0321ac2f98a12a9fb03e41c454e388fa10f28bac37f22e946963f491a4a9bb0bd4240843ca96f1f04407530185da4c02a4ec17b02b152360898158a9130e440c885f922164cb2a40c7dd06fe1f0440583330e8e09cc3d7870ea8ef51cca748698a8e7155434b546f8a96030c3e58590a8d721b4a935461888209eca25951124ed22ee22087a728c222eca255465a6f61e7c879546387d2119c835546184f60b94a5b545d8fba0bac1bf87c106ba456c199545b85d61f043d15453a1d65084296c52d0a0d513629f86a72235512e1c68447293951064578901033150ee4b2896324ba25043878855074500260b58008a84b0404a1d541b8a725182894c6ff225119b60fd866ca83314d4adb541782d6595aa05c1652bdd4f960b793e4a813144cae25405857a55d2a01c1812b7950060269556a7ff05acaa753fd8a5219ca31ec8490c7928163d58a048acf14fc2b344c78a42131a1fcc52507f14fee0889594a21f039488753f98a5e179a9a7c849269d4b3e36792ce944f0b2c51350f5872243d29fbc7bd04b91db628b876c8aef05b42bb497b80a225ea9f9c16d2afd4fc60729472a7db03a4abe53eb81ca56aa9f3c51f2b414f8e0b49580816b039405a53e182ca54729e7c7c129f94f2e0b58122a783037c9e053c785ba514a9e1c2bd28d54ed61609488a7670b74a1244378d8610da9d0c89927954e164509384a6771b3c99d48c78e02231a134c70304d1231638188c489771c0425d4a1d81e228724b5c0ff12d51ac629686b08b4f0b5c2d3539b8a6e516a39bc52d0e6d4da616b9402a68b061caeb4cbf81ea32fa999c2dd2c814c7629995aca5eb0b44a2552f38a62571a96ec5512b15492615b9248a5ab08ccaac52b783025132512c7d314494abe29493eca483116496e523981be4f1a5b1c2d316c548260bd939aa3f31b5c9a24731907e1cc2507c163141d27ee16c89faa367149ca6e515d8916539a8a6c52725e5452e29492aea247149c8ae511180864532886c7e901b20d9287ac2e508ea108a879c47f0869437e8c081a50875436e4b388b70d1538ee6568e3b187540560b7956a9ea70dfc9b44d539aa61e947a9825d195a1ebc652901518753d4e61d8f53195a1ebc6529015913e20946554f538d7e3d4a12ec46110f9096e12e825b01193d4e62f87b50f6232b44158ca49e2f152c35b869a9e1b20cc6524f0b913e30ea71dc89f1955354e5c587b3194a1edc4158cac991f479c2144c438bd6220a5a7c895195d2c9616c91f88e831f8c3a049d189ce00ac062496b85a60c7c1c4493b85a60a3232eca1312960f3a32cc65900d61972475c52101e222ca46fc5350ced23563f493be8ef708ac9584775a9c6196a3b6c62d0b2e13d238cc08b010a0c7c5b1802901891c5615e870b0db3098c13f46b18e761422349c0fb0b66))) (q (ReplayFast.packedGroup 6 0x47bab57c86d12c25aba94fc0d9253d44d63ee9134abfb228c672433b86764674b68433bada21f1c19d96d5113230a45e386bf105621f466b8461173651843d9827b093a57f22f5c5eb23d15b5641796d0ada7182c42d56d18676544ab58d50114793236b5896d10dae1b3c64656d199961b3464c56cb888a11045e256c7ad8e2f142268b98ad8f113c2288b66ad632d845a886cb167946ae3ee91aaaa274e8444f8ceaa8b71f74a2d4e11818607925d9c6ff0a82581a4dac75925311ab6222844317310cee451833a8c770e345cf433b909a17fc31d86711c220ceca8a840d1766152c3568bc117ea32dc41e838b0be2195c68b8d1512e2227c4da8ce30d6a1a5c36186e7269e2d6a31dc8a32d950cee4518e1117661ab45e083f52d9632dc2f8865710765b1cb5889af1446216c3a3833b2d7a20ac5ad8c932a261b4c66c863b09de5a4ab58c6ad17665b1cb588c2308b6533ab58c6ad2d9632dc41d85f11c222f045d996b12d522d6ab65c6ad2d962ecab67c89f184d5b2e2a5850b0d6a5b1e44f8ce2ad8b1b7c44556bf8fce44d2b5ec6e322b10cee245833aad771b0c97e56b58dda222aadbcba526ea2f425d9cbb30d5a227c4518ce3233a308aaaac1a10de533f64518c2297671ab444f8bb3230e33f43e386bf10fa20ac23091d10be6228c5ca8cb717ea3344904c6fd2c4d2ece5d986ad111a228c5ad51d1914633125d9c89f1c221ab44268bb30fca151c91a9187081a545490487c70d7e21f4415843f11462fd49b2884d0bfe19c4234886d2d725b3432b883b23a14826b638cc8a36b228c5e04bb388d2227c7088bb31992461cb5e4bb388d21f1c35f887d105610fc23096b92d7e2eca708c82f0d5a342e44f8cfd9146338a356ccfd0d5a21342ff87d9236a5adc338854b113e1efc35b8e1110fa20ac9fb845b183e2dc49838ba5182a09ec0e285f10cae163c2c885e109d200c41498d0b2aa9384635b8c27035a46e48994cfd8d5a46d444f882f184e1154a6746ada36a227c35b96a919fa1ab45af882b27ee5b2c4eac46524c51ab667e91b50d6e21342ff87d92d6e19c433e889f0ab611a49048657230e1034a8a907b211e44cc356833f06a627548188e11119e12cc25483c71f6241c40e88d80a6a717842745209997620ac9fb96cc99fb46d4b54886d109a17fc3ec96b70ce2227c4178b5f197611a42f886571076461c5fc83f1072204e41e8894b142634bc68a920919f946d68da889f0f7e1f64adb96bb2d6a5b1443585f326a65b3c35f887d10564fdc21f845b183e2dc460a8bd1174a1bf413d883b264d5b3e6138b5f090a22229a9c82f26a6309ab5dc89f236a56dcb5d96c30d7e20ac9fb926308ca1d9cb6556cd977232d4a308b8cad972c745ab946116255b0e42685ff0ce22f1465d8b5f07ea195cb59840d17f2119c246907aad7721342ff889f236a56dc338882f199232ec5af85f30cae20bc8c3848d2d562fe45cc84671a5e589aadbc7bf24be498c5af8465105e1afc58e887d10564fdc22d8b571626518459451b5ad8611a4adb889f2d7646d4234889f0f7e461cb6386bf10fa20ac9fb843f2d7e498c5d996c9a5320cfc58f56c7aa2a2134206846910da17fc3388bc519764ebc5fc84410cae474668a9488a36b227c23496bb2b6e20bc65d865710761b2441781eb230e5aac5fc8b99236a110cb1191d0ad77332441796baab6f56dcb61c89f0f7e5b0cb62886b0be655563df9189230e309c5d28bd10d7e20f443e882b27ee10fc60f955516e15b166648c1b0d7e116c43e56c3905e5a8c61356c185ca5a7aadbd26308ca1f6444386c3246a227c3df91872b6e5aecb5e86bf10fa20ac9fb8bb3087e5afe0c885f32c725a7c4e782e523be4e645b356bd832217cc64b8bf9174258e441e9588ad77332435f882b27ee5ae25d9cbb3170e518464856b9977a2e3ca308cc0ab6f20bcb558cc9192e56dc5cc56b78dbe221ab5ac7d926f62ca4b59c48b24c55ac64b0886d08820e3423496af903a284aa4fc469293d5ab62348422accf0dfc1759666ad5711748d056a98dce068c78b56a788d2109a604c07f008a00fc03c955318115a963df85db2b55474617291d723a22c8a9a9d35316bd5a8e22a968ead43176c2a3858ca3430dfc17591a0ad3f15040c884690d9a440297dc5db0a8e4bea142c45d05de450c500828521bd5a7629784ec911f31dc65d8cd50a7e223c5af81912a36272c92e899105d64b02b4dc7b518dd223e24586ed111d5a660c8951aad2f2fe42228bd0ad13195cb4455e190da20f423383912bc24cb2b4ac45b2aad43ce17790f2a94720f4a5156938fbe1cf29b2c7c926c95a4629884eca40f22ac0b19206911b1f9c44650db85ca110c23490da911b1bb444655d58be65752b47c48325a14d4e2429352ad1b12148f6551587ea5452abecd031f66284c102957ca39717cc8e552dfaa464b7ab45cc070d46306ab44c4f30c755a1e17593672a0e4efcb42c26b06695a0e2a5858ead0306b49ab567f8dfe1f4c2a089e6a6db1bfc9b6567d91ce26829a9c1a126a531b635486a518d959861c89660acf71f8439e567990ce57462f895d0903b1e4440e8422acef154434d56618be25982b3ac8a9119159ce3178a14ace31c2c26a566f807e01040f0566d8d4a4d72a8cc6a52a3159ae2688738a6ff21249bf56698a46) (q (ReplayFast.packedGroup 6 0x3c0a86dc699015926dea8a80ad0d861b9c86d8b29174a30545e8846d02724d3c1c5883b07a225444db50db815a1b9c3618a21087e33fc5b68b13171a20f42338391269e17c4b5789ae99ff21342ff86711442118ca8a840d067620ac86d85f10cae345467f9627173e49dc5f950db97da119cb66508f88c6420e35c8d349a07288422f8d031442117c8c390832d9e21b4847889f25fa2fe465d8cdd072249c42f8933712c5423e05686c30dce227c5fc8cbb16be49c42f896230c79420e22f9081815a346e36f8d1aa0db14bc2e0469f8d2e072434f4d1ba35e342a510cd1b144234640564fe18dbe1a7a69ac50b0f3a5ada68dd5132312288268cc1ad0d724702681c89f1731288644c8a2099ff2f8c63285f12c4d33f6120852b2cb9288619d8a2118f230a4a898b9b1056335c93b882f178d288645180ad067621342ff8a211056461c67e8c0717a2308c60f83f10fb21ef426896b71fc219c460a882f0cae10348404cfd9056228c19d8cfd172a31cc6689277105e2f0267ec0ad0f7a2efe35c887c9443227c056884d0bfe342c3568c2717321f64b5b8671197617c432b8d272c4e461c5fc4459a20a512a057c177291902b644c80ad19fa228c5108ccb2a26339435187bd105e2efc5cd8459248220ac057818b19ae33fc88a4bbf9996116c3dc882f178e1a8c4158cd704f613ac0c593049443228c67e80ad109a346c68c906d10d617cc29f86a31a6a51944158a21081a545417787c9248221f40c591152a3606f413989cb139249744c8894125822efc5f993bb26ea12ac6814d359a32116c0564a218be621aca32882b14422fd45e08cd1271a2e5441e86fd089a4c9a510c82b0d4621ac19d85ff0fb21ef47f088871a6a1b0c5df8b91089a2882836cd191a36228c67e80ad067621342ff8bbd198a0fd43ec927f0f7a10348418b8f08b249048a1882b10fa41b425f8cc1095613440de8faaa107113422d906d8f7a17fc4158fe12bb6330268ccd1b113e33f4056833b109a17fc91386c11a1633245e2927f10d617cc1fa840d17f234649ba89c913fa3a2636191ae9a375a8c05640af978e0fd435185f30676213441580af19ae113426887b117364c4c0c5951b09d627241d0961699ff09cc3d884ea99fb0cec63c9189015b22640564cf59322497437e87b12b8a4b02447c76323b521e636a8cb0815b0cec44780ad18f230a443c845f178e11845cd92771056335a43ccccb067631e442685ff1056335c2688879105e2f1c1fa844124ee2e6c4518ce519da2d843ee8cf51fc210348364cf5890e5172676c4692c6521e63de95fc815f31e42ff882b20e6335ca9184d109da4282056c88f10f202bc67e8c1b06765a2c42687d908be2e941fa9187081a33b423080ac99db1ef460385ff10563f8460f84d1210502b621f884d081a17cc5d283f517a20e2c41e8d1b16e20cec603853f0bfe07240ea81dd19fe33b4594925f0ce2305432b8fb11b023a24073816b015a04748df4ced974a2f441c5883d109a10341fa85f310d60cec603846d19da27244fe964b0d8655f2676cba517a20e2c41e894d2b6e54dc1e840af90f2223c43680af19da461c8e885f319ea46d41c688a317ea11845ca927112c6259c9b688b719b25aec4fe4cf58676228c6394ced90f2117c44740af90da213422f9187081a545484785f3015e20ac8d792630d86119467686a31a6a27f468c931499db0cec5d88c6f28c211845c040afa11e17cc19d845f230e10fc35081d503b6077423093cf0a7e02bc43691af24c61b0c23286851392273c8ef881d28964dd45b640af867617cc9e79515109a10344368b9f16ce20f41c895e124e2436c4b18a1519ea33b468180af25b54f3ea8a884d081a21b45d88be317020e3441e84672bc249c4b57819112c6252c9ba83d119da340c971c165025d423e22f918717e2119c230882b2d7121e6447833b105621e4b458c1b180e307c67e8d358f62134429f87d90f7a46bc36189fd139649744c88d35230921e6417882b067621344369187081a5454451908f178233146398cd117ea11042f9853f0d461bf493b9375294641cc5ca8963131e279443c91d705c24b02847d515109a1034436882b067617fc3ec87bd235e1b0c7f0908f0be628842208bb1177e2e7c4fe86fd25c528862f99515109a1034689906d144227f4268931593922fcc9ba8bbe9443545419d8bb117c631bc1c594a3107a4c9c49e8a210e165b4c1d2508f98d22ef466084412bb53f86a5284ed0a5e202269ac7472969223e4479513067634d48c3889f1a162fe463b8cc9184e2e8441e84672baa0644b61925f16bd34d62ff833b0d82489c4269187113e342c5fc8c771992309c41e8467072257542f9819108ba2d7c5cc925f0ce232ec32b8d352c4d223ea8985ff06761b04913884d111e461c206951520e65b2c5d2844f184d223e4478d0b2daa1ab42ff833b0d82489c42687d9113e124c25584a517f231dc6648c27107a0e44aea819116be497c3388cbb0cae423c7f093cf2629223e68596d50d5a1f043ec85ff067620cc91391af0d86227c63b8cc9184e3354975888ea763448408295028d5b1ab49d856d58bfe0cec36092272daa227c5fc8cc9184e17cc23395e121360644b6bc48d16bd5b56b6a84651146227c9318ce2adab17fc19d86c1244e122484d56d18d96) (ReplayFast.packedGroup 6 0xb648a845d5a5da17546754ff784f63fda9a6c5f30be232c212aca31145628544e2934c84a7094c0318254a363176c8d8545d8296591a9fbc961116a4dac2115335a77e1a4c2c752ff8a6e179a976c84d113a4cd283dc55128b534663c488828ec7542421547578cfa105c68c463d8c7a4bb422d92d08c7b02b431e8c510eae4bb43de87629a6321b4172853d2b2d1d8e056863d18a21d8c6228c0106722f6c23a92ff25d91d8e056863d18a21d5c056863d18a234c43638c3d0d9630cc36192ed18024fdc2f9833917b60e44436883d20f63124a6491db185e1d1c3b18c470dfa559c8c2507b88ea41ec4178ba8a0f721b41c8933712c61bfc41e83ed289619745bb829705d64432698d2ed015a300431e93f706722f6c6288475072220f442685ff112e312c6988671187a195c4178ba9081a0fb483d4d318be621b43de945d18661bac6989501142a28f44e4888313fa1f4461794c9189151762f987d5110628f48c196af2da210fc350887ca7ef02b4597833917b620f4600863d18a24fdc622847525da225c62587bd25fd50eeab28650a5ff20bc35c8ba910fa20ac23092ff188d4fde36793ce9a5f223461e48398d8650ca31ec0ad180234bc056863d27ee02b419c8bdb072217cc8f28c49107226bca1980ad06722f6c41e86ed0dde30f4b448c32a7ef02b419c8bdb107a2cbc9e7863d988a5b1443680ad109a17fc338863d18794f3e239839110da17cc0c893b10d1a285e3c9878f2216285a976c0ad189e4f3c4488c509a5f1b0c445463d815a0ce45ed863d19fe2cba31ec3910cae17c441e84730c7a34bc97653cf815a313c44e926318954ec62398391032256223cac7b30f294ebe91a8c32a71b5af46195327871a0b9413d84292a220e9a19cc0ad264e0ce4b4a8c00a58346746174d19988a30041fbc45b1a310ce619c92c1112e0fdc23293270d7202b462587bd105620bc6238ba910fa118497fcb7719fb1ecc43d43f7a582225c99386b9258202b442685ff15322a7462587bd1056311c4178ba910fa10fc2308b7707ee1ecc43d85f108ee30f467e8b2ea5d703643f491a5a34a1e841b041518f624d6c8c282730e8e0544405487b871a111ca25827b28751d5e44b8c4a8e971344a59918486734b0444b80ad188a4c9c3ab887b015a311499387570d7e30bc960938d067230f436392ea867302b45d4838d264e1d5c35f8c2f0a7e1a842f992c1106e21a49d78c470dfa1ec42688913142a49744c889c9273e46142b4856513fa5b44139827b0e9602ac2e686c318662ddc624833925fd4ebe4159326a71b20bc9934757a64e02b462587bd0be62a7454c92c1271a10fc230845f16ee2ea49b083f7871a0b9441b88690dfa1ecc13d891310424974498894726ee4aa418783a30eae1d5407483f724554e3643e9326a6eb44144f2536d89165ad2975d2eb26c320ac6235327a64e02b4627534983fa3852993c891258302b48c38c50946f064435290ed12ce477c45b8a3725814c56444888b0fca1bca960c8770f0a546293bc79f066d482635b94c6a3831f0419a51bf85560f72842c2ab2a0d33f68b586e121b6068c0aa8cfc9a2b1f0419b4d078dfe581a5e0c6c71695142e2a5850a974317c432b883b1a4e2852511c6b728dd26deb3c8a30887344149b0433b81ee036a056c0ad136e0cec21c81ad248110e621c951290b731dc64b85cf19c510e64db833b05de02b40d68457090610e219dc33b113e309c4db80ad114646fc611433b909a17fc68a86711a0e26dc056833b114622645d0951319ca32f45e387c90be2195c41d83f508820e341bf87dd1782202c90487472d5e288c42d4bc1997a0bacaf7837f0fba1e8c64c880f1016155429b94530bce141c66f952509e642125d0c89f114621342ff8d150ce2341c4db80ad230e1034a8a8ba11782110493b865708c241c25e0c9b71a0e2f040564ba19a0e5454426840d0bfe19c4b658bf917424ebc65d84670be2195cb5791c120f549de8df8cb697832f048dfc6b927ed436e0aa86e10c95345e36f95ac9a2b02b44db8d17177f1f242308bbe8ee71f1417587dd06fe203c40583370ee653da683c82f136e02b46838d0b835a4c4a683d51321b646fcb4b83f1107a26dc056884d0bfe49dc33896cf10da11142338391197617c432b84ab1a161f6467f8b5f02720f444a58a131a2a4ec468352779a2e02b28dfd1bf2a2548262359542a3a3068c68151bf936e117486d884d0bfe46fc33896cf113e2fe49d78cbb07e2119c1c885f10cae5abc84c91c192960f4409c96d6a37f436c05691b594425adc0d18fe0a353038412850db905e461ca89508f85d65202840d6c52d6e10bc7f0c79d1fc1346e2f892089a2f346ca894cff8dce50ca510d6c5226e5ada34dc5510d3526de510833b136e33fc22d845f113220ac6148b9b18f22f1c93b8cd68d371b9434d4d038dc21a6267fd513136f26dc8d4884d0bfe26dc0568a2108b6115467f90810ce2545420686c30dce227c5fc8bc519762d7c9d7838b0be2195c9a78d171a2a4bb267fc9b7015a06b49a449b7944210fc056884d0bfe461c681840d2a2a118c8478671136e2dc45d28c1517a217c432b883b1a2e3454993827b1056307a4dbd1871a0602b451084630d722134a8a908f136e17fc338840d21b6068c8cb8cff16da2c4c5c681390cae)))) (q (q (ReplayFast.packedGroup 6 0x230a2a7c807218e201416c8535164a45440228043006a00fc74e90b90e4a403c6c7816b0e16147c52482c30813039ca3443ad893e12cc82484ab213a12c483e82d9280a571474e816b075a0224040817b0312102478d90c31132012408692432172575487395a30a9e17fc12393ff11da07d40f689c31c3e3dac33192b10682566429090c08a9f1f74086816b0a9e09448d38905136a23bc47f93e32179153e0fa81ed1c3e3dac95883410a9e561aad1c7bf0f76200c40284ed09ce431c86085ff0062568c14782c3201d575624f84b3209212ac84e83ad0812225444d846106fe338aa02c0e72baa0c8c6c743ad893e12c483e84ab213a12cc82483ad2809575606e80ef01ce03841c490c11b1e387c1a088052b09544ea898ce7112a33a2a02c2d92b8a102c20a94051b1e0c8c0e293971046118aa02c84d07723a7416c940503924314aea8f1b2bb62184861521582d6094490a953cabbb14c4022804f01f22c92aedc10d02d6182492182a9048e42e40fa88ed008a387c4e1804f01f2198c288808cabab039c42683d91452189c43090c30c1219644dd921111ca4f2c00695cd2baa42e2a02c0e707723a747b5956f1e360f648128861109a05ac01c82d9218654a485c95d502b200b4412885f21de0a4486390bd201e098ca0255d5a1de1922ae2c18103820eac9d48f6b08160ee40eb8d8f01ce55bc78d95b7904e458a32acf1b02c209240f5824501b20d341a28341204a19548d380ef01ce43046c7941d2819469e086825127fe241430588ef217204f49f18627229a42f232ac10d009200e4191831d1b1e403c07382b704a24ffc482890911de230432a813c8813127c258907d02f63c6c04084b320920b64255909d234e2d840fa81ed1c3e3dac1a092b103924314204845f08c220ac5e38b9b19ae0a5413d900e881333aca89938519d20dfc58f840908c631e40d686a7199556b607f8388ab2f461426894a8902711344094c098a963022a72c5470bb616229c0c8af1202065a984c1ad21f947a617a93088d8b17e436291e8861b1ecc2a385db2d4a1f6c9c080ab0619000e9b0800329c95626362934085170bac1bf845d051555f629f89e6975f11242228bae99170adc6454bb390d62ecaaa1c51f2ce1131e07284c6a21f025c887474b90821d2a986c6b726194dde3d99376a78f013c9e353b38a724eca094c2bd025149ce3d9937704f649caa9bc7bf101554860b59456aa231aa4b305509856a0a72a81c37f2d0d540629a85e684bb1f2412e47838be61a9412a88770f061e1450a89c921e153c63fa8d0ea903176c2e0530f8f6e5202977c887226e222a2b4d2ef0ad10216042930e8ec711cc3b14e11834638428e8c6b923a103461bf80d0a99311041d154c7897a139a9a7c96123064d3aa5cc7c10fba53c2a51c7db0b894e0640685890e8e52e29b9c6b30d314d860b49520a69f4dcc34652cb84d6169a964c7b52cc948de3759236a58321b417287ad13cd17ae96488828b8f1d5c36585ea8aa75034ace85530b8d21ee3f4887aa3630bac3ee837f06b943d68ef8a4512ce22dc2fc86c711061e2c3464d19a3be29144b185f90d8e346450a4fe18fba0d7a642c5cf19092e864488cac90f703641af45058a0a19423b9c7db23611d5e3ea86cb11051ce626885cd0e711d2e3ea86d11105195e175835e86431e643ce880a86230c4419087a28c7b1bf426896108b0b02f42a6858e867305dc0ad40ad815a0ce45ed80ad0c7a1dcc3a58485165e21ec4158c470eae31142c28c33246a195a2c2c0ad0eae311443d882b188e18f43b9874b090a2cbc3668ba1185e472c2c2885325f1195e61e86570d92472c9604ba18ee6467443d474b90f61dcc22d80ad10f61dcc628889718961ef44178ba90eae31142f98869105621f462386a10dfa528c4f289a70e964b023abc0ad10f61d5c3b949af87da4e024c7cfe12d6d21ee05687730c7a4e842418c508ee721ec21f8773015a30041c8863d08ca118422f8b7717520fb49b0944a90f702b43b9882b188e1bf44c78c01072221b441e919b185e21ec62285f3142a24444e489e513fa4b2c36192fd189121ee05687731056311c8cd8c2f0f62300431e84650d7221f43e4882f16ee21ec5d44773815a313c600883d0c7a119487a8b2f174243d43b9843f0c7a0ce40568b2f189e263c6008391107a11948da8c3d0be25984b5786a9135e30bc9a7854b0d861a7a87ac98f091a18f23b9c0ad189e300441e863d08ca2cbc3b98ba1988a17cc35287628ee70ce40568b2f189e263c600883d109a17fc8da8671187a17c45d08b770ee62274625477385d643d462387bb234257bc3b94ba1872221b422591dd1742258a87ac39110da1bf450a891112c627948ee908f16ed263e0568c0118a2531c4c7843f072202b4230845f16ee2ea487a83ed26c3258c4a083a304f64d824c7d4c7015a3144056882b188e1bf41c8886d107a466c61787b109a2532462285f30d4614fc50a8911131e279444b8565230a312c2e687470f7a1f7440454c9815a1ae444b887d0f7a312aa63c0ad27423142a32c02328c91d8e1c8886b03224ec4aee8762a96b1f0440554b38a6e53daa46d1d90845520622591dd23b3476443b546f95f2224457953cf8d924f3a604c7bf1811384635b8e109813011401f96a1181151960398132a5db) (q (ReplayFast.packedGroup 6 0x116c67391a72a2e116c6738455087e0fdc5cb87b70316181467494af03422d74a54944d18ea10c40d281a90fb22c7c64a84bf19562ba45758b1f1786313427583f7172e54aca838033055609ac5fb840d10620fa47fb8cd2aa5715246215517a95e4b42a5ece151f6e07d478454af8c0a120c67454ad9de207d4701545d9c1a07d477f46058c0a1b3c0d08b5ca403226c62646058c0a21fca2e460587ee2e5c22d882b19a61814416919b1956363c63a46059056334c13d860489d748049cb8c4d034213ac5ae5201989a2fdc237918919d146762f89200a1e720c466943f787ee334c87991159056339a879c86f222a313422b90f32a2513ae23884eb19d1445622b8bf7222a2d74437847f17863134206844f07d211b4a2e848320d54456437968d28b90fde22b83f689d711b492b43f7a3123134a8987c9233a31d43d8887d248220b4350818b222a32ac13984eb07ee331aa54c6c30d9a563c64a519da33a5a3c674519da90246746735481912a3132a2ed5131899508e139939ea5b311dc36b8882a2e3111462648e18fa613cc37f88e1081e45c44ca94bd1449495e8c38bf6a49311a4626430d8f8e10fc22d8461189a30945cb944b071a0b9445d87b304f625944b1896719c249744988941116e0c3438883a7192a18348f74d19a8960e3468c519583424b6284fce970c1a427a8c8c6ed25f945ae2a39480a22f1bb48ca4f0b84c64f5c924447f88fe02b488b847f106a3c2a8a1c5f903221a3288bc82f21d720d46564f538f823d4a861c58903ba1632786c56d10112d564048b551015327e0568cae8b7708642dd47398f621ce250cd0db22d614ac50c43e5890e0f92642c30f01d20c2a630cc8518c12dee0b980ef24ad13fe27f85c0866f13443d887c128b60dfc175853b283e0cdc13980ab295a4e7a5a2d0c503f638f2282c6eb0a090ece2a586b7076512fe366940488ff11fc25f49d58a7e1f54b688cf5139511fe23f8829105e544a23fc829106a32ac23f8cc723221f64b5b8cb90be2508c25f8f0d21d6230c5ae8469088a1bf48c38bf72c4e59845cb86a92d7e31d223fd423097e11fc41a882921d6517478687af088a21dc51589c5220a1b1488b89d5193e22345a249d5a80a1b0ca198b5c897f20a4626447f88fe20a45ae888b1052325223fc47f105248d464a447fa322430c25f89d508fd12fe2f98829287220d4875945d1e1a1ebc8c881910d0e272c45b925d146a21dc21f844524c611945bd8f0d21d6423c8c8447f90522e5c86181eb106a20a4875945d0cfa46443ec8f0d106620bc3e09263192a309465c847f2626450c8bd8bf7232e12fc3608c750272134479149d593aa20a4a1c883521d651745d19422a8bb1a9465554398d9232e2a11c8292d4630925bdcba316f5501694786a522cd4f3e8f39638a6df21249e753319086220a969c77d10214a760d19306a46f17cc26886a30c21485643487d50a7a279c4b28a4126de108a8e5c4d129524e7a885c8690722442c8b651a99086171a8d3c8a119c14696b5e8cc6a32320a467090eb10522284626515790da0e4409c8849266143ae417882919cd430e41a882919554306354918524a621da85ec16b22ad3c36414883319a602b441a8f0ca04b1f748994505a3b648dca2e850487cb0f94a6f90ea9e7f200c3d14c438f7e46aa505c6c71886282a74ecc2b2396302a6c7c9fd295e4e7a5e7c6b721fd2f362a886e30d2d288e26e8a229777040c1c44a49804e0562479c5372539230e37391ae91171bbc8ac477b8346470a331c48b111519561c58a128a9f055437580d9090e09142a78655054a192c0c3808d0a5614d42e14655890e46422a7c0d90fd2041408191a4875b1d1c8c243ab979a476c5e7431d91e62494a1c40358122033200fc4b3093e12ac2588249209241f484e83ad03d6007c06e80ff01f2363c70f82430122070474e816b1775007e124951703d60b6401a90c101de007c86181730a420944483890911ca26f418e8e9d0a9e198c1c983ab02f61952331c1270242182c08690b91e360114928454f849205cc860852103d603bc1288909137a0c7474e890711ca545c04483ab0726049c96d86091ed6072486243ab807205cc1288909137a102c20a83b9109a48543318f1b0c160f6485c9025238a012c96990c6863b07041d593a9048221348b185ff0cc5007e16c801f1d3a21849d4401f8312430407782492a2e07ac16c803902d6094448289091216486c2a7801f2bba42e428d877b0a7214ac86390bd28460b0c15e900f204a0ea418e900a8ef702340218345201e409415b804b2375007ea8b81eb1c3e09140698f3f0a561914046801f0a0d153e482921b031207ac16c859501b2387c2e180cf0a560244046803f1b1d00d6124951703d60b6401a89fb0712363c17582fd064a039c2a790c30a6a454474e816b04a2241c90880b126c602442ad8e1f2b3217a22a7c0e703d605cca9582511ed6241c0e092111d3a02c40488e1f045656648d38f1a806b0924a8b81eb05b2201440390c70a9e430c4298035030205ec32a8e9c806b0924a8b81eb006a177429790b90ef63a740e083ab275256dc120477b82e6490c3059529021a48ec7b58f1b137a1dec48491a91c3d00d6863852502e602348a88045008600d401f8e9d21721c948078d8f0c161c2c52482c301ce) (ReplayFast.packedGroup 6 0x1ecc172838d088e512c13d937722da0c2c1d18c85074e11ac388851f058e257a489d5f32235238635d81e88cbb0fa432e488f88e6473243ed59109f118060f78e1e8a0b1acc5e6442b8fca172a19bc6c70bf243d49a7842b147a1e34441430d871a5232155c8410daa220a0a8c151198e0aac612830d16ba141419b8ce70d7209744158b9719a61ecc3008c7521e6512c13d896524ba4d6c8474601866e339c0a88cc70d7209745cb882b19a61ecc1868b5d0a0a0aac61287c7233620bc2a58bc3289609ec4b68965038a4974a4d43378c02054466383371972198e36f927c866f054466386630d6e31d43598cab0d420c345ae850510fa0cdc44782ab184a598492b488f855645c46124337992a14f43da82ab184a21b467483370e961f546708a41147a22d443b843f0892112c5e18b970f8233d44198cd290fb18040a891a48f2320fc4414663a1e6198c0c5830d16ba14140a88cc7055630941c684490c0210948c391b5189a258c5fb8cb9129a21f2331d0f30cc60c345ae8791172e313428282ab184a512c4b1894d071a0544663879d12265adc65c918717ee21f609c884907d20f423c8c151198e198c3ce830d16ba1804b5b8cb9189a495c1558c2508920e340a88cc70aa2152c3ce87a10f32141409c884907d20f444a5893f11424eec670827306fe52e419a94b3101d198e0a8869d198d1416155924918490c361868bc3128a20bc673430d82a2331c626830d19fe33a2186c151198e068c1558c2510fe11ac4898ce70d72474412e869b19722e5c64a828ba89643ec3a541518f22339c847866319d20a2c3658c9505563094626846b11c232e43c88ce710da17fc2f9850502a2118422f8b971786512c1c68963142a226c37e86ff19c2334c4478cda82a30a2c2ff866319d21b2c64a86cf16ba238465c830d189a0a2c3318ce90d9e2d743658c950bfe141443e8bf70dfe0aac61283910be6198c674879119ce21b44888a1513ca258c938889b172e466c4158ce10f920dfc63a815119a521f64708cb915d62ba42a745058cc633a43658c950d9e2d744708cb9107e0c362828cda85170aac612866319d23134235830d051632aa186c791105a339a145c79119ce0a2c45b89fd18ea1f1c41786bf178621f4415830d19a523863318ce90f22339c14588b70d8e23845cb882d08c232ac4fe919b18e9238662682ab184a198c674846b0f22339c420886d105e34645e148bb8722212450a47ad8d9a1a22331c663172e1eb429f854118ea521c64a47ad8cc62e5c3c88ce7051622dc1558c25117632544708cb9111a1eb2470c79119ce0a2c45b86c50d42097245dd2351176222c5ae48bb997217e414588b7055630940c894390d19198e3318c4c8f5b2d74b1c908e8cc70aac612879119ce198c3c78541192a20b491a8cab197217ccb1392568cc722ec6d68b5d05563094172886d13aa33843d68e8913ce25949388bf70916457433191e52d6a32543618cdb11c232e2744c7911d12339a4eac79119ce2754744c6fd1056334a6d6c2ab184a110c172819108d243b44b28dad1d124b046704dad8556309437f881b19b65aec88048bb855630943c48ff719a63a2467087cf192a36b445d90f388fe2f0a744c79119ce0a2c45b82ab184a27545ae81911d121a342f9908f905a32aa4eac2ab13aa30927fbc7912229275692f96b319722fdc2fc96268f231e445ae8945989a1d9c48947918556309462684690322244c222828b116e22846708e892cda32ac3c88b972616258c4a0918717ee251441a8bc2928b4eec13d90f28f230aac6128c4d08d20644489879118ea11fc5e1939912c6250406188a119c21efc222918717ee599c9dd491390de544a3c8c2ab184a45c4353853f051622dc1558c2512262d740c8879092271a9c4a285f9122525164468cb892270a2c45b82ab184a1b1464a8ff722ba4eb45fb47918d121b0c366915919291806a408ce8886328cc92e9376866f224c674428b989a0cdc673828b234d0cde2188ce9066e0a2c67089eb05563094436860105c21e443c982e5172e1f24416846104ba32ac8cd882b0d421ae463a8cd3198e55d44ea91850be6272c4898c950e925a644208cdb16ba141465c4601886233a419b896705563094626846b084611043004431886231d44178bc3189a259c1558c25128a2d7423493990316064495e8cc6928b259c62682ab184a20bc5e18441091a461c5fb840d24e2518c2308b968863495c4b38c4d055630944178bc30fce49c45cb9365077210341f48441066e251441684611956518c24683a516ba046c6768cc70d7215544159562866f0aac612839117ee0cdc8c38ce8866f0a2c9008ce085170a2c6738c4d295220b42308cab04ba466c41586a118ea0cdc669428b989a0aac6128967088a0a2c8eb8bf710de461ca89428b989a52a44f5843117860a2c22e908f19a510c662694a9055630941bf87dd0f0e0b84222886f0f82251451a88772a2652e440791870a6e2fdc9dd8273066a030ca7b8c752d7a10c2a57c6a710ed1e5637e886d05ca1e52a54c967172e0aac612927117ee461c674951308d6512c3004ff788ca539a6d6c2ab184a119c2348bf722ba2d72302c6df241113ae16e841085574624626951308b60aac98244318d4e331a155c2ab035a331a1fbce4903ea36b2155cc4d2a2e))) (q (ReplayFast.packedGroup 6 0x2a8629e87cf0b412a5617284432d592a4688a915c951b14742694a8981c603a46a14a7f82d204f253cc5cf181d29be7d78ded0b323eb2535cd1707bd299e00c805124a1298e072859901a529861df953c94b71a948b395188b0b00ac2a6858529f616423b5c7bf0fae17843b5880894a700f42af851b25cd20de0fa8d388f9322740a846b59146054203ec07d20ea0e84746445fa192388c71485971c41104e2b0904e80ff3c345aa407d87363a6a03dc7d7192901e61c59370808b1a943da916713f9010e26886a90035010617a847b28f900fe23a844b26b5006e99c925321f1006600c92831046006c00c886f2a65006e00d8ba114b62e8400d8a7f0f92294a00dca6f003633d4584401b803600640a886b502a2006422f8a950f8e00640208151106e104c3d986fd14de00fc022804305ca0e3435f85910a76151c7c2886900f601e403e807f15222a342f987d52961010e020815100fa01ec2098393082a09ec00c804314c2298c1fa844d1fe9298e03e807b14de01e403f80ad1521298644c8aa914f1104e209882f14cd295e421910a88bf1f1c01f804508bd1ad644c8a88808320ac020801888bf152c35a8590882729bc67a401b974220ac00c801b00832bfc44c8aa080370544552801924de3024531807d00f6295c20980190082010c00d845f076d006e268807d00f6104c5308043008a09ec7fc83ed003629aa531ca6f003201ec03c807d00fe298c5664a5794de423c52b8acc94ff226400c4a6391322a4252bc82b1596006403d807900fa01fc3e4969508fe295c53f8a6315223e16235946094b71f2452d4d1786860f82530c89914c12e865848a6f17420062604c89914a52a5644c8a94954b006460488991549302644b801895eb1b1c9a04aef85ca110c2114aa988b62aa2514c2f5272e467c158910d14512b96a7990f894df00644169532803329bc00c8af494970c1c7f940198ece00645254a9b9a2e46d200cc01915352b6e3da944c95a708241008ed8958f37f41028dbc9503157c1e34019904e00640a886bd113e2bba52fcf8507423ea200cc7e70032221a00dc3f107ea297a00cc1eb00820114312928d104e462403d807f0cf207ac00d80190dbe06d4b374a6facba2bd45638a6f23122a02557c1c921f929be20b807b00f21d9c3f38adb04be461c93e96b7111249ec232843f1536208c5778a6f15a65984a8888a10d422abc6048ae495b71f9c444846524fa1b0c00d80190ece46240da918700f601e47e6825f15b629bc540927b2cde17cc0c88391087e1a84a7786869f9b1d9c5254e699f9a586c73456658f960cd2b2ed08f158d4d3e3db934e9817024406f8c0b006945f60d1917cacb35084158886307c547661c686a90f6a4762b21c4d121f1476622491d9084954ce0a8889115dd4daeb2c8a3714564daa3e4c46105d61f24a99540980a6013c3d0879d06c9267e1e38599133d4fd625c806f2812262c2ff93f509e958ce07d9632a98f149ca6356338a5216c42f45623a76a585e9e993f2aa8f081caa3531f83da059498f54cb8c3a458a74dc39f1d3543363d894caa19343248688599219943262cf859d219158464e194d6a7134e24507560784c6019c0328929123a27fc14f955b07da1d72afec06300ce57f409e55ff897213d21dac3b5027557f647a898709e957e628a91baabe714648dd55e5920a09421e2c3c5117919be07c866eabc3067405c55dd85ba4712506c259141a0dcaaedc4ad2325575e0f695d689c707bcb2084e2abaf04449b055d585ba4542ae2c5b1224556de49488dca78b19fc31c93c4ab47112c43b53cd90ae0542635c1792bf1302e9e680b0966b31ac6058191166955d64de94d6aac7039c9fd552d987e3372a8bc5352a59544e0c195d6924f249c4ac54e782ca0942a71d2112a5d535e32d80ad0cc152a642c8150a937024c07480b0a91b1ec4a55474d81da1d32a40c56101714dd60879374a8c703bc128543980960af445e53ad844605729bac16b02414d96027805306c94d6e1c8934f85ca523299ed2c101994b16aa392c1a436241412752bd8112022c2055269a4d23142938c2d92a1908961129120a4d34e146755257a6ee4dd4a255249a4224d8a860c7af218144c68988ceaa38f05e48e347ad8a821eb216fc2a505bd488e08191c6a40314e42c951fb871a11241d151d1871a24428e6c2d3051d471e110825ea34f0e34172827b25524a441d151a5873a0e7c804519b810a45c629a85eca2db327c0a8515daa26314288ad3a102a144063cd879f101543ee0738ce982d6093a2eac5d519d12e860568ba0a1eb02b461d50f38a6a47ea847c0ad02a13fde44a8cac9d1320fc2e34dad9896224c62745c98f2e172268cc1a129c533d60568ac699cf1ddc3bc808c99c31e5caff442b8aa210aa66dc7db00aa013c2a391c699a71f7cb2b4cc78fb61e642d48808997314ac29a85c099573f9c3968fd4835f51cc0d78698992b1da439e4c7580865792469c60911a5049629594e10c8a00bc2834013824a004c1404c4d908611bc934465180a201543284c25a58a033a5fbc89f02a1150e2a1868c95232a44549808c979b0244b214bc38ac216749e04b9787860a7a5aec11326792ba602a94d693ab151c2bc84bd0b89257e1629222928b428474c860b215d0c2e51e8961147e2504520893124ba) (q (ReplayFast.packedGroup 6 0x21fc6d68a910ed252e45bb43ab8d9e4e5444985f30d4a22448f7935d0d0a062c0c887850f1621dc5158a390f220aac8898bd5075630d25eac86f187a312443f8a91254a36b21d5c3ab17be2f545eb92a517b90eae9cb8c2107562ffa9cac86f10fe2a4441286cf08ee11e423286a510fe59c451589c526ba062cb3c9395179559e69cb8c00ace345fc8fe4019809e0062b37c4b912de25e4a1384f6abd31454af4431986320a36136828ca21f1664887948309ed004e0b6839f00255886080852f2c41485e0b99216acdb03ec027818911e54446135834700a614cc38e9111062244e44f8549d822e5272addc0ef03f215849a58905120e23bc90893df2b7559ae08695baa7cb18cc08693e4accf061c339565d8aa21acc34b4ad383de2b4a8abc6fd0be2455a6eacdd51e6e07d4759526b84f64aa4935939ea67f17c4424933e826b04d494d81ed03ea37925e0cbc1171d440e1c69102ac8303e4046487990f22d8465e86c9199558fe38e94a6ac5720fc96743e380a2014c1f1510387162f42836c05305a202326c6d4c720da13b26c4d1032a35359e6b38d8897831b1c5c64879978221e45a84bc18d9e2f026b5cd8d1497292c18183091af1292e5258d6a95cb111c57249e9a6be27a487c4a7994f2301a7afcf5f0ff21fd47bd4f5f9eb21fcc7af4d89a00a0c146c45625860a362a9b2c7f520bd495e3cd879726c948be3a4925695cb0e3492b944b0e8e25944b1886524ba25041f38ae49913322491754ab871a1ec48c284d113ca52ac88287930845588e76181f51bcd431e04580870ce5403e85c90c70e16403ab0ec70b0a3e4e42b0dc35325661e8ab07c5550aae00caaedc2c52bb548c61c68441084528a6040840a942711b41c5886b0bf204e4509894b27050d962689231273d0ac63f182f508f60ac49cb8a292a0e02841b25371871a4dc2affc89b1b5957e63638cc8829f0ac40a743a987520a32adfc7bd0fb22022ad3c57909c9568e01b80e92375492e3fc80f10bb128160b48661249629fa343c6ff09e628121dac6cf0d0d0c7601c816b01da22ca007c2b9063a2364066800d001e0ed2ad0c1830c365872acbc643044602baabec1110c621e02069c59d01a555e644c8150aacf037cb208034aab3071c87f414f8fc21d1428080d9090e0d9417b82f30066053cb1246558caa28f2a99c5290b622d325e9c81f08490eae2ca83ab17a5306622d86c097a72f4c8cf8c1887571da495583aa8f231f443c855038dfa0e841cb95670e2153eea6396910c9153ceb0795bca9df027c062526185b60b3493054e98a6e17baa73c86b2af953263b88808a98b1e143425489820217a2a3ec52f0bd151de16a840a8ad300dc01e86a30a7e1eac2b4929088df11bc2e352918be658fa879c3a725220c3a00cc01921e5339e00c8ce684b7006412d4ae980322ba20d7c019035d153e00c854e850b006414245038032140aa2cc0192ab1483e00c947692f700644bd50df8032437a592c0191649463600c94e89a2300646884ffb80323fea203c019080d460600c920ea28300648c6513980324602895c0192271414600c91409aef00648954033803200ca046c0190119104e6bb841320ba157c82844138ac6104a6bbcd771ae615746b7544d80e6097a6b3c3070606359a9fac51327e94fb61359369863e59428f0c0190a6a47829adc16702750a2604585792b4e0a242764b7b8a422dea90cc7c124311e0e43387829efb01347be4e29830a38a26a1c2bf1a854c7e088931e807f1edc01f534b81ce539a186c44906190cde4208336a66b1ec4b35421b82e2086a505c84114152a862e78aa0a34f111c8d353278f6e568a64fc899193d089607b8224a5b31f5496c4f0b856e3c2a50cc6e114314be63d89596a3971ec48e552c9888e4c9a946c7b12b4104860b18120974303ec5d052838a2657fa514c47b145117ee15b94588a8717ec2a1442b8dc610aa01ac0df006949ee36f8650a4df11fc9b452538302060c432525190da522290cc7dd2a0504a628c8128a36b08cc99a425590d609528b3c38d2991457643392c8a23f1eacb155115803214e416d920ea21b4fac90e8c08824304340904a538abe002c46680b3000e004452950f588fe55e27bec0ef2bf10276080959d0ade0e2404e94cc9e5f226487a4e399efa38e41008f2ea21707bc6e64897912e0542867ce3303ea3caa864c895153d3fe60fd81f71b9d3fce57c8aeb953e225444c8af310462baa7e6d2f913f93eb63df854723553e1688f87692972289a786c2632c4516fe2df85b90f45056611d81589d37190c9944e29aa4a097a711d21929ad38868478b408ed71efc03d92892502530c3b5833d2292533258dd2b301b617b42f380a30fba2c6a479c01911e5351e07c80db0a8e561a6a1c30527da003c13f4d39a1de537a1e2c03707891e060f6813c89c7038427144f591b6261c067801109e90fee0b6839f07f51c6e25c851309ad0ec616a83b126d21c6c3c095bf0fae4d2a68bc03701d622fa67ac2d5075e531495b4c958a3600f40778171117930260fe8250974316c406d4b4983062c2623f813295ff186c0c1853110c219ea4f9c4b709c9101620283dc8e5f192432681550ded168639789f30b412b3600c8d11100e439a565c6d10dae2d22333c1710ccd2aa628d8523219d2a9601c80371a8d) (ReplayFast.packedGroup 6 0x3dfc0f68f309f8707dc0fd8dc29e573de40f68f2a9f133f0c76982031e8536ee6dd83051f1139f673e80392be5003e0b3800e97bf08b4acf43bb87762f7c7434e95813603121ddc4631cde2ea203ec46307761fdc03e4e73835a55521ddc3bb1ce52f7689c8bdd1d294cbe76d8fe7040a3d2a19cc113067142de73983a1073a3faa804d0b70e164022950cc2f189e1aa461d528780ee01cc3394b3d9666173c59e400f8786003a93bd1b70d221b9ca9d81dea36f07a40f39155830e57ea817c049205d433e298954ea0ff404c77588c09b2300f401b8d90a0f304d47604d99a19e36627aec17d2d0d3bee77d81f903da3d72835c325250d36666cc8c0b1c6510460c48410a097022ca22504985b636a27dcd5e122a919e60c495230cf1128e2518fb8a07b0c5480cc3270f45401664885cf18dd2f7e5ef8fb89fdb11fca924e478f324cba3cbc79724ed390e7238e42865714ac2864317862e0caa615c7cb0b1d300e6018495095a3f12601d049092e3e92149c2e528d509b6136829296e72844b638c4e877728447f68c2b16e60eec60150018fce0d7a7f6ca110882111c5be4e739fda40ac1cf8e7680fb01f48008e729dff3bfc83583c920313e863cc96549f0f1ea43d38c529d5305ac8de4e95898600ca730c16b1cc13a1e7c38fa09cc305c483f4c379d5230da72dd51d20d1297e52f8e5b1cbe0e6c7304e6f9cde3a1c74a839f2009406e0f0832303c53e4682581ff20d13c3679b8e5d1f2e3e0c7868f909cdf3a1c1ce839b1cdd39961cf94709b7736ec7324ffd82e246da743cffd1d0e0e8483741b5805206d26a6c039007a00dc6a64f81a0363e02817c04d2d153c7628a851b1e39390eb6a8e4302ce397a811c04d00923c927f7d4292a193e1e81e8fef1f0e40ba783d2a102ca05c477787f71e0d36466c88d6e8017158c005501b81da5b2a7c0d6cb01e203a46af4f358ab23c0601595a89d8b3b140f681f31e693b1676281f91f012aa628a8aa89ddb3bb483c8f190786408a776d01b1e020ef4776501b877e0f2480d531f877e4c7a0dac02d03694a860b281711e013ebe04b968896d32eb41b68b68828f03bc0248165028e4a827c9cb1306da2cba506c4ad14193aee418915a9bbb37740fa8eba9b773e4c7d78f431e1a3e22253c1fd1b75128e251906f094e40ba7dccfa11f5e12847dc508d807a03bc8464eeb80923baa7b9cf2503da3dca77dceb303e63beab6fc1ed03ee07e47b54a0d81da283276eceb31dde391476e8f0d1dcd391e0b58e46a8cf043c9ff534b8312576299ec8ed13ae1aba008c1f92695002e005946700214b9e04881f5267936466ca87f71b21004601e88c1119a158cae6801125cd5a86b508c4ea8cf2334a33504da09a4154289905aa09b147c28c904ca32703742f796caa11b146c8c9507f9cea1fdc7464e4185820e7c72044a3894612b481e4d7f9e02423483f8ffd1afe42247b0804902ca147c16180e70ac60f12806c4a307362ea27c3c4a3073628445d64eeb809a012c775483783da20da770c053059a023276fcee11dbe0e8477f4a5f94be0e741cf8f86a00340041ce900c9dc30e741cf8ee0adbb1af435a56db9f423d640f68ef6adb335740f68d509de73bcc2af8ef69b4f0bcc17596509b4b36946d356d783ea3bda3e4c7c916bd4fae04893eaadab05b40b581631d91590628d84d69b53013cb204da59b5207bc0f68da49b53390c1008da8a26f14d42f74cb3a26e32ca9e2c20527895b4e3f98efcad9f38243f98e0aad9b35ec3f98d72ad975b2c07380ef1ae55b2e6ae80eb1f415ae6b5c8deb01be357233fc67f0d5557ce83095f320ad5b1659788a116bd391e0b881651c8d5b0e02780f501195aee7d087f31f4d3a0674087f31cf939fe73f8dab0b3e39eaae9c52f2ba55ae607380e11a795ad62ad83c6a4a322846238c01188a2cbc61e8bdb0dfa2124928468790ce22846178c49187a1a1c61956ad953e228457956a3905a1ad63e486b5189d5a8661786a718891d8e4508c2f187a31145ed8c010ec62cbaae9c1012ba5395e05081de9b63399472b81ef1b6157fe2549274a4d31facaff9268ab9f1f8cb2b4e51989e112c5bb4e4182da573c2004da79b4e39440fa8e40814b0bdc052835e926f173c6194373926e0dca772c5792639225e44b8d57060a3b92b4bc0550a4e0232b4acde12d1f07d475f40b9860a02e2b46d18726515a2e0238dc89a77038c0748d3aad134b0406755d3aba609927e0c4a909663f02af9c04d2be55a1e08b815aacf304042f75671845a465aafec64702bd36763fc8d9c912f355ca4d8ec48bab1fac44b85d49d571fe4755547182da51c409354e58f7e53929a3c6790cf6189c2ff9035941e4d1c123501d8ab617fc47f47138a361c4a30fc7230c3e13b280bc31f2b39404e80b9013058e0ae480e5013a02e404c15e9034a02f0aec16482c5202d4e56a0e80c4a62f50b438d50ed8c664f8ca2484fa9e7712e4afe4de98fea3b126e7c7f51bd130d66f78f3b04023b2a569cac715a607b40f98dce958f30d45698ac6986b374c758820f1e91294e28d8a5297ff2364aef44ff8fca1ba427f4bdf894e12b48374bdd89ba00ca5ebc191138a441498b90ec8ec721242fc86a70ec52f560c2810511e51e2e17587c50f450eae36786a5272a0eac45b8a3514864b1c3c88c4910de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28445b4458d806e2aa483f89a10ba5128e430882508fe171429590ef028616341a1915b0f962cf47438e6f0946359c5b24b3d9fbe5b143fc96cf0fe607d477e4a79839210bc2c78c2b0f8e1c4e23f84628827209c884841324ee104c41383890e2607a2209d323110a028c2178bcb0d2a11fc411846320d64c8c051842f0712209c5e586e30d221d9c88492b1104611fc23182fd104a3b9cad886c30ca63f7c6c883c52542461c2098e0909665b5c6054413967a29e4209900518be31925e5d323014610bc4138767071256c40e4847f104621842318dc7244e0bf41a48343230e1d8c6cc8fda8ec71d8c3f98bf9212640a41e18f32974712ac93a4b6ba62a222434894308713028c413910922a90c4e412858709d211fc01795268147028c3f58eab0ce2431c8848c530a6a56bc8b886732cce222cb5e85b303060c4c41187eb29f215f406183892d8a36946ea81351b76523c306836d18750c4e75586710fd64424629917111165af498a85350ce6060cb3381df0b6656bc05185470fca07842bd87a3085a1a8421f882308ca44b486386c30626461ca43834f0e8a5b146ea8b6b06da22845cc4b6b98ae2dac5f08bd917462f2a62bcc010722315a6b9c54b2649314e05193071d56431c88487eb0146314c06183890ce2208c3f388890ece461c99491892a761bcc6b988231b39314e3b380a31d564424a9d8c530d6e1bcc33888230fce22248c393292312431c3f58de11b3a35ce2de83550d721f0c9008d729bc30e24a4396bf0de535566278c33188a501461d4c579892313c6228bdb1876211c3c14c538b0e56840f04bad98ae314c9178bac942328449284d3b81da34ea61bcc3703c53186b639274986f078406184628d0f1fdc7e040a39d56028c338441d9bee10740f7968e883b37840f68dca864b0aec81040a390461d9c3f58eab218e4424192838905d61f9ca9d80a31dd6060c33985391d56028c3b391092a760c9486387eb07121f9c175918726523bac0c18ae911120d0c1a49189226e1b0c77395c7104a355437196c51b76318471b8df709563dcc61b86871802551420e8f7a98c3401449b88a118c2134463b4937926e30ba777cdff1e96080476d4d558d823552775c1e303be1b04193868f0f450c9641187eb1d56442489b87672a760c940c180af0ce614e46b9c8972d890c9642e80a31d561d9c19286e3221249dc9df87eb226e54ec7ef8d732d893b9e298882509d90c963f59109226e54ec360922703c602bc1924dc78d82371a76ecb7708a62ea2755c8272d450c9619296c4894b12ac2528f969cc322143d14e379e1e385c1008f64912f3f7c7af81ed112e38ce3fc96d2912f3f7cb6d87f5112d37ce9df8d9d9abe5b126c8d6cd0fea36726bfc7f51e5920de2dc95868147028c41b86709ae732cc3fc8716906f20b441b4c71a77e0782637ce810fea3aaa41bc6b50147028c0ed8c7103061b0c32995a1104e4a1c86391e1104611fc0e681d722c620943b39189230e1f9c44483492d8a04d46dd8c6f0aba20dc6fb4c6f98de31946038c5f97c6455c62f4d55a44e4c541a49078906f15742b188371aa931c60518c71030614d4a0a4c71904e028c3b380af0306568486391090ce62ba428892e90a72208c7af83c5039a075c9138fdf0dc631c4811847f0d3a35cc9568ef89ae73f7c6b98d911f02060c099882510c200b41488f07096635fc6eec2c5237931c62098b3d18b6319463881ed09e63bd43fb8f2688271fe42094dc7a44e0f161e2905c9ae7104c7ac8d7325c63bda6ddcdf31bba07bc0f68dc69abf3754a358f431eb65a52659cfdf1ebe07bc70447179ebe07bcb6743259b761fe47958fda81471d9c41387eb218e442405196bd262a0c941a483892a76461c99484610d82489c83c4325904e028cb5e83250e27208c36046b98b72461c65943259046209c05196bd244e1fac88491370ece54ec0f083250d7238cc7ed8e371ef11ae642e83c58ff2419a192d40d065e0bac2df40a3904e442486387670fd61bcc94d868f01460c4e1c4832506261f9c3d140a3904e1d9c94d81d50de61a3c3f585e52212431c0ee86b9078a1c4c06d91870fce00ac0519329111257c43d1950d06aa5b143fa871710ba225e8858f5e8e2f1fac7ef853910c6164c38b8d5e8e2721747ef94451ebd0f163b38b3d104e4a6c0ea87eb0bca077437986b9218e1a3c884968d28d6036c8c487e7005600a405188892be255ac3d183551dd6225c29c88630b26390c38b87130ff23bac1e28f511eaa3d3425882c121190f167758f8103da5b6478e8ee71dde3bcc15d83c48e27390c6a687f91f06357479b8f971f3a0b0438948979a9a3e047ef8f5f155207b423f882510c2118c1488e6120fe0bf476e88cd0fee225a77ccdf71df25a5294dc7eb0ece209c88490c721c64a6c80d8388a537208c42e929aaa1b5b6cb62546b8ff2375294dc8270ece438c3f585e51fbe3d7c0f093bf253651167048e3783de5b12704ce090fea38da94dd3bf0fd6179459e968d1df33d6c77c50e3a21254ea833c7f320cd417682e87f521c53d6e0f781ed0ff2372a7a1c7f91bed37566ea8ef99df207bc0f68dbe9df337ac1008ec69da746242314dbb9df255247ad4d5f9b76357a6fbced31bee08047a1510b83da3cb283cd6c5026b41e409a910b25353f7e7ef96baa273) (q (ReplayFast.packedGroup 6 0xeeca1f86271a761e042ad8d5a8f031e046ab816504a236fe482890711de48449ef813c9ab744dc2f280fb0dd608fa1ddc1b5077607747c043bb8776189c9fd8f5e9a77189c69d87809aaf2c24719812e8f0335443c093fb1ab11e063c087f51ab51e060b281110f0223bc48292049aa335443fa8d569a7719a40da86271b7e059469d95631ca6491c5074d3b82ca1fac3138e4509664b9c69d8e711b9d34ee72281650fd64b9c6e780fb0bde1afc69d4e4582ca04443c088f111de4844482953106da093a6dfc665036a1fac5848e33025e156c89b85e501f6165487e86c108c23e4c722870d1b7d38ce0b58e450fea393a1ddce33077539ce08887809ce348d46cc4e6f8b6636620dac1b50d6a06d441688a29c7f1fac8cd92351b41225e7ef8f5f112e07cc3218d66981303846044a5381d6294a2c2c0ef221902f605e85848e2f145438b470d82d61c3271bc029243137ce78a958a9bcb03aca4040b981d202e2569c18b15a53736435967e9b131a8c6c44dc7aab243f2069c0e501a536960b9957c8f0305943c04acb8d962b2a1fdc2c107f5366e15b93d0979b218c9a54b458a5e569a36cc2b70db1267e3ed916a87530b541d447c782f2488a001c169000516863e985a08e2f03ac4cf470d81ce2f32142c7cb050916463d090de8437242410d458b83f207f46e644ff968a3f92189cb5f16a21a945a041b5904639c40da81d70cd219940da882309fe21741898dc689ff208c33487eb1cde1fac6cd9235285217940da8665104619a423f870d104a549c01682910b223b4a0dac4ff038a06d21e2c1f303fa37920dac8230b161a646d284ff03a206d471b93bf10ba0f146b38f5f0e2e58122c5c4ff038a36940da84ff0c86208c0e88d9b246a37ca27fc4ff104639c227fc4ff036a1994411885d1b8d13fe0da84ff2d06142c3e344ff836a50c433286691b4a13fcb058e3f0a8e162c2e24e3f904606d4a188e3f110e49a271fcda509fe06ec7219189104619ac6d284ff04be06d42c394550cca11fc41284632ae2599227fc1b50b0e5154a1886650cd238fc2a395ab227a13fc3e3c7c724d138fe0da85870cca50c46d281e1104a2174ab08f01085e222437b8c8d1acd06d633487eb104639bc41187eb1c7e208c71b8823036a39c669a9268836b1faca148da50cd6525c0f088230cca11fc41281b5231249a20dac1b51e02118c14895610b2139be71b943c9c8725b437b4e3f8bca38de91a92689c6b314461986cb1889382630e8df788fe458a6f4cac915e61a9456e4de1904636826d2cda5105a369433286b49b4b22346cd8da182a23cbc8b64d9da452313a6cdc82324d1366607d91709147054484788a3187516463e58fa10b21364e47a88db006935fe12e80c3244d359e8b4936521c934ee5af889316c132ce37a8c61aaba1be262fc5230eb92f065e08b9a98a7314c8708da10abe43520d8c9f1298e06c2601cc03206641f424d8fb298af0d641a9857098a7314c6c9855d1b35314e2b0856321a130ae61580ef01da417a615cfa501e23f721bdc37d06f602325ecc0ef01c238d25e5c1a1035a1bd25bec2d316f92eb674c8e8b073639c25d1d60f0d392df623f829496d72dac5b7d13903e607e47604b6b9e8e3b5c1028fe48bd314d42f44b698af251f2386c47f104a549c01784e8884b21d4212870c8ec704148b847179fbe3d7c65987170fee1d8a5a4c57d0bc91296aff84a4967b3f9c6ff859f1fad2cce762932e961337a47594aa9a0aa1fe48694a799ebe3e047ef946718dd17a607d85e8884b279488284249423165caf449a1831219ca447c57503d1221669d96b8894b129493a476383e607bc71f46b99df6566a03ec07d24f9163629a8586814752b47cc407d80fa028c08a81830b1a2c22343c1151691163630e807c8b030a343d144a393ae23b2209d18705650eee6bf8ef680fb01f4338882d00fa1ad21dbc7f30ff2411203ec86101460eec3f5807d038a104c1db885d0fd6028c29a943d0dc606e444587e5111207142329679104616b4ad89693104a209ca12867305c210ccae180c3069e31841f08f87094628445d68c008947523c5b28b6f061a2df2209c535287a1f9429a847f104e5094863831887771fac03e8535104e19cc0c4910922e21f94371888b226e151c8969667218e028c1dd9189230e3784a1781c910462224232847f104a21746309693142230045d68b7c87771fac03e8827221244dc8b8918910460eeca438712877740e48db438997b6223c61e407d90ba01f204dcb4116be1aa4599407d8146104c0e38827218e026c051841307121fac2c088230dc611fc41288611ce64c340e295ad052a0eec251868700f9160641390c70ece026c209838901461fac98a846508fe208c412886101860a54ad681c5078a523c251836d2312461c4d0807d80fa2ea2251ce81216e31845d4409b8146104c1c481c5104e44240e38e9510464c8c442809b0d2a2184251833f2031128e7ef83c517464a8204dc3890ece104c4139323014607140e38823013656c46e39227202e0d0c8c4918708fe21843b190ad211240448068fda88271d9c1c480a32b62104c2ad8d7316d611944428827218e442453c882303d21a44379859523123c0423f882510c2390c251834925aa0d5435c8f811b22461ca438581052a163474389a19cde) (ReplayFast.packedGroup 6 0x1d4e69a81c9131d16d65ca8c9316b616d46624751832253ca398c7af17211c3e74e8c1c8e1b1aa463c46bd91b643fa2dac7b7097d163e3858c8a8a934ab4ac34461aa823142042c5b5105a0212097c5490b1d02163f5812f0b6a118441180848d73061c8f1461786f61c4a2eacbf919aa33747f48b98810b439c04291d30cf516d609786b52d5a49a4334866b06f611fc769458b87d22f9a2a4c5492bcd161687e86c089eb152c34f44a7867e0d2c3d14409ab02162c79881f51c7907561048df0836b430c360412f836a075409743bb8a2a4e2218bc515221d04be0da81c9036a0c5cb6e84090fd604bc18b85392c8e021c3bf817d0776368497e87df23ca1904a0d83551abe3882204c3171c7d0eee18b83bb2dba06d21ddc12f0a720c5c3f59647010e1dfc8c88da086db025c2c243698972144c27c431790ba04ba136c98109f1094e1268df51da208047a0424d849a377c0fa8ebc849b07bc0f68dc884972b4c563962303f2129a097c7eb0496094c2f29235036a093409786bd0ba9094e0da86bb049b092c09781b50fd614d404285ef233648d435f85d4849706d41258617049a07540ee81eb0bfe072453c424d836a092c09781c903aa1af4126424b825e06d412581dd03b607ac0e481d502a202b453c424b836a07540da812f0495093644b87c884971d4c710412f836a075433586650cd206d43f586270776190c322812f1fbe092c0ed87eb1fbe50fc2ad857b0ada15d44128fc7049a094c6ae8fa71f4a3e7c7ce8deb0b3e59bc46683c684a734ec3fa8fd71fa237fc59e928312de236491c424d9fbe1fac6cc80190b6a16541268fa71f3e3e74acc84b92506260c4bb95431f0611fc18b826c849b0ad45528d3b01d21fd47368fd71fa24a0c554898302da48447da80b905aa3e3a097c665036a1fac3a8812f0497179441188da825f1fac33481b50ea250fc1dd86450c86076c35086270ab615ec2ba88251a9a04bc129904d06d2092c442886108fe0db427a824d20d207f4705424d849a102227ac16b02e239d2204c04d117a01bc4bb898b0f010db682981fd1c09093616182c92026456c7f5424b8c8a41340f588250c861fac6cc85b523b6092cb0d8f90849719ac00c82b50fd636642ca86430c8a0da4334862704960db412695448497092caa2436d809a353488e88bd155248440598d6e86d307ac82c81fd03fe381c3f9904684a7353432286430cd619a442687eb087e189c07684b30fea1fc41298aaf06da102428984b909ea1ae41b482b9057e4d8c46688d112de25e44ec84f909aa1c3c4f289e113de28c4398887711491ae6289804d096603b48dd890b248913d66d181fd1a89102686b81fd1c550db66cc80190b6a165415a8aa903d6435cb0d81ff2175094e0f590dd03fa07fc71787f3217d04be2ad87eb0cd206d43a8943f0776191432181db06da04bc1298d7b01ce27cc72d93c11c15094e0da81db0776190c32287eb0cd21d44a1f855b06da04bc2ba904d0c4e094c442840902d6352473c8e7f1b5659bc5ff4409809a35342048d6f1af234f425c859f09ea1ae44ee825711361b6a204c251120a241c4c0921112ee0f1c3c08e0484a719148268d4d0c8619ac3f586271b3200642ca82b504a610240b5817110c239d2129cd6f1af259bc48489db0db6226c1294409809a1022097cd711cf605ac09781c91ead0db62ba855b0fd619a4a1f86450c8619ac31380ed0fea23ec4f9836d00d605ac6a78e9f1b723abc25c859f290a577a1b6c7f5096603b46a6836d1b4636546a285130b3e13d492c436d809a1fd4259870d1666144c1b68db90b3e3aba1b6d0fb06da2c244834b33a1ae167c715470d8fea03b438692831552260c584c36924911c3674f870d1c5527ce2ba855b0cd250fc3358d990032165415a89f3155f05ac0b888611d1927ce6a68aa913e63652554c04d27e927ce09781c91ee123ee7528d9702d604bc0e48f7491b72abc36047f39b3216d4b0d436d81da0db23f7c90721f51e0625c942709f11d460da87510ea7072444b4751836a076c1dd86430c8a1994334862703ba359c637816b0ca636447c08251120a242c4c087530ab61e043a8906120b6157c27889f315511d463f98e7d20ae01b43a884f9096e12e4ab5904e8f0331bc0b58f8104a2241c908890511f6242c35087f50fde1fe486c81c9009a34cc3d58f811b2231bc0b580391ebe29e4049810f293606641b482ff0be6539c8dd89ab0a26183a3a9c12f03923d7a1b6c36d23791ae628f8907121225dc460875309a90db61b69106877706d40e481b503b619a43f5862707763f7c3c088db16121fd46ea8e6f0d712c265998e6f1ddd236e3f58fdf287e2c246ae8f371cba283c47888f52422236c4c38d5101ba22148c991710aea16542d88f9d25063e7a6a8d6150ab644dc2f280fb0b2a56946f54b0996121fd47a54b099a7603a45844d3b8fea3592584c7eb0fea35947368a0f11e223d490888db2c2a156c89b803501f637fa3c0cedb0fea3b1a1ddc1b50cd21fac1dd878103d6354458481ed03ea373c6cc80fb1cde16d42f796df0af6586a584c7eb1aa22c240f787f51a7535466ea8e6f1df534ee5998e6f1ba11e063f58669036a0eeca1f86270f02037407380ed110a45c42f78d511ab216542d88575022235c479d8d6e8f0306d40ed87eb0cd2))) (q (ReplayFast.packedGroup 6 0x20941c286bd08b6225427a4385870a32ba27acb77175230bc0218c4688b71f7c627438599d62e6c5e38c790086335a0dac6df235d0106334866b008202143898a090211021603f808519c606d4840937c836b021457380410cd619a430b41b380fe010433586690dc219440d9861680ff1ce422d87390cca01fc61d8ff7231232ba03fc73900fe2bcc54f9189241501fe02087810cd219ac39c84f50d72199421f8109036a1f6493191af24fe209491a842f085a0d2436186430c8220a496b885d00f647dc03f8343070a17543ac8135291e1a9461f8bf119823fa45de475996262d645918b571fd22c722eacb770f6e35521c2cc4f0baa2f120dac4f50f02199432981b5145e194c33284f50f0206d421f89f3112a10fc020873909ea1e043298665036a27cc5af92a708e21d6422a83848eb31f6c9528cdd107e1f442f58c770f7e1d642ed85470c82561c2e24385978a2d7c23892a70be6333433586650dee325c3de8bf90f92489c3df838519ba1e4451e91832c9a55fa3e4c4710be64aac47d47bd8772210c1f491f925ae347432a41b5887e2d846658ceb0f7a2e6c2f986a519324b1c51889a90c1e13144128cd709a231e43df85db0a8e06d4a72478186421ce227ac739010a1f2427a8ce48e73208c5638739154a010433586650cd210fc3f892630dd211943c08af31506293456e8ac9157e28dc3c384be95a722546134ac790462a9437687f0954b208c5524aaf809e01542e14aa9855e00ca552c739235e1fc63f88a0995e627768648af88fe31ce43f8804091f733747448c968fe319ac334878182121c4a39cc0850cca32a44118cc5184610fc6718c4b0e724df203fcc190f7e01fc3d145b59c7a07bc7bf43858cd649843eb965723c2530a0d9c48103650e0e1c08383011904261c28387011901060209189021113d60428665210232a46719117087e48d422b85b48213208c02084f50fb2042442e880a8ea7375425784b3251513d60208665010a308c6258ca909ea48d46498753210633123a9c43f111a2d6c0c89639139e461c8ef932d17e913d604286651952312c6118041087e338c39c84f519891ce62f99235192622345ad84bf0f0e5a7a27ac753008104263e087128083208c02086650e1e32ba020c82300820424332873909ea1af43f8847f0f0222543efcb5f192e2f1421f8457035a2e649cb8bf923f20e2c1f48a3f12824d7c3d2478180821fc423f866509ea1af43c0843f19d6326463c8bc70e1a1ed443b8a3313221f7c47d8457173523ee0218cd70f7646aa3f8c665008213d435e873902121e043f88a7908e222543348c77184e325c3ea86d711f6337437f8791148249746988b990f82516c175863d104a53dc66a9423066923ee63b866500f64aac32088ff091e209485c889789a233523f8c665008213d435e8781087e33ac64c8c790e1a1ed443b8a3313221f7ca2d87128fbf31e431e88250b9a4cd466b44f58082524c3f887810e72010408484f50d86190403d8a79112a11c46138cdd0f2228f44b087df273211fc5e247f18f022be4020866b0cca19a435b87f08e7301043c08665087e313c44b92a1185e1af43da8c3310ee28cc4c8882510ba311c39c8810912f04245978c4f18a201043c0929918661b5c44b94931801225e3df84770fbe225c8ef8a4525021e446244897941244d45bb47df83164c1a31ec7990f3a203a020c1090f02199431e87df11f618f422d86650f02042431e87df145e19943c081090c7a1f7c21f89f314f21b3c2388041112a325c952929919ba31dc237c7d1107e17aa020c43f021219a4332866b0f0218f43ef89f314f2225457980410d421fc4913404188e222542f9846f0b8e2fe441f804119b91f7e657843f08b6332c32985f319d62d8435287bd19324a6444b47bd8d9a50143d787f28c7b04243c08665087e277431e87df0f7a4a046098ca316822a94653463d93ba04243c088230c792a963e8962a8c7b18f4517ccc90f2b2254622463d90d2199421f865313e628bc3ca92270c7928be53c8895184e4f3c5174a79912a2d7a4f9cc4f07562cba4eec665195e208c084843f18a233ac6148b611996263e352846926d523ee22d87df8cca1c3e7fb8c3a88df210c237410982120c860d094dc81af1f7406b93668213208c3ef81090cca3fdc3328cae82131e041908ccd0fbe1e04332865302121c3c3ca9227131e18f644a863c91a3316c2688c908c7b31dc6138c97254a337437f87d1107e18f43d2c82519a918f62f984d10f62362431e860f0842539c4d54795a532225464b470f82121f7c3c08665087e194c47d9227131e1f54365854111a25b443d287bb0f8222dca02870f19aa1e545cc48fb91f6263e44a8cc891f71efc33586650cd223443508de90fe31fc446dc7bf0ee2339c2f180c1025d234636596d1116e290c44a9281184e3374235879082131e043358669087e194c6758ccb0d4a17cc084889798f21ed443b8a311352183c442c4d10fe7209466b410982121fc63ee953682132be43bc8ce704b6178c06081088fbf208c62887810cca0c843ef8c3a86431b8434f885d06411f7e6278c4518021a943f8845d16ee00fc3ef8bda8fe317cc62786a5180210fc2318ba90f820e349408c49107e1e0c4408ece8fbf05543bf47c9a6b236b23c0c823010a4e3a3bfc4872929) (q (ReplayFast.packedGroup 6 0x6bc17691ad0109171e1c48ad30b8e1b9437cc385046a38443868aa5195d1b962e3889507111b4641491628b8f0e1411a86e5010b32ec1c48ceb08d6325c3a58a4124ba1f041c282351c2231dc2e38cad010a0dfc175833304e64e7c3d245c7870a08d40d181e3023632ec1c48ceb08d6325c3a58a3f128208fc413883502a22f141c683f507490e161c48ad307120e1453c8b60870b0e1411f8389046a171c44a9473197a11a43688c990da6427424794530a1e2b9466f46d1acba32bc4da870c8b8f0e242348385083608fc11a8cbb19d62e6436a82e51a5642c43ee920f05e644cc63b87b9242a325c2a8965d2bde32b43dd86071b1a428a1c2c38915a6106c1c48235084249346598389047e106c23482350842225437c889f02a2171c368918d05e6209c4128b1f08fe0e12368c6d10e1a0de2368c7db0aa2176c3df85892d06315c4ea45c78df23edc2e380af037e3c24b528d8703ea31e42b08e150b66425a2e3d0991d1e209c3048cae884333ac2358b990df21b0c630818b08424c2c8ef8a4511321e440a88cdd055a4a22210c46b0316463498591df148a22643c8815119ba140403d441b846a2ccc90782ed235a38dc176848f0fba0dfc5058f52847f0e2411a88fb0d5a08fc2108255883609540d744219c2220d4210441b846a1b941c486ad11f632ec6138ceb145e325c420886d08d605443ea874b1066290451f8e11104e335463b8cad0dfa14f43d885f10836279a11fc3890d5a23ec11a85c70d5a1f0411f920e8843111460986a9180d0e2611a8c3d18a2313c4488a4d15220e2421090b50da230cc0d196768843314461e86e518662c6c23084212556312427990a7229a143c28690a1104a00c40458777188e0a3c80444218dca108258dcc33187a1d2c51e88b5142b45fc4128c468843314461987d51a5230044368c3d1082068c70888271ece30bc61d87b50be221dc5198a3122ba108450a438998a2300461e8b2f0daa42d42e3838916ed293647d8835187629348474891846a2c6c4488b1d0d33068c34c4b1d98a230f46008b2f08ee1b545bd909d091e1f741bf82eb1ea6483c8d68a0ba77e5412448c235189e31443618b1d16f62cbc44881510346209c5054b7b96ee30041c4cc51152211dc1c4944b167b20a45d4438988ee258c8ef894d148a1e44624928925560a5c1c44b1d966631446278b1d11220542599c5c704692c7611a8e11104e4a8258dcc4f180223ec2258b77106a4a8470892fb0df24822584c08927912b26163939094174c1c9504a0985a6594233acf1103ea38622e3d07b0df1159e161961c89c70bb401942fb99661a6212ac7c1047f0dfc9804235938e138c12a87eb0b8e0bec8578fbd046a08fc36186f50de207ac2ca8675187a31146278c2f16f617e43da856701562f2c0f246759f7a127c240909a847f42d443c81a103ca078c33a940d067208fa11ac235141242d211ac2350de9282643c917519110bee2e384e304aa28245058ac909563f9437a82fb0de12b266278b7708a62b1e23f8ba885f71f6cb638bcb232a07943cd82fb29de567494b4a0ba45a2f0422892209413138c12a8a9105de10ec981818b08ca282425584a906fe3e8a504c7c1187a31146288a0b0fa20dfc9408c48939b03847d74873820253ba11ac2ef087608d498145c789c609546668fad19121bc47f28d37216a12ac6198c3d188a314462786c50a821f5442085f910e6272c2e389e708ca0b8421a44e389c6271e934938e89c7138c4e39131112a5a824e3c4e3138e09544e688711f5a2b1c2ff86a514123552563ca9109c62b245634ae589e642a2564ca91112a0de24e6cfad1911138e5648ceb1976332436388410bf2313c4e382551f5a1bc464b8fbf2162150424f801f096605cc3ab9043147a0d248c18e1d09c61a324e3c875138e21d44e68ac9a44e2a964138a90939b32ec67588412bf233242fc8c4f04aa124c7d68c970a821d5c51e91830d1a062ca3a85911885271e9348ce292e315044e3875691b711345ce4651912a30a212ac25510522a4231ac77711b509565528ac91a5209545698aa51a5209548578fbd02e612cc258849f208241cc84d82d9140e3c4c31a8cbb199233ac36389cd216a194411e84e31c3518d644a8a09197a2f1c2fc8635071a3b3a12acccd187a31146008c51189e2ea491688410bf20e344b88255116e531443b4ac9954a2a445648ae515a72b4c6144ae5961232ec5e28cc919d60e342358337031607944138d7f291e2b943d24b09a70a22545e39131104a47f45848ae523422e6a584c49f093212747cc91a706fe2e6a564cc45189e1a94563c82718752a965488a4d905223ea517c0ad21d5282644a8cca91f723ec3f88c0113e711245d448fb984e2f142208c4e8fe311142278ba4841b37f41068ed88fbf03eca8047c98f82463a0d9c1b327311ef6a0e880e88b71f5c22d92d28f0303ec58d4759913e2d7a39cc7d9296d1c4e671889f18951c3e79896631efd1af608093948ccb3ad46eb81f51e711946664819116bd185e29c85351019175607680e71af116360c185310c3619ea22dc5390a6a20420dac5310b1906ce4b189412bd502168478cac80ff225427a8c3a8083208c03f8085036a010422b866500fe02140da804108fe524c41283850e1e199403f8085036a010423f81b32926) (ReplayFast.packedGroup 6 0x6441c6844910ee296c51587930871376e222966097c304e45f045a1908a16826e9c769297129365658a4c9b930d64b0d4d7f8e8e26ca6bdc0fb2561321e0c8911a936737244d98a24875722541d54b3b8f7e530a596c4b909f11e6e3c98a5a8b8b58ec2eb45b98fb61e6c3d085b889bf057c0ae80270102036a068c7dd01a10a3e26f828e81ab278c06a45b98b721712406c7bb1019293664386d5167527566bd8d7f2165152607c8548883b10741a489d48c031cc45268b2d2dbe3ae2103c1ff165907560ea8207041607fc1098dd2840f07543008f49040e37f20eacde71bb6075479e4ddb83e607f46ed4de78c023f126a5c5231a95283650685c28a1b43a42864ddf963623fa526c1f31499035e1bf80d6854f1f8c1534b198ad62c626ecc1731c45284e4248a128acf00ec2b34dd5859a4fb26e8c0ef04b102a60548f3491cf05c44734dcf8a2e43b26e4c6d3267d004e16080129b87145c9f2426d84da22ca2ecc55d0bb136e60838db89b83461c5484db98a6a2c926d5c2dd2751368e225934e8b0b1614a804da195aa2bcc56e9341156136667288c009b2f1bcc24286f09b2b191c0ae43a986520ea22f7c07700e217ba6a6c23b015d228e0a888a31a9916e62dc87db0b66561c40747fd8ffa3cfa126cdbb0a3a144c1268fd29b23256449c83768f7b1f643de4d8d886639826c4c7db0f4616a440746658cca36246f682011d9136260f781ed1b811d66597875902a1361e2948d709aff35ec42b90749af7215442990709af351747d44d759d6e07d46ec4d718afa53da6b7c7bf2d051f5e40788110fae1df2212c7af08491e9698d85330c491dee9a98b7a88371e943bd841b1f61359e16282bf1fe9359693186f68b7f0d4c2df4d5f934a492a6aec8570cc1356e2bc88fe8e271ad438943bf877e3bfc78483c3203d35663cd92668b931f6c2e4880e9aaf51bc0a84d558b3e4e9a192c2c906490efe77f83bf077a3ba26a8c26f2d090fb60a8951507da2ea26a7c18109d50c6e18d832f0f45000e02480029a9b02b46544d4581f635126a5c7f70bb13526182827e8f4b05cc3d24d458b62347269ecbdb18a231148d48c328cd319ac334808c9a7701240238dc29a6f341c8384d33859e45921f6c3ed17b534c629086609a3b14a42f64d079d2e0e7c8034a29810628a2672c16f1c911606a5382d70f861602663c5710c4918a63149672996709ec3d9830e96631bc4598441580ea01cc20a83e2994f0b944368d06992716647534aa98f7653223b7c49f1f4901e642480788a0359ecadc850115511d2e420846b0e962f2c51e4667920a199a153c2a70ede1cfa637c9bd0cc1053eae7814e98c3134445ac7dd0f820dfca5c880f0e8e1734a464745916a45fa286d1450a190ab63f182ad0e8930fe4f1875c983b423c61d4c1997a657d25ffc7b304f61dcc94c874706ce49b49bb46c58a8245bc36240a781ca029c9d34bcb8be208fa5e0cc3b113632a22d0c4f30b410cde1c68336973b17c4a0947138e2605425c8c89f1801116e22d880e96fb1f741bf94b686e70b141b94b7b8a965542007c0e3001d2cce3cc879d10112cc664490b4941b331ca5147318e6228347e24b2d949a3cf41088eb0964f125c98f4b21807200dc6a54b1d897a4c7258dc831298d2c5e04480810bd928be038944c93ab28bc7c441af93aa06bc222844f162d1e2e3c582eb243d2c66297954e828744ac0a14ae5820a4482146d00b05191cc6506873095a71894297931a954b14cc8364601954a07c43004aa59ed607ec6f34a0d941a5b7c76181ff1d7129e6083880729d12936102820b1d9924ee80b831f005224ea517ca2f03e207b478c4a2f9ed207dc75f4a0d83e207b478d49cd83de2732505c1ef03da370a4f3c0ff207a53ba4eacb191662112459349459c3e3c6c0fa8fc48f731ee44a248e7858a283244bd21d274d22464328825294922163d7969a8f73427c30386091d210c461888b7c8f4b05a40ba8ec88ef705c40b28f02860f0c1c8039625207d1cc67a482031db11c360b2824e8df3039c7dc46e581ce03846a046ad91ce048a34dc52f13e10c263f4878a851b0a341af4307860e35d41848ff0860f0c1c1818d688843040474a441b82ce3b521c4c7b70e610e16a5094ff10190bb6623923d18750216042882d1bc10a2e411908e84ab30046238ba925922dda11fc38d08825aba11ac86d26e1021604289c6835f2cb42208b20810b08d497b838915a602141c482550d5a08fc11a8a9103461a6c0f280ab035e33ac5cd87b705ca4b1c5198931104a0c3c66b827b10522f1a0d7c895197606bc64b425587122b4c11f82350346078c34d8e11010a0e2412a90af1522209c3688f130516225465e8c79195e18cc853914d110a4282145ccbb18ee32b431990a7229a4284412889684ab08fc11a838911f6111412a423f87122b4c0428389083608d411f828b17362d843db82e508d20c3423f8bc68517225411fc6ad197633ac5af84210daa42d2042c38915a602141c2823f071208d4145889505d9171e179902485db068c0f282ed195e4a7438642ed83461dec34e87990f3a155c2b7959d101d0a2e65d8ceb035e4b7464b41af973211ac3ea828b0e962f145208a3d12c220749858d31031631dc8e18cad1052423a042c38915a60e2404288950df1021611a83850b8e)))) (q (q (ReplayFast.packedGroup 6 0x2bcc6d0844523122a0a3a2ccdb105a09745708add1f9a2ac2397c5c300aa013c55f8a0d19b6528c3a385510e5e21fc416882b15721d1243fcaf302a2227c54f472f809e0154a51855119b6283443f8d570e8e20b441595790e5d2ae603a807719a61df4adf45c380aa013c36185c3157d2adeb598a749547556c9ea85fa95271aa412e4a8f8046008493c4a6980aa013c83b85991c1d100e20183e084a70154027805104a529765348a5d234e2c02275c85f09d50fc61f88150818b04040624a8b913e2f6a52ac7d9226506160c2840a8d331acc37386988b471f3c29e85cf0b4521be5d38c2d088231623c1cba717911afe5ae81e68b731afca728b1f0bb626d48d985b88eb317cc29f92f0862703b4aed40a5814a036a152c8230515026e04d882301360a2e41685a881372d7c597924d165e2d7c3ac825d05162ca48c382a516460e4404d8b131b4621bc1898b571a362d2a04dc28b1652461c59183910eb249f436187e716be2cbc222825d14aa2d64423878316a25adcb5f8b4b0136180252ac7590b525b146e98b5a8eb3209c3ac428b851629544168b5e94ab2954597486f90de20943ac4a55912a46245b0428b84ba295414596c516b6120c9314a558b52208c9278b5e945f045c9884a018226500a4e8d3170245273e28a946891c30434a904229845228ba44bd4f90fb653da3e3c3af201506862be81a1287d1eeea4293a68f2f5124739478b82f6580235dc3c30d7305949d5468381264f12325c1730a4a51a22e9c5b30f010cc619887971c8e1e2a281c0e1112e3022271c53720d90db60b5836c89c315842e9967d0245067e9ce8614814302842d8912317424534118819f28fe140a143c5ad229906d6a7787bb13a10686959945b281904be16e8d76805304bc35d8a5522f6115c4e7947503420be41778a0123460b4ca6780c30052041c8af81b50c4a06dc098808d0a52555c2418b5d0dee193c0424029825e1aec22b89cf28ea06848d180c30b0e00a49dc862303d100a609789cf00520bbc22b947503421f2c52a917b2346351c17c8a0104d6533c54782868947128c123428781861aec2c384e10ab61a0c3e386b923c60f843258287104e45341f684e28d0720b40f4813102122ada271d08b1b06384c38b9086850f1b0c09888e10d72138c4438682836b1aec0da91e103064604470412f88ae273c1778a01050e51d40d087cb234629543d1917b15162a8c0618a93025d2ade44389c6954745ec8d180c308ae15b4a7681e927725264523412f83d204bc54bc08923c52a4e35f8457139e0be424191a1138d2a3e24186f69517115ca3a91a305de280414380c31442070c09981812ae6549c2c394ed148d29f607380df1bf929b63048dc294ab115c4e791a306960be2523c8650b5128860d29312939f115c2c891a30f96129c96847bd8f6e37a23bfc6a9268505360a6864c8e8b2adc5688adf1f9a2c0a397caa3152e2a4c7e68a8a899b2b045478a6d157a29f455c8abb0d4a180222fc45f1b6e182c26646ed82220f2409d43138dda0c4a347c79d0d1e221a376c6a11a6916a60a88559815a0972159c37f05d6516c3b39263235e1f64407961b0b52400415980310052354406185588dc31f64a2d8a4725291a0608683358c1a048a152c465264509761528cad04ba3782152d23f04bb09748c48c1284bb097423f8bb684bb0a946548c3b066a32bc12e88a119590cd65e082a5854a09746f042a5987632b444a8caf230e32b461d8895195e38ec4128ca508820e345f583e90d02258c4a093bb26be09cc5c587c1235e1b0c3b3837f05d652e45be82a5066a1ddc3de94f68d0332b461d8895195e38ec9318465235e1b0c3ec939928962e2c3b3837f0f821ce4a5c8b41054a4a04523819125fe5afc651425d98761d9c4118151168211a43408c830dc2328c36681910a824e644b388b70d121a844158ca528c209745c546e198761d9c5a084170dc2258c4a6918717d62e0c5108c9c8dc311a4a258bbf17151a062348441071a48d464e883b230e2fac5c1894b12c25abca2585f917162efc65145a59e2e1adc72142a598762d3c61d8b4108d2111491a96bd193a328c52a8a2b05490de6882819108d22f4c5eb42a59876354c4508877112a32a49198caf2d92498a063c68102a2208c376877f178e1b0c37086eb0d02332c0a88ceb018e1a941bc40c799d631444e78bfb02a24e1462884411996326459c8b9b1932332c2a08af9090e4aac06b91b123ea337c15280c70fa619a439784ef0b4a20944ca874519ad2ce63db82e5267228cc6e692ab19bd1dfe37686c30dc21bac34089cf17f605543bf8150939f332c0a889cf1667208c6754acb904e05424e7cc51193205441bc8445251e50144e7878723be475a340cb330dda20b456542938fa61bfc2a0886d0f6e0b941498ca7296228ac3409326966721343768a90959702b47978cae87cb055486d8a192cb20f92280d67b00aa1402237c4770d9e11ba53dc6ff108a2e745124a558bf22f5a526d5b70069288e53d8aab08962952271c1790c950bc68e181a714460bc4271435f9ab20d7a398c539166632e2300c4671bb5081e39882070c011a0e3418a4d0d062b2c36386cf16712ebe253880e94271bf45094ba7975e30142278ba69bd31144a024de796fa26bea2d92b323e920f641e89ae8873) (q (ReplayFast.packedGroup 6 0x1ecc96490f3032a02ca180c5f30eaa149428f8c7f105e1a9417fc82319010b8e22380930a8a221a14dc043195e2f1c5cd8c29088e1164628404398f209746288b9b178e010c13d9643089a4a344f6818b128e4eec14c939717f90a66411916c832f065c63c420b8d92450a0cbc197178e1bf4435853f195e17cc2b484d10d464be47e6918524ca27944f589c5135a546c91b8093023a082c364862d0c5e12ec488838d071e2bdc9c0420b978e065c65780ad10d617cc97c8fcd0d46499429f90cd01d614848c289e5138a546c4f589ad246e226426885d7023a024c2e785690dfa19844e089b91376270c4ec898112e6484436d80b12c96082c1028299053624441c5838f072a0b8c27d84bb11522b1456c8b05233e29da171d18513da22e44f287a70cbe0bfc25a88a48537461433089c113b224a44df89e513de1e9c40c92730602212c3e6865f05c622941f9940105361cca180c3eb01e72bdc0794299930225243d383012a060e5c1ce865f109613ec1e684bb009622a414c806e8baf13443d38043113a4304a979503119a18bc6374197995e065c63c443188624ce20cbc5f3178e1bf4435853f09a21a8c3d892f91f9a461493290cd13ca27ac29089c5135a546c91b88990126047457b85d7137e2404a6b86c90c5e47440cb45d781d600dc4d188cf0bae02c42cd8597140612ec17188ae913317cc35184d1246e05bc307445985ca0e34268964324d627a44f2849508b1221e2f982e5071a4b24214896512ce497445b90f90c1a1a2a43fc54723d12036367809a8ee31dc4406428b8fce0a2c44386c3230e21fc60a8a9b246a303c413825d1132208c61348999836300445087bd18460acc5b8487f851620941458c01183e23ccb5e8c0f0a7a21fc12e84d11046309c45086a9184622d45b88043113123ce60f918717a230044238c1b1426226623f8ba4908f1d9c04d428b908e0a2c6134889815e4ca40af815d0c4a00bc044931890ff21fc4168c2690ff209c423cb9102a120be906860e8fcb56d40f247d3a9c626ea3bec17923c51d6658494968ea30bac1bf848701b247ca3a2c18b24811cb60d6939685671f04a5c87790ed20aca23ec47d23d91b860b29247028117562ea8fa501d2358a362c17d086d00a62568ddc8043008401442f180420bc2334c0211b7118d60108bd48bdf008433445c380424bb2042c02101090e0e01083828b23008431a4109804204221bdc02106f5153e0108ba2899b00845ee44858042577221bc02123c110ae0108a1a882b008488a440b80422b32203c02111e5100e01095d487e30084673425b8042096a1f1c0210a9d0a16010828486bf008490743338042164212fc0211649094e010918c84530084688408d8042471203bc021080d01d6010918080e700848a0407180424542019c02100650156010808c80a307e46f840258be60972010caeb004a0082027c4491d9d0096416882710fd008601085a880471ec43ac402180a201c402a804f00ee01cc01280210bce17bc4118af9085645643618af3104a015403d8ae315ba2ac4570872d04b90086012807315f2208c0288cd300ea1f6493191af104a176c3618021283a030c1708229157e008c56e927b0dce4a1c5798ae315aa026c12e8a9f14b213cc2288253038a06fc3dc402395e6150457183891b9a272c878825c804301d48d7926316f6120c11480230042097c94281e084bf11fca32407590465ab45734025804a01dc41284e880e72be4350805100e201dc669882300ea19f443586c10ada15ec19985ed0fb2498c41287a30b860b8403996b324be12142668af315c61f4c56a8ae10f5e1b12039c051104601d433e86c10ada15ec19986a11046014403880770bda19f4360856d0af61f643d183f124c646bc1af857d00e6097c0ef94650906100c33e86c10ada15ec3ec87a305c246bc361926308ca334c35080770dc20f8c56785f308150f8e54183e3088a288a205ca51150e28ec53a43f1a35e0b84361926308ca10fc21683e314a22b3c5608751150d0f8e54192b901350d7e6c68a8e866719f436087e522b2222c66d88890f461194170882508fe5ab458386a1149e2bf453284370f5e0c34542407580aa013c03a842b15b901d6028807100ee179c35b8adc80a70ccc0ee8fa080a3014457382a52d5901461af805100aa013c029405180a22afa029d409294501461af8053009e01443a28075082a29d43ee8b7d06b6502492b91ab230e0f8c1b38a8711320f9ca4a8aa914b901d63be8af3077201cc029805100ea20b44179263104628342058aa71dda0fc45344415905a20bc9318a0d10461054539477da812495c8d5877d15562a1c423846908ce2c4455b8a508efb495c3ee8809105601d403b88232b9e1df2423caab08d62a1a3a2c35f24c62772397c6a7190d170e37e86ff15f50d7e3a28cd30e5e170c5718a9f0fa61bfc3ec8053009e120c5be835f067e461c2468a8314b229c404d844505ca4774423839112ca0a4c8ae8add22662ac23a2c9dd0e5f1cbc3a28899105a28345869579154d283664f8f2f155922665858aab11322c423a2caf310562ae2397c82315e5100e02980510805170e2e18abe8e5b134402a80530d4a3f34865872d204d170e2e1872f009e015450687470ee2528c2a887451fe6013c02a94a30aa2336c55786e9153e) (ReplayFast.packedGroup 6 0x599c5e181438a6a3492097c3b900ba015c03487030e021bfc0978cf10286042c08b81131a0233dc04b816d1156344c49183d9053e34320a1c3b900d601a438187010dfe52fca3c86271a4611fc27c898912520a7c0a1412f80d601a438086ff01ee04bca5f94790c4e348c23f84f9131224a40cb81439a1a0f6468994cb02da33da097c06b00d2058438187010dfe00bc01381530226036c67b859502da344c1ec8d0d053a24ac4c584f71a4614ac0978142832f1c0c37f829c832b03dc16783d928f6414457494d11a661cf20c7c18f08da026a0c7c09b08f231420a7c47108d211b4614939717f5047e628847708f230049cb8bda81e70674a3140c78c12091a011c7050046025407985b90046025407980c71f5a32bc04d8bc719d630a43d78042823b030c8d8915b0325031e011809501e63eb40118095195e09a4079829910d606a45e38ceb185231443d78877071a28c494f80c7197a1804ae88bfb029e337a079c299004632bc04a826901e6065c6758bc714622504382811d023e2e24061818f04e6064e1bf82eb2381063e0108c1101861c148fd818d17d20fa461c418d86fe0bac24391c122b646c208fca2b138a2f1c51889410cfa47bc5cd8021018630a4224837f05d638d48e0827322b64eec92d91b0823b2f1c22987af146226a49488a2b220a27144a08a33126217cc64c95bd178e2bdc0c5827b0862006ca6e84cf099230a411a838d05ca512c0c991fb032a0e9c64283c102da0472079ccaf04d217cc011855b0cfa3234079829904ee2ed45628b3f1586326c0c8818f031a1ebc60880211712114c99c827b0862006c5198a311456133c264893112822714342879319664aa464280b3058e233446088ad023e4e2a13bc299195e09a433e8c8d004647bc45b8a35032d09a63528b3322d903ce657802305322f1c33e8c8d26ba22dc51a80f2832f2f1c079c0f3035200840cb88db18b1065e99c8196835321bc3c14197889e2dfa079d17f19d5025615289c680871a9421c4033988654ac17a93970fba11ec2a681a5210a00ca011ccaf004600961528cea8047010c0118025178e17cc35180952a36062c9894023804630a204ac4d11396272445b925d135228d49cf861107424d0a012c0230086065c5e38c0d01e60094385870701e60a9464081a9116e28d404a41a9854a320451080f305de1d1c618844f10ee28c44a093bb17ca11f49898b37031606a4b278a5b18ba14ec28087c918f61d2463e40f38d4a0b8a012c023181a17cc0218197178e00944d389a9138a28c407982a5012a3202079c7850f5e1a2c3a28c80804b0a9464087af004a1c444f08a31012b21dc2278c30804b0a9422b85f30c22183c17787470cfa0e841cc80950a76150462e87c918fa1d2463d87e10e7a23fc0124095854a32043d788771456271451884570be61c1437e886b0cfa1a14361862918ce53ec012c6c12141008e0cb8bc70cfa009438480231456025463182a5190231b42248876812b008c51589a7131a065c012870b178e09e4384803b071a010c17e853f060232bc2f986a3272648dc44c860f0aca03ac1d0852501e622f4908952f0162025464740f3854a2c3a011ccaf178e065c021802518f214fc4e2870b04ee1c2401d838d05fa1bf443585f30d4627f4a8d89110326065415280f30c6e18bc46380230c1e26ac4d4899114624e4c18080eb2a5e2c3cb3a40f3854a2f1c0cb8043004a31e44e2951b032a064c1c686fd10d617cc48889fd0d4614fc38582770e1200ec17e80f30046183c29189ab135226445189393060203aca978b0f119a25bc45688c70b2e1ca427d40f3978e065c1c680250e121c2c63c89c513fa1bf443585f312220a94b4c86a30a7e213c0798565132228cc13440f3832e14945e3802504f200ec0798899135228c4134c30119d503ce33089b912e61b6c2e880f2804b2f1c1c681970e8e1bf4435867d004a1e1c17f826918c617cc48882a5190231b4224843910ee2cdc518894107460f9c61893bb17ca50842438c7b108a45cc633426985fe00943c98787178e0e3402182fd032e09a4657430f915e54d2134c6fd10d617cc26886a3251a4e7c8e58d8f122220bc4f5862f109e264c4d68565113203ac3e98d30804b00945e3838d0dfa21ac17f826912210bfe5e389e505fe4e7c65743018d4e11249a142ff98c60a6c171c2a519010a6e1c68449252509a65e3838d0086065c33e91050536318c1528c8108921ebc636842310ee09a451883c1128247ea14dc9c5032e1bf4435853f0f62280c65784d10d464e7c8e58d8f2d320d944f585250c5e264c2b280eb0fda166c2e242698cfa318c5f282a519021ebc6368439166e1d1ca108c7b0e922ecc63e875118b90476164838d117a22cc4558921072e2312021c197178e1bf44358043195e17cc14d8ab515662e1460687b304f60e3422382e5060209a49548c85061e0b1c08e82e30166047c46683a7259224944a1893d0326497488289110e22512c26488ad118a0f2c1cb4269888e0e3413d87b30be624bc49889e1128208d45198711074e0e8c306885126720bfc63f411d85ca111c1c6827b0f6617cc46088b3119a24841c7811d072a0c3c497892d13c2250411a9105074610a4a25819507820e5c3888269099222a21cbc72b05410e5617180b2871f0b94223838d04f6))) (q (ReplayFast.packedGroup 6 0x1541cf8d09144e0c7c67781551a42149c2978d231a4a013468b41558e021bf430584d682a7054c1ed8d1f07b2344c1dc87030dfa11fc87a91631a1233dc1cf8281122e255424c83fa82a70f640b88d1280d305f403481531a1a0f64689847f05920b041628d2d1a12343c29c906d06fa402a0a9c06902a60aec15b82bd02aa344c6848d2d0c8a218429c83b082ab0aec15e8d132c5a34b2034c1531c1233dc01c817d0772015c38186ff02ca3434025829f1242059c682815500d233c40709411116501a60aa81671a0a0ee438186ff02ca343414f8921120a248c02581531c1233dc01c817d00ae1c04af68d01021e22ac0498cef033a07aca318068833b57b46828cf7007205f402b951f005e078c9798d2102e63494077851b116505ce29a867282ab059c1dc87030dfe0594686829f1256262c70487010c4e190c0aa86451a56348c27884fd1a4a16542cf8cf1277e35ec0ef416787721c0c37f81651a1a0a7c495898b0e02059c313864302aa19140a18d2b1a4634b427884fd0a7234942ca859f0f0233c20b3c3b90e061bfc0b28d0d053e248c472804b02a6382467b803902fa1c046358d01021e22ac04b809319e233bc10f81d32a3e34a40b3802f0c1a3484298956b0cee5b0c62b840482cb054c1dc83d907b6344c68f81651a0a05cc24c80570dfe1bf43389667109a217428883ff1a5a30fc4ac417382ca34141ed8d1f07b2344c0a98e0919ee00e41dc80570e021bfc31381550c8a348c02681731a42144c27c898111660374a9d417382fa14c40ca8d0f092a05ccb148d2c832b0b3403a4173807205f40a1816b131203744ad805507f60b2c684416b8c8a348c026805702861464b17416587b6347c70483d908fe344c0a98cf702fa0ee424b81a102e63484298816b0c8634ac0ff8ce9120a24244c0895707f634240a1816482d7125c0be821702d619da0b9c17d034205cc1ec8d1307b6347c24b81531c1233dc01c83b90c1a34a40ce82171ffa0654426804d29be348a10bc1eb03e24e1c68041958342015c0ca91bd0a3e34b20d0c0ef01da349468782cd086d06767048cf70072015c32181550c8a34ac69181ff009a144c8de80ef01ce03846928cef19e214d40d0417387b2344c1ed8d1f092e382423f815319ee05f41dc86fd02e651c41cf8d09104a43d439194df1a5a3484691804d0e3625d44bb8981192a050c46f8d24832b14e4836867701ba05ae4268ffc82a718640a94165a59634b20a9c1531a0a17fc7048cf707721c0c37f86fd1a4211fc0ca83d902d634340b2829f124623944bb93cb0e36042ca3c8d22832b348423f81531a0a17fc7048cf707721c0c37f86fd1a2605c441881731a1a0f7414f892311ca25dcad9871b1a02348c3228bde82e70ee41ed915b1a3e342424b8e6482e30aec16482c102df3434696816da1ea34220b5c47f03d6054c68285ff1c1233dc1dc87030e021bfc37e83d91a1a059414f8923124a23944bb88d92b664f2c26b8d01001a019c11580cd19e1059615e8bcd1a59054e2ff815312fe05920a9c5ff1c1233dc47681671a02054c08b821728f2348c63586270e021bfc035851310f9059e02b93ee82cb01ac0a9c6191a41050e38086ff0c4e1914691851909f104be15c82bd1a1e1054696406b82fa1c0437e84d709b2590438d85110a3e156c6928d231a5a041458a864507e250aa034c1430ce5015e38186ff00d2015c682816b02e605c40b28cf71a4e344c67c806b07720f64a658d0d27ae0662035c0571a0a059467c816b19ee044c0b88d1302e6349c03587010dfe1bf419c8a0129c2189c2ff861b1a4658f46904057825e015c0958cf902c606dc67b412b842e28ba02bc12f00c601ac3808d0100ae344c0ba816d02ce349c67b8cf92b2e2d7419c8d2b03d6087c313864519e2348c02ec59f0f75015e23f8d01025633dc0b18cf902de349c087805d00ae01a40b087030e02054c4fb89211152025c6788195032e34320a9c12f266634b403580690dfe1bf43ae875b109a0674208412b825e018c02e805702c21c0c38081cf039634a467780930256054c67c81690222349c45488c92b9a2bfc6904153839633bc5ae81eb043e33c496b94771a1e34241828c0a8257018c034812b033224644668152833b0b64a7841998e061bf40cc412f80c601a438186ff077204bc693816f02d205d467b8cf91a2606dc08983d91a02343414f89232422054a0ccc393075e06720a9c1cf039634a467780932b9a34843119402825f0ee402e805700d21c0c38086ff025e33e40b18cf702a6343414f8923036e09e20a9c153025e33e40b38d1302c633dc031805d00ae1c0c38086fd07aa347c0e781b7039634a46808cef0406044404988a9115e232448095cd0166066469086a70d46186c5a3882b1685054e0978cf902ce344c0b18cf70772017402b87030e02054c68682cf04b606dc0e585310a6a34046778d211a4a044404996752b25054e0b18cf700ba015c03487030e021bfc14f8923124a23640a98cf1043209e66808111115609de0498269839633ba0a9c16319ee054c11ac097035306dc680419d850234220a9c1eb2c0504be1dc806300d21c0c37f812f03d6085c10f8d0119e2025c0a98d0d053e56dc0664153825e087c67882231a5605540f583d91a2605b467b94cb039e072c41a8d2919de) (q (ReplayFast.packedGroup 6 0x14bc08381491a2603e4682817912f608a477082b505a634b46868d0902a6349c0b889f713f2248448b829f033a0ef467b8d1f04422d720a9c97b05a63424034815326520ce49a282212cce33dc4268d1f0bfe126472040f980ea0524689806901f20ce467b81671a4e1b147ae82b505a634040b28d0882cf01d40a4806901f209240b3865303e1086e160819d27a615da0f8c339010a07a40f194f92ce2498a0b3c6531a2615d453c8d2d10ca52a207cc0750292344c297815301f2349a0a9c10702fa1b141148ee1056a0b4c6968d0d02ce34220a4c2d904f103e603a852f01aa189c07c81950a4a34b4114814b0292054a0cac05729ad054e67b807500d2015c38186fd00da145c69195fd097a34ac9cd81531a1206741cf891727ba241c2ff8c091632561c6784153897a1cdc38e931d0ad60c4207cc65300ea14bc06a8cf70c4e27044dc891d13fe26040b88d2d0452201c07c806d0a2e06746918d09097a1cdc98e95c322bd03e667b824900ea1c0437f819509f201940738d23033a33bc25e8ee51a110356313810700ae05dc2e1822900aa3b846898d2d056a0b4c6868d0902ce349c046c8590a4a03540b8407581f2344c03a808d02a6189c6828d251a4e148407781959a4e341402b94d7137a086a0a9c0751a0a3494077806900ae1c0c380833919ee00e40a98cf1008e07c408581171a02025c0f7819483e3054c678804700d20ce467b803900ea3414692808d1a4e148407780f91a26015c0af81eb2426015c1fc88c11a5a0b0415d8d09222234320a9c069067233dc03a8d051a4a0234693852101de03e468983491a3e07c40af81531a4603648a641f1892e00e408b83451a0234340f8804b05763aa214cc0ab29b1096e381870102b6057408581eb032b22a4af2408d80ea341407c8d131a4a01a402b87030e0205f429881951a5a0b6c824808d19e203fc0238cef006e024412d815b0672042c42e8cf7061e17fc33b425b8e02189c32186451a56348c9f5948309e106560be80ef00d2015c38187010592148c0ca8d0905a601546d480ff19e233bc023803728be02440b588a90216056a0cac2c900d200ec0b58f5d0672340467b8165ac2e067203ac0f91a2601a437f86fd02ca349c298841500ea0654696832505a634346848167067233dc10cc39f1915059e01d86ff0dfa050c0b5960713110596081817901f2344c69287030dfe059477080551a1a0ad416d8d2d02e2503c4fb41658a4205e403487010dfe14cc2938d2d1a4605c44fb898109f21db431393ad1a55054e6938d2501de07ac11c8d2b0c5a376207cc17b00d211fc96b40b788fe07ac8b185ff242d01a602b81531a1a02dc0bd83d71a3e05946908069056a0af415c8d2d1a1e023408180f901fe34146788cef03f6559a034c16719ee00e40b28d21016e05ec0a98d0d009601a469383b900ae1c0c38086ff053e24ac49089291316086416a825b1a1e09e4692852128be22fc67780dd01de0394b4b8d0519e2348c10f93bf0b2a13da13cc52f020e299a12dc0b704320b541dc87030dfe054c686829f124224140b38cf70072059469083d71a3e012c0348d2700ae23ac692852f12f6299c682810101f6126c6778cf103f643ea10cc3b90e061bfc0a98d0d053e248c48b81651a4202dc0bd80691a4e1bf468486d905fa086429085251a4a34b411482dd1a1e574c1828cee849f245c90886fd1ab623fc677855b1a8508661dc87030dfe054c686829f0dfa02dc0b3892b13be24a467b803902ca34840bd804b00d2349c02b88bf01ba121469688530eb9059e0b28d21016e054c68683b90e061bfc37e81130c46458c95b83931a120adc9ec4165816e054c68680691a4e0ee438187010dfe1bf428e821919ee044c0b282b71a124adc2ff816709ad08660348d270a3a054c68683b90e061bfc0aa816792fa24a415140b782a634340348d2707721c0c37f8d1305760a7c491897702ce33dc05b8d21042f14740aa40b79a26054c68682bb07721c0c37f829f1246245c0b38cf7033a342423f80691a4e24ac4ef81711a5a239490880570a6658fc38e85a705fa00c4274931d0bfe156c061812319de003405b419d8e061bf41cf828082cf344c0a98d0d05760594690847f0c46458a0b2c3b90e061bfc0a98d0d053e248c4bb8921009601a469380570e021bf401e851d1166135c3038d29039e076468280e719dd054e0348d270e021bf41ec8d1302a617fc0b286231a42147426b897d13fe05c469690f500d2349c1ec8d1302a617fc37e870102ca188c690851d09ae25f44ff81711a5a25dc483897f007a05dc1ed8d1f00ae342416081671a0a125c0ce80dd00de093c02681ff042e348c3238d2a833b0b446bb84e31a4634940268c9482cf015c0e781cb1a5233bc0058a5301ba138c692416582a60f6c68f83d91a2601a469383b900ae33dc23f816712aa27e40b28d2102e234b41688533259634241cf83fb143e125c6878d0502f2040c02a41718dfe1bf442c82c90a4a1d720b2c06907b2054c23f8cf70bfe344c69387010dfa147426b897d12fe2474476816482cf33dc2ff8d130dfa239448b816580263aec684415387b6347c1ec8d1300d2349c1dc80570dfe1bf40a98d2d10b20b24292875d13f2277c4ff897712ba0ffc1fe8497092a0e4c6828d0f22c605e408182cd19ee) (ReplayFast.packedGroup 6 0x2cb44b780071a0a08ac1168cf11a3e167c33640079a0a01a40038d272aca3a6c6808d2b03e6026a003c06916ba33dc0008d2100ae1474305815512ee25fc4dd88ed0cb656cc31391971a010006034800716ba000469280751a1e1bfc37e801902f24c4400489e31236009c69682c70a461fdc3ad4027805a33dc0258d1308fe0b140ce85a71a110026003806900324c440168179001234045ae8cf711d2009c696804b1a2611fc2d393f31a11012e23f84ea804f26fc003806900324de43138b5d19ee00e403a8d0f000234940788057058e05ac69388531a61006603a8d0f00ae341400c890b0e99006600380011a4a01a4380898700324ca474d86270c8a34ac2788d228033261c034800716ba33dc68280390002349403a8d0f00ae1c0437f8d270a420064691816509f2344c31394ba803300046928d270a42268c0048069000e2d7403a8d0f0032189c8a68595143900666938cf71a02043cab690151a5217fc47f858303bd0026034800716ba33dc01c80751a1e000469280f100ae04ac9709565232e34146898d270c4e0b142908195138226fc48e89ff1efa46ec0ce81711a46012c6848d2d1a1a09ac97a400780ea343c0008d2501e201a402b81eb000e04ac115822d045e34146788d1f1a56126c96080d2800f07ac03a8d0f0002349407880571a02001c6958223047208ec6828cf11a3e126c96240079a02000469280071a4e14840f580091a46006410f8cf10b3a029c2ad8dde803334040048d23000234940038d270d8614840f580751a1e03c403480571a0a006411b8cf106da167404b8cf7019e0ce446c86272ae90066692852103d6343c07880571a3e126c12b8909137a535c31392eb229900260008d25000e349c29080570e021db431689811372535a003c0091a02001c00c400983d6000469280690e0256c408b8f5d045634aca70862719e2348c278948314c5001e01c80091a0a14c40be81eb00ea343c0008d2501e2015c08780cd000e025c0498cf119de08dcb618d1f056a126c8de93ff0a2a17fc01340cd821e0024682803903d601d468780011a4a03c402b87030e02518c9ff89050bfe22a402680279a72348a004c1eb0002349403487030e021bfc09582210446087c6808d1f1a5633c418b8047012e348c06994e111ae042c08988ab007233da000c0751a1e01a429780011a4e0024682897b02560ad4680802703d6087c67880e3012e033446c896f123224940cb8d0d059e0b2c1688d131a1234b40ce8143067233da013c12b0a5e48945ae802f0c322d14272857503cd00260008d2700d209240049565244a2d740178619168a077a004c0011a4e002400cccf70c3637da004c1eb0012348c02680751a1e03b40008d2702fa01a402b803904a224144c08921004e17fcad78d2b0032056cb43825b005e34045a2809319dd00660be87010dfe189c0a184f909fa34b4036859f032e33c468682d10031009e02b81eb04a2241c4728905130205f403487010dfe4ffcad9810b1a02056cad8822b0c4e34ac678859f09f900260008d2702fa14bc96140018a5e01d4687806900ae03e468280ed004e04a40008b5d19ee05240bd8d13058a12b40ab857902ca348c6ad85ff043600246848525163a34b20b2c0ed009a145caed415780ea343c29780f9004e04a4000814902f6344c1628d0501da015c0ab8cf102ca348c026814b0c5a174c695416582ae33c407c80690a5e009c094800116ba395c5d0415799de01d4687852f01f2009c0948001029205ec68982c51a0a01a45ae80ed00ae011c14c815f0c4e052c69184bd255e34ac0fe809a82971c0437f851704d905260348b5d00aa462c08081de825300e401b8cf719de05dc080805480030004696852500ea343c16381eb004e03e468280ed0a5e055c69184bd0252052c02a80fb19e2011c325412980ae1d3c678804728d1000607c8d0500ea343c0348129000234340438d230292055c15f816c829300ec0a48d09006211fc2d34157809a07ac076806900ae1c0437f91bb1166242c4c084f90c4e18b419c8d2b19ee08ec68f849b19d1052601d80371a123b946774087897a1cdc9cd808680030ae4000412983d601d468780f91a0a03b4034805700da145c69184bd0e6e4e6c0438d0d032e2484af24087a5ea1cec137914b0f45009e03a8d0f01f2341407680570e061bfc0418087056a009c0f581491a5a0b742718d131a1a12b4094414983d60ad407680570a4a000468682cf1a2612b40b8898529a500060f580ed00ae1c0c37f800119e208dc68f849b02530a74b2d82568003012c38186ff053a248449288b311b200040664027856a021c04180f91a0a14bc03a8d0f00d21c0c380918b02ae05745ae8d01004e042c3138cf7029200e46898485225634b46868525009604a418e8cf102a7025c45440f98a5e01d4687806900ae1c0c380817912f604ac08282b51a0203e49bc931116ba189c013810b19ee00e40a48d13090a44ac6968d0d0a4a012c0948cf101c6025c8a741298e062e840948d22829333dc15a86ff0dfa052469682d709c6342410c8d0c829333dc680852f02e227e44728917099606746948d090aea187a07cc0690256340415a817900ea343c38186ff0442087c68f8cf101c6551c46c8925130a0a7468682cf154a344c0b88d2c80eb01a438186ff00ea))))) (q (q (q (ReplayFast.packedGroup 6 0x19c28d85131a4a348c1148d0f001e34140268105124631d448b8d0904fe0c14134400f800233e4007804b83da07d40fc8d0119e21a4c695400f8a72003c678966d01f6344c03489210ccd003e0c182291a1e14e40008cf90096100c8368d13001e3432025c7030dfe0404677804b1a1a293414e404b820233bc048800119f2015c39d804b0b2a177c06793b32436199c689404b8e761ac419580310c4e4bd41dc8d930281005e01e800119f225f44ba897712fe24a490d890711da005c682804b0a2201b4033851d0a36147c2898d271a4a34b4691805d19ee01a407d810119e233bc0fa803480bb23bc0008cf900921c0c380810d00ba22a40f581f5011e2e846784069800233e438186ff0306100c8368d13172e343202ec00119f254f40908ce907720e4c1f493331a25012e00b8d0512ea23bc4bf803d000233e40258d2700ea02dc67b818300ba03b407781a100d2343c6928d0d1a0219a435d8d1280bb02dc67b803d12fe012c693800119f2012402b806f056a017468782c5058e0afc6898d2d1a12218c1d7950a80bb000467c804900ae25fc01e806f056a012c69380b719ee060c4bb84371a4a01746788da90a7234b4a1c80b480bb012c69380b719ee060c4bc88cd12ea260401e80cd1a46017407f8a8119dd033638086ff01a902de01e897f002e341403a804b1a4e25d44778981000233e402480570e061c0437f810d1152033403780b7014e33c4687809119de03fc0698d130cd2097c692852b1a4603562cc84f681a7000467c82bb14c234341a18d1e819b005c682897f11da25f448e800119f2015c03280ed01ce03bc6878cef1a4a19a409086811a260e4c694819d0afa24ec68440b7800233e403a804900ae01bc0538d0f016e0d2468f40b7800233e4a9e83c9016b0d1468640a785720b1c15f816e80eb000467c804900ae07d40fb8cf11a3e0d2468780ed00de0ae41aa8d0c8097005c682897f11da000467c804b19ee043430593ca80d718cc1b4406981ce06fc677404b807a25d44bf80171a0a01a468080171a0a25e44e989771376241c02b804b038606fc6948cef0ac6039c12c86af113e48ea034c8ef000233e402480570e061c0473981ed022236943138633027622a46958d230772025c0498cf119de16f49df823d1a3e1bb46868345225e343c69680ed058e01ba025c975007a000467c80490e061c043038d290386340408888a901260764677401792ea00f400b804b1a4e182c0048cf6809725f4494804d12f223344bf8975007a000467c804900ae1c0c380804b1a4a01a406e810301ee03f40378d0f19e233bc09782c5057e02d40488d0d1a26342417e88a90f8e043467b4069809634940c3897d125201344ba8981007a000467c805d1a46099c69580072a7501764bf897d000233e402480570dfe1bf42958ae9056a01bc07280f119e2343c8248ee104be0b4c6968d0d1a26581c684404b830e25f4494804d002e17fc4ba898113fe000467c86ff0dfa041429a80550cf6599c15a884d0c4e1d741b48d2d1a4618d4836804a809b000467c86ff0a3a146c28f85131a4e34946968d23030e04142718635009731d4023cd0d1a26366c684401792fe23b40008cf9002e091c67b401792ea00f4004c00119f201243818701039606dc6778d01012604444544007800233e402487030e0208741138d0119e204440a9400180ae1c0437e80690002348400b8cf702260ce431380091a465384693851d000e536c26b4007802e33dc08980690012348ca708d27000e00046908607004f073c6944009800e01a400b8cf716ba087c67883390c4e07ac0048d2b025634040008d210e02144c02e80df04d1005e0348007025634040bc80011a4200f43818701021e009c0f5821f19e2011c04b88a9115625d446b82171a4e01ac2ff80172cce05cc2958d2527e2348a00bc0011a421c0401e8069000e04ac680810f004e087c67880470e06025c4548975042e349c00b898b0dfe189c32283691a45009e03480070256340408780011a42015c37f93790c4e009c4c183691a461914693860b286e085a013c069000e04ac680810f0002348401e87030e0225dc10b8d270c8a01ac691860d009a34a445580198126074c6774009800e05e40008d2100d21bfc1118d9516ba4de474d8d2319ee189c6938517165a56440aa4007800e01a40138d01045e34ac00c8cf70672012c31380091a45006600380271a0208bc695822b19e2000469080191a4e1474682805702aa25dc4838c08804f000469080191a4e1474682802719ee182c0aa942d2b65009e0008d210032349c28e806900ae1bfc19c8627004e012e03483391a0a012c07680ef1a1e349429480d4809701a419c86270002348400c8d270a3a001c05b8d04804f535c69189b913022cb200cc0071a0a0004690803d00d2015c0be80192d0e34040138d2b047233c402380e1012e096a013c17d00d20064b438d011a0a0ce467b815b0216001c0f580011a42015c0138d23024a165428180d919e1009e02b87010dfe1bf428989d10bfe05cc69294630b2e54fc4824019800e07ac68280011a421c0437f86fd0c4e190c3228d2b1a46144c596898312de25dc46c89db09aa156c0048d01003233c411b8d1f004e220436d40279a4616542cb87df1a4900660708d548013000469085130dfe) (q (ReplayFast.packedGroup 6 0x17406a8d250a42000467c80490e061c0402680191a0201ac6788195137222a4048807480d734940138d0500ba013400c8d0100d633dc02b81b90b7633bc2ca80e1037a34a2070c0eb0a421824270401980d633dc06a8521000233e410182011a3e33c400c956d1a510066290800119f2012402b87030e0208946898d5d13720064454406b81aa148400b8d21000233e402b81b71a0208046788009137234c46ae806a81ab00e401b826919ed013602e80271a0a34940008cf9009a33c41008d01037a34a402b81b719ee18240cf8075837233ba02ec0271a0a349402e8cf7000233e403a8111035101d669280271a0a017467b807519e2013406a81b704ee3402026c00119f218c40268d2a81ab000467c80490e061c0453f88f101aa22aa03acd25004e341402e8cf700ea033c06ac03704d1033e07280171a42000467c804900ae1c0c38088ab015a23c42ca8599027a348c313914c80eb017411a8cf680bb005c690800119f2012401c810d00ea34ac02e86270c6601346918cf1229a03942ca80ad0122025c67781b91a0102b63818701184901760008cf90a42017203ac00119f2043429080171a421c0437f863126c2283c50293890bfe23d469188ff1346156c2638cf110ae01ae4298d13278e34b2013cd250a42000467c80ef004e33dc0358d2b0c6207e4056406b8072005c690800119f201ac6778075015a18cc69180cf0bfe182447f85831a51033e000940b19f102b60008cf900bb283c02e88f880eb000467c81eb03ea01d4678898b277e00a42de8d2280d7000467c803900d602b40fa8cf1009a0172056c00119f2043401c804900ae1c0c3808251120a23bc4548a0f01220134678406b80ae243c03a825080bb015cb0840279a4a14840008cf9004e07b40fa81f71a0233c468f81c3069234a468781bf19de00dc2b08d5f00e9013600b8d21000233e431386332a9a348a013c0271a4900a638086ff0c6613e2013c0ef0a42009c014825d015a05446ec80171a42000467c863321de348a014c09b0492194c00b8d21000233e42ff8621242e189c31980851a461bbc8a6402781de14840008cf91a5618c46ec40178e021bf400b80271a4e147410b84d519ee033c0138d270dfa1c0400b851d09ae181c694821719ee000467c86ff0386340408881cf1a0a012c02680291a4501369f1944900d500a60148017004e349c10b8cf70e021bf428e84d50ab6135c3038d29039e3414025800119f2070c6808111007a012438195331b0e33c467780971156235c01a4029802e009c693821719ee1c0437e851d09aa156c26b86071a52073c682804b000233e40e18d0102221bfc2ca8dcf1a4654cc2d68cf11a5618c49db4027802e1c0437e802719ee01746928535005234140c38105009a135426b855b0bfe183433d86731a52208c0de8584809b01746928535005234140c3810500aa0ad40138cf70a3e144c0268d2d1a46248c31a8c75122e034e689819d1a1100a602e8d250052012e000804b19f100a60138cf700ba349429a803d000233e402480570dfa00a468981890cd24d1c687884d10c603b469687f50a3e2b22014c02719ee005c0008cf90e021bf40148d290c1a135c38d82a9206a147c69183b90786189c696912f1a1900a602e8d2501a633bc014857b0ada035425684971a1e129c68f40d58e021bf400b80d319de00a42ad84d50a26348c28f8d2d00ba34942b680e7004e33dc0008cf9021a015c87d90bd0df2241c1c9839f05fa505c684858119e21fec6a2402981ce0174692800119f2009c67b810d007a00a428f85131a5a348c53c95331a1e33c425694170fdd034e1f3802719ee017469282490a6a00f402b81c7287e15f46b88d010b2a0354014851f0a2634b4691953314f233c425289cc8053000467c804900ae00a40698d0f059229e469640d58fb603b40708d0f19e220142d589e681a7000467c804909623aa202ec02719ee005c38086fd0a36590426a860d0abe34a4677805d1a26074c68280d3000233e40f681c71a01034e07787010dfa005c28d84d50abe33bcb20860d1a52000467c81c71a024b6cab783eb028d02d60008cf901de189c9fd405d8e021bf400b851b09aa157c677802719ee59043068d2900ba074c682405d83121c0437e80172c8217fc02e871f1a59017607787010dfa005c28d84d50abe33bc0138cf72c82183469485ff007a000467c804900ae1bfc02e884d04ea0af416382c31a1a343c6ea8d0880bb03bc0c4800119f2015c0e38d0100ba23949ba839325bd01760f6804911e222f435c82b52745009e00b803d0e021bf402e8d2d0a3e13540138d05016a344c067800119f2012402b86ff0dfa19a468782c701da01bc4ef80b78fea1d6a05ac0271a0a1c0437e801700ba34b428f84d5030600f40008cf90dfe0b2407c8d0f016e349429a8107086e3b841698d0d1a1221546cd875d13be24aa013c6fd0e02005c02e8d2d0a3e13540e58cef0ac6009a02ec183002e00f438086fd0a72017426a84d70ab617fc0698d250452343c06a8d1301f2341408280b5162903e60008cf90092015c18940f18386340206ac0d31a4a1c0437e801700ba13540c18863080e545c0808d290ac633ba069c6fd0e02005c02e80b709a9033e69280b78abe157467781d91a5102d61f8867a80bb060c38186fd00da) (ReplayFast.packedGroup 6 0x740138d09002e3484689803b1a5a501c018926e8077006402b808c806f060495b811529aa0792013c0171a42001c2978027057e0b046878d13020e170a013c01900ae009c6968525011a344c01b89bf291500de00180171a42001c297800119f2012402b91bb2b4603742e18d0e804f000c00380171a42000467c80490e061c0437f80271a2600dc682810502fe06dc5528d011a1a044404996371b3500de00c8003000e005c690800119f2012402b804b01ce052c3708d2307720f0c0438d0c804f007400c8003002e3484003852f000233e40248057030218d420182291a0a0374687804b02960944691824f120d007600c8007002e34840008cf900ae1c0c37f86fd0bfe009c67780371a0a012c073801d242e1b841288d2300da14941dc8905120e24246df84bd1a5a021c4908917137a156c98e8d0d0cb234246cd884d0502344c1c98d4e806f009c67781a90032000c00b8d21000e14bc0008cf900921c0c3808111012622ac4788a7f03d608141008d2b0ba633c2013c5ff0032000467c81bf1a02009c0e58d048033189c00c4027a7f6019caeb401d8a2e1dd40144019800e005c6908001004e33e2001c007002e34840008cf9007200ec01b805f00c2016c67b8d0919de072c682804b0032349c00e85ff0006189c013c6310c6634ac1438d22803b005c6908007007233dc01d8d09006e33bc00c8d27020215e4297800119f2356c14484ed0b6e348c038864d1a5a18cc689882510b22b5a00cc1010a5e060c30d828900a9001e00b8d21000233e402b86ff0dfa349400c8d270a62001c68280ef003a00e401b805f19ee33bc0c1861b037e34040f693fb28c6189c4848677130a213462f885d1a59007669280071a0a03bc00c8d27002e34840008cf900ae1c0405380271a56007467b810d27fe09442ff8905120e242c4c088ef122e268c508950f1a46189c026401d9a4a001c68280271a5601d4677801d002e348400c8d27000233e40e18d292b7602d631395a0804f009c00e82330136029e01380071a0a00646938d25002e34840008cf9102a1e2440d81f703f2347c1a48d0f014e34a430987f9096616a412e80b5109a183c48689a713b228e444188a6816b001c68280570e99029e013801d000e34140008cf903ee347c1a48d0f0032349c00b8d2100ea029c67b861b0d0d029e0038d0519de34942b080ef002e34840008cf900ae12cc6e889071216484447289a31bca02e40908d4b05fa34241c9963f1a5901d600e80271a4a001c68280ef0032349c00b8d21000233e402481bf01ea33dc03a81eb03ee07e49df8d1f1a560d541a48c570b7e4b546868d0f1d2a1f1469182b92d2214542ff88e080eb34940038d05003a005c69080270032349c0df8cf7000233e408680ef00ae518c9ff8905120e242c2ff88ef122e268ca87953d0c4e01d4691804d897a453447f85950ab64954b34806d1a5a501cb1680d2804f0074678802719ee000467c810d000e341467881f51a4a03bc00b8d210032349c02b946327fe24142ff898111de543c313804d1a4643bc338404d8a2a0332013c0071a0a000467c81f51a4a015c0df81c319de34a40798614803b001c682800119f2340469280ef0032349c00b8d21009a024c677801d11ca23f401386a127f6189cad081e280eb34940038d0500ae03bc00b8d210032349c298800119f201244e782b5014e5b0c687818906920d141df4027800e34140008cf903da349407780171a42006469385310f1e206c69486130b06076447f8cf71a4656cc013860f016a18e44d389c5220a1a144d0819b1a262c9c40e404d800233e408880490e061c04455801d920e001c682800119f207b4692805728c5001e00b8d210032349c2988d25000233e402480570e061c040c3801d1a0204440038cef006e03ac04988ab1152238c464807519e203dc02a82b5009a22f467b85152c2a4fbc80e8d2280eb000467c81110402033a026c7010e06000467c801d1a0204440038cef006e012404988ab1246349407580171a420064693853100ae020c15a88bd00d2148c6964007800e072c67b4007802e348400c8d2703a634a40008cf9003a3404088804900ae1c0c3808039009a17fc091830f11c623b404b89d719e201ac0038d2b0c7219fc691855b1635001e003960a80d7000467c804900ae1c0c08880390e020c3c04b8cf10246238c4c0808f0dfe40d49f481eb1a560cec39a805d8b2a13f4691404d802e348400c8d2703a634a400e804d219e5a44415869d244d013600b8d210032349c0e98d290a6210ac00e81870dfe19ec4b68823054e54b200ec0750032349c00b8d21003a184c69485ff000233e40db8cf7021a061c2988d250092015c38186ff01d6067c0918cf111c603dc4908055056a0a74a2b8d0d0a462a94696401d802e348400c8d270a6200743139666803b000467c80171a4206dc67b810d0072349402487030e02007450788f1115606f40138d23236623fc3e181b919de56ac04885bb19e1009e38086ff077500760de8d29004e005c69080191a4e14c40008cf91a56083c1088cf11a3e16ec1a987e9227a007425e958c804f005c69080191a4e14c469287010dfe599c0dc864119de348c07585610a2a1c5c27c8cf1130216ec4ce95f68033000467c80271a0a00640868111035233da00cc0271a0a))) (q (ReplayFast.packedGroup 6 0x128484840cd8de2365c93140c787e2204205dd3211d2902de04d8c1d02a202dc3b38c50817320c462340b7905a4e8205ac109296d02ce8b0882523e102b6056885710a63612056cd8110aa367a055c60904b9029e70187f91c2d02861ad88d506b9025e8d28fff074241ca005c60d0a3e002a049c61d2a4d023e0958b5d03d102360c095c0810f3a648578f13214e1ee46e140758dfa0e2c32e4071895e418a036c86910861954889406b893a1dba034c0af270e077a030c2e511cd017e29e85a080bb0174071811880bb380c0748d3e80b71ed429f872e80af21b445d4053ad560472026c79900a5012e28d85d88093209c4484021850a0082023c77b1add00ee37a8037840e026a01ac24b013500ae66c8cdf11263372014c53904bd009e00b84a4803b181c12e4019877a54e449385fa802f102c53c948729d9004625c851309a5003e2ba9442801300c414740078af214bc0808897036a53e2001c62504b90006003800919ee003c69380190022012c68280171a5218240008cef037201ac6804001801e349c0048cf7002e34a430480070022012c6828105004e00640008cf9021a000c02480570e061c0437f80c7061e238c0478091130233c45d0805d01b5005e00380171a4214bc008804b1a0a15d408285e70b2a003c6938019000233e40048cf7021a000c02487030e021bfc0e98cef003a348c27e89831156024c0de8d00803b001c2d6801d1a55009e0f580118e021c0c0008cf9001233dc08680030092003c693801914fe23c445580171a42001c37f80110b2a373c69184bd0b5a16c46958cf1003a025c6778d010af2356c0e38ad280231c04381800119f2002467b810d0006012445588e5001e349c00b8d21000e14bcb108cef018e02446948cf10aea2d32007c009000e0044014802719e2003c00b8d21111e1f7a008c029004e33c40088d23001e33bc00b8d21000e14bc0008cf900ae572c2dd87810aea34041138d290d0634aa014c007004e33c407d80111a46000467c800919ee005c690852f0e061c0437f85950b6634ac31c84fd1312262c49488f9141e59ac1088d051a3e061c1aa80552a123432013c0111a46003c677800119f2002467b810d0006001c00b8d2100921c0c38086ff01be024445888ab1252260c0148595015a13f401384f7009604e4696806d1a0a0a7c0c38105154a3432014c7010e06000467c800919ee04340018049001e33bc04888ab11ae00d4003800119f2000c0048cf7021a003c67780490e021c0c04888ad119a012c68296b52b9500460078cef000233e40048cf7021a000c00380171a4201243818701097a5724695801d2be2189c0088cf10122083c90340118052005c69084bd001e33bc00395c91a560074af88627000233e407d93f90ab600440f582051af63402014c00f19de001c00b8d21097a5724695801d01ba039c07480df27f234146878cf10ad61d8c1a094cc8023002467b800119f2015c5078dbf11e200449088d052c2a16ec680401d800233e40048cf7021a000c00380490b2a16c467880df0122083c056400f800233e40048cf7021a005c69080070a5e015c2bc8101003a17fcb109679112e16540da80bb0246003c4718d2d1302009c58d8d22804f1c0437f851909ed007600b8d21000e15e40048cf70a5e000467c84ed003a262c47c8027141e012c6828187104a19ea013c007002e34842bc852f09da189c4128670803b005c69080071ab6348c5a2802b001e34b428c87010dfe13dc2ca9620801f001c00b8d2104ca0bf4080800919ee000467c94191a12003c48d88e902420e7c6898189080d003e0048cf70e061bf436c93b51a1a41446894009802e3484003852f003a186c0048cef0af22d14276802f1066549a004c0171a42007430d8183000e14bc0008cf900ae1bf400780091a1e19a40838229086e3b8416980371a2634b46868d09124624a428c83c3122e23dc691955b27fa0e4c3138133021604fa004c00f00ce005c690801d0c36000c003800119f20d9c0138d2d0a32348c25e88ff2b92156c695802911924844004890700223412014c007002e348405983c7012633c40508d00804f009c00e8183002e3484003852f0e061bf401488dd0076015403482d71246342448b8d488053003c0338027002e348400e861b0006001c297800119f20124381870112522474034810501f63414678804b012200a4482803b11b222b408595270332344c256870c8077001c0828d05009603ec01a8cf08053001c00b8d210a5e009c00e892900d203ec67881051a0a012c90d8034801f009c00e8003002e3484003852f000233e402480570e021bfc0148981124200dc68780e9117e27fc01d8d2d00d20414682800f1a4602d427c403b804e1bfc37e80b6806f00740c180171a42001c297800119f21bfc3348107086e3b8416980468053009c00e8003002e34840008cf90092015c37f86fd13ee22cc07380e91a0a343c20a858d1a5a21343ae4027802e348400e861b0306001c15a84371a1e0b1416382bf1a2634b4684871d19e9007600380171a42000467c8d270032007467780271a522d4c69185170052073c4c58d0511f239cc078401d803a006400380171a42000467c8d5b039606fc6918d051a02145c3cb8028804f1a8400e8007002e348405580271a1200ec16a80368077) (q (ReplayFast.packedGroup 6 0xdea001c09900d637f40718fa50032037416c80c500063f3c2bc852f0b86015400889fb16d2003c0d894590e0a0c7c059401186fe06d2001c06b1bfa038c7d28019018a19a47f180dd098a0044402837f10e615f42f08fe50b86181c001401180d637f40718fa50cd23f8c16c8099000e3f9c03280dd01ca0a74491892b11ca25dc4c580110b2a4f9c7ea85290b86299c7358ed90c16091a008c6691fc600640038fe701ba2d247f286071a3a3f54008871b0ab61c1438594890e323e32072c06b1bfa038c7d2801904c63e3418f9270818b01ac6fe80e31f4a0b6404c8019000e3f9c06e87e90fce1f744fd80c51faa2d245b48fcf01ca4f0c130826326d23e32072c92b13160da43138669010903163ee87e901ba347204cc00701ba32ac04c85af0fba3472050cfcf0032001c7f38a091f1a1c2c05040998e4e001c655914b0a5201ac6fe80e31f4a006404c82f7299a5092050cf8d01e62a8a04cc06b1bfa038c7d28727000e32ac8a58019207a14a47f380dd018a099435e857f0afa3f3c179833f22f23f145b18f8d0e1601cc5f98aa301e6097c2e180770c4a16a2039c3bd01ca3ecc16c805480d70064003809900d61c9c655914b00e63e941a68341207a1af2039c06b000e32ac03987dd1a8901ce1b38019000e01ac6558727229601cc65f880b1a8901cea17945b2c6501ae0398fb300d6006404c80a11f4a0d041a486bd1f8a0bf418f83bd1f1a03cc78540a180e63ecc035801901320a5c032836701421af41ae82fd01de56141968f8d01e6098ca23827c81df08c411b81eb1e923b641e18111274a594c9ad40a186ce01cc7d980071fce018c03283531f8a300c1de93a51242254c42a83fe80e701ac00c8073014202641a0837f0d7902860398019000e3f9c03280dd24e225ac17e8327062a030c7c6959904c651f414e8fcf1246245c38a407380d60a5c7d280731f8a02840358019052e001c7f3806506a603dca0e82fd2c661d040778f8d04c60a7449180f5122e1c547e740ef86a65074b198fd501ee0a9404c913b0652586cacc8fbf2a9608dc2f48ed90c9e3f8c3198c1681433e9400c8099000e1fac0788f8d2276202a039cfa5052e001c23280730fd603c47c682d51b4e28b2039c06b003202647d28465052e0064003835d05d60bcc1328fcf00e60dac1b8849101de3efc1d48f8c80e71cfc62a836f16f101ae1a68fa50fba1f8c0038fe70fea3362015cb191f9d00a64908953005212641ff40199ac629f40758fdd003201ac2ea802b22b217943e594330a9100ae152801900d6001c6b18a7d01d63f746a280731f2a32ac3a1802a80e7358c53e83450ba901ae1bf85d48033358c0758fdd14fa17540038fe700321e741a28f9500d61fac1c0802900e61cfc8a54073800e3f9c03380651faa32ac3af89f712424f0c13082632ca23e32035cd6314fa00640758fdd0b563fbc2ea402990aa214c7d986691fc500666b180eb1fba29f42ea8345069a0d04ac38f95299a47546b18a7d01d63f746a28fd50baa001c7f3855b22be15ec3e18fcf1fca12e400c85351fc6181c546897d12524f0c1308263239a3e3200ccd6314fa03ac7ee8d451faa12e400385d51fce53ac2ca93e7130625dcaa194fd1f19001e0148537000e358c2ea8a7d100e0b6ca768a79068a0d341a08d450b5645dc2c9400780e600a40038fc500323e9407180f71bf900662b78a790afe129a003c00700e6102c0144007805201cc7d280e31bfa50342be8fe508ca001c7e7853700c6019400c96c301f23e5407280fb0fd601ac0508f8d0bf6248c49088e512660dd41818fbf038a075c7a48e6b021e0cd2050c537014103ee01485371f4a038c6fe806300e6119400c96c301f23e5407280dd0ade32fc07d879f281a156c0038fcf00ce35147ea859309721c1426a897d125217ec0508f8c81f714dca2795990bd903e604c835706a21af2050d6c308ca11fc8058319014221ec5168b1680333f1416882dd05ae3e547d98c031f1a03cc00c40f781320d641a986bc81e73e347d9839b1d46075c7df40e587920ef476c817b1f6502ce7c68c8b01e63efc4fd81d71d4501ce01480dd00e629f46fe8d6301c63e9418a8327100e14dc2f69679227e02ca039c02901ba0bac03994870b565142039c0730baa030c03985d5296600a2039c02900e61f2c175959929d901ce53c80299fba30ac0758d6300520c8c7df8c2b01ca0d3481e8323064e11fc15288fb0692552c8f581a505f201cc2a4402981ca30ac1a0834d06923f740758d6301ba50342b885731f9e3f9407b847f00523f8c303825d0c4a075c21a8fbf105a2dca07bc0e518560d247e283451f2a3ecc1de849907ba2f6a079c3a1073639ac0c08fb281e33e5413180e31bfa0d9c61580651fce03c47e780f301eb0d9c2ea8c2b01c637f404c826505fa15e4297806701ba248c495891713161b6438294ff298e27c425b8fd5195613dc2ca945b28f903ce9e1829d1faa1c9cae240f19fce3e540718dfd06ce175403180670e1603bc17e8303281a3efc0eb81dd038a156c7358fe51e92043c306943709b503be7f3870b00ce019438a8915123e24844ef85fb0ec20ee4426847f081903965ec8fdd01ca37f2076d4a723ee202a074c1152805039e222805a81c310f40e2843481ab2f8462040d3a56646aa067d0b520ca) (ReplayFast.packedGroup 6 0x31e06383f125ae219208ac09f24be043a088cc43091d0076088801d16e21144062401d888a0072008c2a50021035615280d482270a946ce4111854a3662087c2a50e250436152885a82130a9447d4107854a5a82082c2a52541040e152926882030a94afc40ff854a36b207ec2a5166903ee15296c681f30a9491340f7854a4a9a07ac2a5199903ce1528cd481e30a945f740ef854a338a076c2a5189d03a61528cc881cb0a9457840e3854a2bb2070c2a517f103761528bc4819f0a9466e40c5854a309a061c2a5197503061528c76817b0a9464b40b1854a118a04bc2a50d8102461528b9880e328a495e85e6808342ac85785611b1500d601a8f1102c63a5a01ac16919c900863dc825c803f05fc8f1401d854a2e642218c4e8033024406f88cb0161005e518877e802b025c5d6400b83ca03a40f44003854a53943ee87bf05ea54ac8d5854d000620242c3880f16fa03041c0832101ba038406d834300160ccc138847f294e2094548400ba9ca44cc37b8587085e11540e881d70136092c50382a529ca44cc64686f70b0e1efc4048a9116762174a7a8509198e097400a8e8508be12c461940038f7e1f7417a9133003a53942f085e3283a000c24084832c361bdc6468021001610bc00b81e116ba00d200bc42f0bc654ec8e38ae5039a0a9431294e5191a1bdc548809b10ca1c3c00b8d9d04ba01c4742400b854a0bd43ee843b08fe00640058ae5036e525ca9d81610c4a2a44426882510ca03b400b8d6b291e41948488ead012e033c544837280170a940f487dd1522026c412804124a637cc20480ed0262005c525948e80070bd43ee941d0bc21efc8d5854d22660074a72843d25a20c8417a87dd135e35943c0950723320d846468383100e05840dd93550382402c392809b09fe007c001800b1ac5007e00f8c4717b6063c807400b9fce3f3c7358f8d0586002a00ed4e500660072020c7dd07e20e0c405401d8fba1efc00e96ab01862df41bf819300822094029818d22b6586c32b4041854a370200ec2a5230e2a441528041230e53943df92ab0a1a031464486f1104e02f4414846316e642c4598801d214502f641380410fba1efc863885d10c2202c40486c514d50106152918700822a4403bc82704b901061529187152217fc8c394e50fba1efc41292ab017a038c2f085e300ee03943d19133283a1304b0f86f70c920104a9d87e481cb0a943ee85ff2556038c2f185e100ee1efc412847f08c62dcc07680e50cd617bc1c183f105bd03962ff847f0fba4aac07185e30bc201dc43287b90b22458c951834f07bd038ea7287bf101216242c3880f29ea0b6c2c884c1018217bc0a640dd89060382019c32100650316983854b0b8e130c12940b3854a33ac050c2a50daa32ea04fc2a51521027637e8849102502661458c06811f11b45fd408b829e047a039cd91080101ae37f87d129cd003e435800e80cf1f745d7406588d625a49cc406388e21b3c2f54055a70e02bc0f04015802a39a47e586091cc500ae23b8191066d00a63f586b5105a228a00cc08f0d7d005673486070c1a399a008c0af26f2465c61b8888801f0e4423985f9142e082c2fc93b0800f001c6eb8f6303fa3ce2003c0071bda07cc709400783de08247d9400380520bac00780031f2a00640038fe701ba030c00a8323065e11740e283291f4a3e340718dfd06aa0d5cac280d904820c6c5b4878b002259140798c0317550056014801901860bf40018f95000e3f9c03180651f7e01540e381bf1fca39ac00a8fa5063e0c9c1a38f8d13ce00441d08283123623a409385ff0c1a00aa00ac06b003201540df8e6b038e3f947df802901860bac17e800f00063e540038fe700c6019c03280e31bfa0d54b1993bf2b0a4acc7e28fd50b2a0c2419684911f1a0e8400a81270bfe1834b4e8fce802b238c47489811272246c1ba827d050600543a484f680d7006401480c3001e01ac00c8055037e39ac0e38fbf0052030c17e80031f2a001c7f3806300ca0b341a2831f064e0d0c1a38f8d13ce091400883a10d8a0a0caca93da80ab000c7ca805500e60d141a1824280e7015401480190186003c035cfa501c637f406c85e480ab3d247df801900520bac00780031f2a001c7f380551f4a038c6fe8355277e56149598fc521ee0c2419694f908323e347e7870b183d01560018f95068e3d247df8029054a006406180031f2a001c7f3903d068a0c7c1a18f8d1f8a43dc0ea81af002210645954029801e000c7ca8019005237f40718fa5068e0cf4a0e85e5005237f40718fa500063e5400c800f068e0cf42b787a319c214a4a12402980063e5407c8018801f000c7ca8019001e3e940718dfd01f2001ca5c400f80063e5400c837f001d0046382870b0d363f3a007c8050ffe027c19e86bc800701ac6fe80e31f4a006406e8003001e20143ff838106fe027c2b7809d0d7a099425385e105e63f1403980a0801f000c7d9809900d637f40718fa5000e3f9c0318065001e0d2c7e283bd00520a82007c003013201ac6fe80e31f4a0064007808b0a5214bc7e78011063e369c2b7941d0b961792007c06b1bfa038c7d28019000602640078fcf00220b4c6d39424802300640038fe71f1a03cc2c7400f80d637f40718fa50032000c04c80dd0af22da40d88705001e53bc3908f8d01e6322a007c31f0166)))) (q (q (ReplayFast.packedGroup 6 0x5adc359817f007a070434c80af00de1a5c0d581ad0316026c282811b08fe047404982a30cde043c0b38254815b2ea460092c9188d024e23f811d0d6605fc01e81c10d3202bc0378031037e026c098812d0a0a02b4413809301be14b4aec9635055a12946bc8c3d189230cc0a884f310ae429206fc1dd03520894a7f951302a22754a918fed2aa5024e8e48d7907da024c1f0826f02a209b44ea40ad807a070423f86b30d3201bc34b81bf0a0a19bc6bd835506a609840d494a704e101be34a81fa807b1a64098812d0d6614140bf847f0bfe19f48e1960d26e6153c2aa86df023a188c4138093015e1e6404d81dd0096056c01e95231b5608b2025c79902d607f201ec1dd1b76056c33281d707da4dec1f0964901620abc7d0850f03963b84817824d279a00f433281350836037c025806f05823d3c7c581ed1dc5012e20d89a513ae02b429b804b0839037e3728d6101be37e2056c0ad0ac61aaa056c0ad1b3e159c6b4417f82fe06dc34c960d23c6525c1284073858a01ca0ffd1530b8208d44f841fda5660942028c1ff00a10036304856111a61aac00686ad13a501460288dc503fa3b32142c09b10f21bd4106c20d1289088e0e3819304460a148ad42b183b2034c13b42a9a312027a106cff904190a9e4458102854b025c07c8b6a854752f47e194c11d95084e11281a9048a10820f9c1f31b9107fe02881ff042636f200dc025178e2e6c00d8cd685430b84127429fa876192210bc1ad0d6e16948dc821684370bc410d429d83a621fc019411d887e1acc08e41698f6a52ba027c38b009d02560b48094829f053c04a416182c20252063c0c7012902d605a80948223044404a403380660252068c0d10129000e001809485331f5c04a40cd819a0252149c8c301290a3e52a809485133f8404a40d381a60252143c2b301290a163b8809485071d4404a405380a602520c9c19301290a066f3809484ff318404a406780ce02520cbc197012909f64d7809484f32cec04a427796fa025213ad44f012909b63fe809484d735bc04a4047808e0252134cd890129099e22d809484cb172404a42619a2a025212fcaa90129096e5ff809484b32dec04a4257a53e0252128c63d0129093e8d6809484930e1404a410d8fd60432122d4b50129035e06b80948487185c04a4241a96e025211ec739012908ee3f595ac84731fac5dd4237a4fe025211ac99f012908ce7c2809484631dac04a422f9886025207fc7eb01fd01ee03d8094845b2d5404a422ba9720252114cf530129089e3b98094844b54dc04a4223a3620252110d1350129087e4da8094843b4bec04a421ba266025210cd45b0129085e58f809484234aac04a420fa54a0252105d263012908269408094840f497c04a4205a5120252101d1f5012907ee8d7809483f31da404a41f7900602520f9c801012907c63fd809483cf1f7404a41e58fb602520eec7d9012907663e0809483a71efc04a41d18ef202520e7c777012907363f590e683970e1c04a41c786fe02520e2c5df0129070e2ee8094836b176c04a41b1901e02520d7c809012906a64088094833f03a407080c3033e03720d0c091029a2dda0cfca1301e5043e8e793bf0661025604a825d104e043a0c7c191031d067636589708337111c22c4199890e0f920cbc7db0e6101461088050809b1e8402641958aaa130a0c7d119084e1e1c489403980720c3a0c6c4f501d902962a480a483131bf44094153835a054a0b6c143131d03be9df815a808706440218449071a1e1c3c2842923ce5462027c475009d025604a8189184605b40778c4b230e1d9c93e8bf501361b0c3008391196e4cac36f8cc48313462404a416d812a461c62580ef0d4a33143548c730d4202542858cb70be25aa404d887502da11942ff85a917ea212409c91892d7e1f9c6118b9505ca589c1e986fd0dfe0a5c668876519b105ee0c4817b1c3a07ec84e41899f6e37bc1098fbe830f4d040228ca082f707fc9a44037848200da0bbd073279a42ba0b9c6751f7505c652f8d7907ee0e7c76f81f51c01004e4728917002505be062846b004905b69918094828f051c06e409d8bf202720b5c8370a9105a6404852f16a9059e0b3849f02d2059c24e8f9882d3124c0b3c16702d212ac81b41698966059e7cd84a91f6d059682084af20e505862ed814e82b730d45058d748243048407641579e6243140fb8fe482ab22540a487671735054e35982fa8293054c04d814d231205240a1825d0b522dc44128469032228dc1c4879a82a722545cd414fa35e498c3df8d7300cd053644f8aca82932e3c0a4814b8cc6026c5fb814b1702461c0a688a1172905365b68b8d0fce5af49319133170e1dac413833f22022e4c6bf825c8297461c5fb8b8d0136050c5b6846d23122dc4a888076829333fc5c7414388fe050c2278147912a2f1a0a1d189112a050c2228c28828722842228c2308a211145b884450286301cb5587f0828711141454141835a025a06dca4901b504fe09f8f471bf608247f2413f878a16d209ec5f110821b54972413b88960a4a07dc0fb1dba03b2097ca8b01c104ae44f8c3c82532cf40a8412798022284062412585ea346415841238716597a090cc47175210c45bb40b58fb202d208fcc2f18f22254060411da5ee042208ccc7915260092028c20f00a1045e0df82650c49) (q (ReplayFast.packedGroup 6 0xa2c07e4009828627ca002c20b001607ec373800d000a002434a80112772129c0fb8a46801b11fc00485a90416007c0fd800d02121b9c002800b0032004c0dd869102ca00040dc86df18d600240db869503161b8c008886500421d6413a825905c20d3c26283e104ba01bc40f910317722d9c5d29627173d008613580490041006657291211fda217c0d44013801600140fd81b903761b7c6358009036e003434886e30dce00440098ae5224209ac7f68105109a209423f81a9294a04240fc9435010d004e005800503f606e40dd86e7001a1a4437186df0022007c10591870026005623f8108802711942dd8c6b028a06dc0c5809b03ba11fc02e8d3b16420a3400a80131a0e0c1c5b240139802215c00940159c1a40ac6be8ff51ace0062009c03507da21943a381f9286a004c81d8e77208229b477840139ace48ac4af837700e6016428e8517072224d400a80d520063a4c21286090025007e0058005037606e4114400b801a07ec0028695001611fc10c80b0801700242d48005001200440fd86df0dce1a4400686950dc6077423f810904ba007c432808d00161ee41099621029e024a00fc00d001200440fd86df0dc6001434a86910dce209423f820b03ba073c0e881f910be50d400f94a509d2074c0188413004e07a42bc8066804f07e43a3825d0136458c0df83e104d6009c5ed8c49187a26cc619401f821209740ca87b904a606fc179804704ea09b400f400d835a00168c4820b260e07ec01e86e70136004400481dd01022094432804908fe042412e8005005a012c1a480410cca36ec0ad81db03ae0bb4058813509620bf4303800d1da9012e12e809b003e07cc6dd875305d900b60fd86df260e0014004825d0dc600f4008808110ca07e423f8109039e1d1c0248825109a119437386c303ba1b44020801f0b9a2c24a7b805f02ba01540ac806907b61a84016810b016249bc17e804b025230bca558c468097012c25784b11e19012e02584b31f563ec49218e5e809739d47a890312a5240b2020c1dd03ee0104058901b0d1e41aa020c1e303be1a3c4f3401f848202c4252818c800b002412e803d03f60044040847f021221940e78049104a1b8c37386df0eb2007c36881790efa52fc05a80b1031a00142579568803f07ec37386e30eb21b7c0408825007a0044432874708fe0424004825d008207e4a1a80490106007a020c04118c9007e04d869d0096094400f80708107004401e808108fe21940fc8747104a1a84347808303ee129a041c1fb0dce1b8c3ac800904ba07741208121230e0424232809b0132020c0a596610c76368a041c0e1019e26cc05e403da30e00f2006c08303ea0032041cd411bf24f846f14081801216a201ed307231200242d481fb0dbe1b9c371801108fe00f2038c0710102020c3048f231ede080471340839e4238941008f6c810336bc72582011ca901c646880710c1a181c6d98c931d4101c671c860b1c9a36d41008e58807b52ec0388a2904ee4484063818100790146028820c802307741058011051e020419f8224810300240ee96b710ba19c2037c747010207e41058465104a01bc06280cf017a21b453d406f8136219c0378c2114f6303a037d6a7084a25944fa806e8103082c2328825196a030c2128c14802300240ee96b70ce25af48849501002221740d44041996a4304061403d8136042405880ef03bd00460ee80092d6e19c40fd88252d7a0a4c884953b01365a44a80820b0022120c8c382771d36431c1a48343067e0cac0ca847f021202c414a815b04e2094a008c1f9040a0d0c0d4400990620022006c2011e8900260ee847f007a07ec36f86e70dc6026c00686b3008206b40d381ab0d2a00240e98827043646d408e80b103d200440408489237e0a8c129957709ba1892040c09b293a19e4151811700cd004604d8011081a0fb46bc4019860a0062004c1fb007a003402086950432002202fcc07181e305402f8c2080df333c65a8a25192100260ee847f007a003435981fb008206b434a809300de1b9c04d86e30dbe02540f48ffb277e02ec041808100124e1c08e88271fda12940b88ba8812b11fc01e800d03f601040d680b081270254058945880df07ec0ee803d001a010434a81ad0d661b7c23f8625104e0d8c049806f012b41ac81e81e8812707ec371803d0d66189436f8827001a010423f83632a02412c0d6826703b201be0588ffa80831acc36f81dd238658343cc85570aaa01041248625104e090c1b1904b228e0a62020c1e120365672006c827007a1acc0fd86df0dce0774aaf86250dc600348e1960d0f3215543d28094801b07ec37386e30dbe00f4359955f0c4a45340d381ab001a0a3c17984cc801b06ec0fd86df18d606e437186e708fe38a401e955f0d6619f40a28759023a00d40bb806f00620a440208093001a41ba020cd3700822ec2006c0931afa3a0c075800c80df18943d284e7152e06a201ec17f023611fc28286b30d3204c404d803d031606b40d581c1023a01bc1af86df2b06037c151866f021e059c05681a081bf00f4359806f06be1a5436f81312b0611fc0bf85050382047434c81ad037e026c232861d104e037c0a8866f256235ec1a982611fda09ac0d084a501322ea467e8c4681bf05cc0498d79104e548c8e48fed2bb2188caa981a88127215c565406f83ba) (ReplayFast.packedGroup 6 0x28c46608cb100f22ef202bc1d310fd015602a81f110c9014604d824b00a210bc6f98043105203ea01dc895033d00de04d84df232e0752001c8270642438c19080370006002401d959f0136082c37a8879043e050407c815680770c8401b800900764e5c994403b841600ea01bc32100ae000c004805b036a07140e180370136010c02f88270ce603e40c1817d16d610bc7fd405f8006002402d81b500c1016e004800303ca010c12f805703f6087c0cb806710f2016c02f8c5300c3209c04b405f83ca50342a9826480b70794a63807b03fd015e8c486f4806f209c8714003904e0c8404d80090006082c37d910921c600dcacf817d01b60752001c321000611ec994400380120c84871847f221203340218057034a10bca938003012e3fea001c32100120334871910900ae10cc00481d303ce08bc42e81af16320154001405781360a9412581d306b20d540524037806e4ac4142404b81ea332c66b8bfb197a2e6c04e8bc6809331440768c3d15ea3112021c3210012016a01ec5510dba1a7a014d65d0179007e06e92310189003e050809a8013002444d847f003e026c004803d02060064450800f008600a435b8d35024e037404880c3006b00849018b828053007c00480291142049c06e80e9006a01da021c0091142049c00f800900320ee497786c301ba002400f804b0a765afc2ad809b0086252c4b0949f01d1010e0048441003e006404d846d01d20644a4f837912ce24f445b81230d1a1a2440b85f30d5e128c9c1403985ce0ba401c403580320e44436809b293e00d42f9936f12c602f499b80c30a8e584c3749127019d00d69e7949e805b05b4614401f8ece040a00ac0dd189a0382004c03d020600246228049002a5aa435b850b024e03b44338029264630f423285f108fe2ea400f8963104a311c03c84890025007e5d4944b2d7e2dda004c035008630cc755800901da1ea4016801f013500b601680ed00121ea412e883928090026076847f0011010e153847f013603b45d4804300933aac12e401581da019c016847f002a00d400480491116026c0c886a715b605a43618a2b138a441460c84652b1d0126016847f01da00d4004801500ce012404d8c332b1234ba024c19118661b3456d4035805a46246004015802a3112016c0ff18a10056081938d1d56019c076825d002a1dfc0168a32802b040c8c48014805b019c755810502064624093932308ca03b412e8991223e0bb44198cff0cc6461c0848c3d2a22004a007c025001e0ee4016801901d900b6007848b2645003e0078cff018a03841c8886d005a030c007803500fa019c3d5809b08e604e4040946d017a01c429e87cf0da6012402f8cfb00ae168c6e58997132a266c1a48903129a103c77b821500c24dfa02bc0c3027200a442680bd0da611cc1c8884901ca038c06480ed00ae13bc8a68aa11e3e265c28e894d13624dfc31f817507de467202bc139005211cc424886d1e4a18ac27980cf104a4d44079829700ea01ba024c0e10186026c09c946d017a01f40388067015e465c9bc94bb02be057426f8db1005e042c044850700ae29bc01488570092490c7e4405782be00bc0ae80890a0e137ca5d919701c2030c05e80571ec212c4076405781361b4c0f785a319e638b44cb862b00ad0206b5e800e80e351b404d8f29232e4de426f8f771fb207bc718400f81d200b406180e1108e003c062402da46a198c033828b111a03b400c80bd01ca026c03880e900e6002c23f839108ce14f4016810919da527c1bc896512c6259c49e8999129a22dc2d1868d0a86032c40b85fd22ce048c1e883cf04c604dc01c407180e203b2039c6cd01d101c6038888d003101c61f4806f88fe0372033c067018101a60d193bc80cf047c0338bf7185d019e4138067000a30bc0a1825d01f231a42d481fb104a1b0c442940510ee316c518888b246a253404d801918ca2e0c23f8bb080cf2284617405f88e604e478c405d83b208f4122826925fd016e0e384570432507caab82ef05520ac4119828880b3068c50c405583a615b43d14047808e11e42388bda80971f9ca17401380262f6a023c08f18a100f68c48102806b00d4302803c808302bc638403d800a010437380350b9a4c34023804b007a1adc98381b90b0e45342dd81bb0ab6462400e85cd0ff2029c6b687172075012e0a28238808f00d42e68047261a462423f80b0808f00d498381a70d6e173498680410dce001401e9189003a1fe403e80292646011ca488d4d104e073473b903f01564102023c7f900fa00a4991809b008e209c432847f0096028c0e682db026608ec0f4404ba5760d542529187256a2f6a023c04710be0eda023c1cd05b2461c8924041a41200d201ec6e3241100d6b5e8005021a228449b403181ee0092013c89517f5004e009812f02a100660138018805b228406e402780262fda010c4692895004e00988a10031004e412918717e6004c002809b0032050c3d7814d17ce2fc400fc4bf04b900668c380e08027461c00988a101c1004e07081fb0dd21b0c008800502862f8c5f6934117e100460fd86ef0dd20582006c88b01360034008800f9092003a008c88b246a05848ac86c32d7a038404d819100222b6c5f1401188960a1c5b6400d911648d40b091590d865af463280c30136016c073844b050e2dd2005c09b0322))) (q (q (ReplayFast.packedGroup 6 0x11dc05b8211189200b40008c45006630cc2a0813b1b9a207c20f89cb1c6a1a32019c005003200246288c0108ee02dc4128c47006600bc5bb82e5003a096c59e4033800a0064600802f16ee0b9407687b7003a11840048c5108ee02dc1088c4900023114033810700d628cc50a402f800a00246288019180211dc05b809b08c211940f381c70506035c017824525fe09da017c82500a5006600284650002311462880ed0012010c190935501f6026c406808b008e062c14e8adb00cd00060028c510032026c0008477011606b46004001800a006423f8009005616a412e802d0002342c10b8825031900b60028c510012210c41f8bdb04223122000c00508fe3004084802b04ba006404d80ed18a200240168bdb091e0a045bb80b105ca4774987800123be1a840828a57148a152c2f891f90d2e30f436e8c32805b001423f8c5118022ea4076802b04ba16a400c809b001208444128c49188e1bfc3e8813d187a00b496c8c330aa22f3c10c807e805b001423f8ba918020e34084802b0ab203b46288a99153a002451e830b27ee2ddc11081048057209c0094019800a11fc5d4867d18a22a6454e80ed03d6068c19080b7260e3004033801917b6118403b88430f6a1aa48ec804f061a17dc2fa82e905ce510200cc47f175200241908c01071a068c9838067021207ac05b80ed104e084412e819918921dfc4db8c3c8027001404f401183921a440de817a800f0404003400b800a01dc66585ff08fe002a001c00502a2004443c80130086000c0128ccb18a232f40aa81432682019c03b8005004a1ef402b8c98800700440a880030f2a054400880030026010c04d847f01f60eac03b81508007001400980030dea21e4074847f104e097404d80dd003200bc10880ce8033037407680c3028a026c070818526f204e41f48f04802701dc002809b00260094665802d18a1004e009847f0031004e04d80e901860314015806e8023001404d815115960974008801301d200c401980c5006a033c10780bd2c724cec10880e0806b03140c880ed08e217cc3e8846f107e1e4403392cf033a28f400e80bd2306087435083b480670014009803101d2026c23f85f301ba00bc067820f104a02f407987d50dfa01b409280e0805f03b42f986ff0fa220fc036806301c20a740334013813611fc00c804301f6004a00cc09b0212004e1d5879480230014665847f000a002e01187f2800f1e440674005800e2b2c3b380050022004a002c009000a002c00c80e8801700bc0058767013617e4435847f109a0ee41f6883b0012227c5d4838b006620844a8820b08ca4dfa019c0070dfa02e2017c7670136002c23f83b90c4e001c004800501da20c40cf40118ece002c3138009000a1224b0481fa80170044003800b106a0372008c89f001600bc5d4400b801604ac0058033071a11241c9884d000e17fc0048005022a227c008820b0136311454e85410d9a11940c7819110e24b344b2896312ce25044a688b7230e150c34683ed025e205c2fe91fb074a0f3c41e82b704c6058c123803911c63734a0740338016002444f820b0906300200cc89f1889004644f93ae8017030c0058067002203b400c80bd111a026c0199189018900ce2368009000a01cc07480070bfe1104a4f819106f2258c4b3893d129a22dc091883d0f5a4cf412340118dd20042005d23501da156c1c9884d00320ee4206888d013611b40059189000e06840629461106203ca005c009000a02f404d807307ea03a442681dd0552071c1758219018a002c05481b31ec609cc0c980bf00b90066070936d003100be41a80068023002410f4007805e002400285a904ba03a400385f3002203b410380bd0032026c1dc80330122462400e96c1018900ce0048005050d00be00480050b5200bc8c38286805f461c004820b090600242d48007040e004c00881fb0d860974002801d005e30045b88c1b0f7a303a017c0090b52001c103809b041611940fd86c304ba00bc352818e805f00bc1c880090b52001c103809b0416119412e882510ce00146608c45171e2bbc98782e512ca258c92e893100660d9c954847f177900ce0048825000a33040e981dd041208946618747266e180cb0c402f801216a40038207013607ec361825d000a019c07c8045261e2e3a008c00903f61ba4003400da6620aac07840078416123423f8489001207ec00286f30022019c00986c3104a001c006886b005e03b461e8c47175221242fc91ff0dfa55ea017c00903f60014379801100ce026c3618825033e050c022814d04b9003600480050906306a003c009002607ec00286f3013600341438cb1171e311401a8bbc8007000c004882700b607ec02480570066016c02f8051015e0024413800303f6012402b887904ba026c0218047232e057c01b94bb02ba4d5c9828007005e10b408880892292209427480550082044c01d804a80ab00240fd934d0d42015469e845f0b16051a02fc009104e016c00181fb0092015c0e9854901a6079c0d84041813602147f2805f027e01045b7405f8136002421790c50066011a024c8790136010c033809701f2021421f804900be10bc86284711996061c012405f81f2025c04d82a5027e02bcaf1405b904e09749a6809b0086002436186f30dea08dc4128011002611fc033818d01f6067c3bf804510ce) (ReplayFast.packedGroup 5 0x26c0238013109a00240018001004a02cc06180e101ba2e0c4a7894b129a49744b08a3f001a1e443c680cf003e08c441281531a16019c079825d2c860242005c47f001600a400280010016001c009884d0012000c00b8417002205240a1809b17f62f1c8ee89631282006a008c005091e00240f382eb08fe004200bc0050016004c4268009000e000c00080171a16194200bc0050002002c32880050016000400381490f6e050c009884d0012000cb408217002e2fec5e3801b128228c443b88270231006e002800107d20e2c009935f0fe5005e000889500170014009884d0012001c001809b00020094070800b018a5a04685930901f6037404880bd07160fa48fc8a3f12824d7c00ac82501e5002e0028009000e105c24782810015004613e8203049e4efc111400b800a001c20b848f01c20e4401280130136011c42680090006000400e8091152a477c52291f9017a1b745e790fd21fe371c01e965d00ce0a7c00888ff0b624252003c47f000a00ac12e80090642004c00081090036002c01280c502de0374061874b108217c45e580bd129628f400a821100d2001a00ac005004a004c000800901c2005414b8205019e1bfc3c8962714ae040415080908017001419080010ca2005c00d8001112a0014015825d002600040058bfb197a068c30093070231005e0028867003600241908109005609740098211004600a40058bc7197a337c0d1838d260e574400b80668047001419086510001006e015825d000200241908013004608441f18059005a225400d402d800a0094062816f01ba033c05e80e9071a1bfc41f96b10ead008e190810900560974011802d018a038406e802f03460ecc8be8d0300ce14ec35080130002002441280f3033609fc048402f800a00ac12e884300120c84000816f018a21a400980e90be608fc51e8757104a02f407986eb0dfa062412b8a570122019c07c879304fd00b601480238026006e4128005004a00ac00483210212097466b80230f5e332c0d183b322fa340c03381190efe134400d8a33038e013492e92be805322540004019800a1b0c04d80310dae00a2000c005013e00140008c4518a203b4004884d00060c84600802f0066019c083853f003230f41f18bdb104a311c01f8b7704fe01da00cc00501da00cc03387b50002041c004884d00060c84600802d0032311462886c723fe22dc52188830f1a0c345634033800a0004004884d000600bc06c801918a2079c2a381b5044e09e43a39129189100be0028001188a30cc2a080ed1c6a00640168c510eae28f48c190f100ed00660028019180200bc5bb82e501da1edc230800918a2)) (q (ReplayFast.packedGroup 3 0x19c0cd80908023001400680090016004c426800700061cb406280dd004a0844067883f0fa2000404d847101c603943c8806514820c2c0c5925d01224c1c413822b00ce0eb412e400d80022254002800d0f5e00240058013109a001c001847f0e5a00040a1809b178e30a4413825d00220524110821900ce046429d877f218213445198747132258c4068401184f60084882829a801b001400980290fe5002e0028001001a009c0028001001a050c23f800b0026213400480070006026c0f38011178e32f45c1894b127e006c9dd814904e6342c0e382eb0326123c1b0824f277d00460008895001b001423f800b000e) (ReplayFast.packedGroup 1 0x9800d002a11fc002800d004a002c009884d0012001c001809b00021cb406e80c500221b5c00c800f017a09742a88bcf0432)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43440 : (runProg 6 (evenMask 217) (s43440,get4 s43440 0) p43440).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6665 := (m.poolC false [39, 51] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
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
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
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
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h96 h112 h122
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s43440 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z2897,Z7520,(R u1 Z4 1)⟩,⟨Z716,Z3800,Z716,Z716⟩,⟨Z1420,(R (R (R Z5514 u48 48) u96 96) u112 112),Z1420,Z1420⟩,⟨Z2140,Z6949,Z2140,Z2140⟩⟩,⟨⟨(R u68 Z168 68),(R u64 Z3221 64),Z7707,(R u68 Z168 68)⟩,⟨Z888,(R (R Z4394 u48 48) u112 112),Z888,Z888⟩,⟨(R u87 Z1593 87),Z5707,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2302,Z7116,Z2302,Z2302⟩⟩,⟨⟨(R u68 Z373 68),Z3446,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1084,Z4688,Z1084,Z1084⟩,⟨Z1803,Z6253,Z1803,Z1803⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7242,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),Z3642,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u87 Z1215 87),(R (R Z5131 u48 48) u112 112),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z1967,Z6834,Z1967,Z1967⟩,⟨Z2718,Z7395,Z2718,Z2718⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R u57 Z2929 57) u58 58),Z7595,(R u65 Z24 65)⟩,⟨Z737,Z3858,Z737,Z737⟩,⟨Z1464,(R (R Z5567 u48 48) u112 112),Z1464,Z1464⟩,⟨Z2180,Z7009,Z2180,Z2180⟩⟩,⟨⟨(R u65 Z212 65),(R u64 Z3279 64),Z7744,(R u65 Z212 65)⟩,⟨(R Z942 u23 23),(R Z4446 u96 96),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1617,Z5760,Z1617,Z1617⟩,⟨Z2348,Z7153,Z2348,Z2348⟩⟩,⟨⟨(R Z461 u14 14),Z3498,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1115,Z4950,Z1115,Z1115⟩,⟨(R u4 Z1836 4),Z6537,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2605,Z7267,Z2605,Z2605⟩⟩,⟨⟨(R u78 Z628 78),Z3691,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1305,Z5325,Z1305,Z1305⟩,⟨Z1998,Z6878,Z1998,Z1998⟩,⟨(R u117 Z2751 117),Z7428,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u57 Z3011 57),Z7648,(R u68 (R u65 Z63 65) 68)⟩,⟨Z754,Z3884,Z754,Z754⟩,⟨Z1501,(R Z5623 u96 96),Z1501,Z1501⟩,⟨Z2220,Z7037,Z2220,Z2220⟩⟩,⟨⟨(R u78 Z269 78),Z3353,Z7784,(R u78 Z269 78)⟩,⟨(R u4 Z984 4),Z4548,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1698 65),(R (R Z5817 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2395 u112 112),Z7184,(R Z2395 u112 112),(R Z2395 u112 112)⟩⟩,⟨⟨Z518,Z3566,Z518,Z518⟩,⟨(R u87 Z1158 87),(R (R Z5014 u48 48) u112 112),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u53 Z1885 53),Z6726,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2662 u113 113),Z7300,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u78 Z684 78),Z3730,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1348,(R (R Z5399 u48 48) u112 112),Z1348,Z1348⟩,⟨Z2024,Z6906,Z2024,Z2024⟩,⟨(R u117 Z2783 117),Z7451,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R u122 Z3094 122),Z7676,(R u4 Z151 4)⟩,⟨Z811,(R Z4262 u96 96),Z811,Z811⟩,⟨(R u78 Z1546 78),Z5670,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2267 u48 48),Z7072,(R Z2267 u48 48),(R Z2267 u48 48)⟩⟩,⟨⟨(R u4 Z339 4),Z3393,Z7837,(R u4 Z339 4)⟩,⟨Z1023,(R (R Z4652 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1749,(R (R Z5847 u48 48) u112 112),Z1749,Z1749⟩,⟨Z2440,Z7205,Z2440,Z2440⟩⟩,⟨⟨Z546,Z3591,Z546,Z546⟩,⟨(R u87 Z1179 87),(R (R Z5041 u48 48) u112 112),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1939,Z6788,Z1939,Z1939⟩,⟨Z2692,Z7347,Z2692,Z2692⟩⟩,⟨⟨(R u78 Z700 78),Z3757,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R Z1391 u89 89) u123 123),(R Z5441 u96 96),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨Z2068,Z6926,Z2068,Z2068⟩,⟨(R u117 Z2844 117),Z7479,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z2906 u128 128),Z7527,(R u1 Z9 1)⟩,⟨Z720,Z3806,Z720,Z720⟩,⟨Z1436,Z5528,Z1436,Z1436⟩,⟨Z2149,Z6976,Z2149,Z2149⟩⟩,⟨⟨(R u68 Z172 68),(R (R (R Z3259 u123 123) u125 125) u128 128),Z7719,(R u68 Z172 68)⟩,⟨Z903,(R Z4422 u96 96),Z903,Z903⟩,⟨(R u87 Z1597 87),(R (R Z5718 u48 48) u112 112),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2319,Z7123,Z2319,Z2319⟩⟩,⟨⟨Z384,Z3471,Z384,Z384⟩,⟨Z1093,Z4722,Z1093,Z1093⟩,⟨Z1814,Z6361,Z1814,Z1814⟩,⟨Z2573,Z7248,Z2573,Z2573⟩⟩,⟨⟨(R u68 Z592 68),Z3649,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1234 u96 96),Z5147,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z1971,Z6842,Z1971,Z1971⟩,⟨(R u53 Z2726 53),Z7405,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u122 (R u121 Z2976 121) 122),Z7628,(R u65 Z29 65)⟩,⟨Z741,Z3868,Z741,Z741⟩,⟨Z1472,(R (R Z5571 u48 48) u112 112),Z1472,Z1472⟩,⟨Z2190,Z7013,Z2190,Z2190⟩⟩,⟨⟨(R u65 Z219 65),Z3317,Z7751,(R u65 Z219 65)⟩,⟨Z952,(R Z4462 u96 96),Z952,Z952⟩,⟨(R u64 Z1621 64),(R (R Z5770 u48 48) u112 112),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2365,Z7160,Z2365,Z2365⟩⟩,⟨⟨(R u78 Z467 78),Z3505,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1119,(R (R Z4972 u48 48) u112 112),Z1119,Z1119⟩,⟨(R u68 Z1851 68),Z6553,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2621,Z7278,Z2621,Z2621⟩⟩,⟨⟨(R u78 Z633 78),Z3710,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1325,(R (R (R Z5345 u48 48) u96 96) u112 112),Z1325,Z1325⟩,⟨Z2005,Z6886,Z2005,Z2005⟩,⟨(R u53 Z2755 53),Z7434,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u57 Z3015 57),Z7657,(R u4 (R u1 Z90 1) 4)⟩,⟨Z758,Z3951,Z758,Z758⟩,⟨Z1507,(R (R (R Z5633 u48 48) u96 96) u112 112),Z1507,Z1507⟩,⟨(R (R Z2236 u105 105) u123 123),Z7043,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩⟩,⟨⟨Z290,Z3372,Z7797,Z290⟩,⟨(R u4 Z990 4),(R (R Z4564 u48 48) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1720,(R (R Z5821 u48 48) u112 112),Z1720,Z1720⟩,⟨Z2414,Z7191,Z2414,Z2414⟩⟩,⟨⟨Z523,Z3572,Z523,Z523⟩,⟨(R u87 Z1163 87),Z5021,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u117 Z1903 117),Z6736,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2667,Z7304,Z2667,Z2667⟩⟩,⟨⟨(R u78 Z688 78),Z3737,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1358,Z5417,Z1358,Z1358⟩,⟨Z2028,Z6910,Z2028,Z2028⟩,⟨(R u117 Z2788 117),Z7462,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R u57 (R u53 Z3116 53) 57),Z7685,(R u4 Z155 4)⟩,⟨Z833,Z4308,Z833,Z833⟩,⟨Z1556,(R (R Z5680 u48 48) u112 112),Z1556,Z1556⟩,⟨Z2276,Z7078,Z2276,Z2276⟩⟩,⟨⟨(R u4 Z346 4),Z3417,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u53 Z1043 53),(R (R Z4662 u48 48) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1762,(R (R Z5851 u48 48) u112 112),Z1762,Z1762⟩,⟨Z2444,Z7217,Z2444,Z2444⟩⟩,⟨⟨(R u4 Z555 4),Z3596,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1195,Z5086,Z1195,Z1195⟩,⟨Z1949,Z6801,Z1949,Z1949⟩,⟨Z2697,Z7364,Z2697,Z2697⟩⟩,⟨⟨(R u78 Z704 78),Z3780,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1395,Z5463,Z1395,Z1395⟩,⟨Z2079,Z6930,Z2079,Z2079⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7490,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z2910 u128 128),Z7553,(R u1 Z14 1)⟩,⟨Z724,Z3833,Z724,Z724⟩,⟨Z1444,Z5541,Z1444,Z1444⟩,⟨(R Z2161 u58 58),Z6987,(R Z2161 u58 58),(R Z2161 u58 58)⟩⟩,⟨⟨(R u1 Z176 1),(R u64 Z3265 64),Z7727,(R u1 Z176 1)⟩,⟨Z914,(R Z4430 u96 96),Z914,Z914⟩,⟨Z1608,(R (R Z5732 u48 48) u112 112),Z1608,Z1608⟩,⟨Z2325,Z7129,Z2325,Z2325⟩⟩,⟨⟨(R u1 Z398 1),Z3477,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1103,Z4732,Z1103,Z1103⟩,⟨Z1818,Z6455,Z1818,Z1818⟩,⟨(R Z2585 u58 58),Z7252,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨Z615,Z3675,Z615,Z615⟩,⟨(R u57 Z1248 57),(R (R Z5172 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1975,Z6857,Z1975,Z1975⟩,⟨(R u53 Z2732 53),Z7411,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u122 (R u121 Z2980 121) 122),Z7638,(R u65 Z33 65)⟩,⟨Z745,Z3876,Z745,Z745⟩,⟨Z1481,(R Z5597 u96 96),Z1481,Z1481⟩,⟨Z2196,Z7022,Z2196,Z2196⟩⟩,⟨⟨(R Z249 u14 14),Z3325,Z7760,(R Z249 u14 14)⟩,⟨(R u87 Z961 87),(R (R Z4488 u48 48) u112 112),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u64 Z1625 64),(R (R Z5789 u48 48) u112 112),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2379,Z7173,Z2379,Z2379⟩⟩,⟨⟨(R u78 Z479 78),Z3531,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1123,(R Z4989 u96 96),Z1123,Z1123⟩,⟨(R u68 Z1859 68),Z6589,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2635,Z7287,Z2635,Z2635⟩⟩,⟨⟨Z640,Z3719,Z640,Z640⟩,⟨(R u122 Z1329 122),(R (R Z5356 u48 48) u112 112),(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨Z2010,Z6895,Z2010,Z2010⟩,⟨(R u53 Z2759 53),Z7439,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3061,Z7663,(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z780 u14 14) u48 48),Z4116,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1515,(R (R (R Z5637 u48 48) u96 96) u112 112),Z1515,Z1515⟩,⟨(R (R Z2241 u105 105) u123 123),Z7053,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩⟩,⟨⟨(R Z304 u23 23),Z3378,Z7805,(R Z304 u23 23)⟩,⟨(R u68 Z1006 68),Z4588,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1729,(R (R Z5839 u48 48) u112 112),Z1729,Z1729⟩,⟨Z2418,Z7195,Z2418,Z2418⟩⟩,⟨⟨Z532,Z3579,Z532,Z532⟩,⟨(R u87 Z1167 87),(R (R Z5029 u48 48) u112 112),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u117 Z1911 117),Z6752,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2673,Z7332,Z2673,Z2673⟩⟩,⟨⟨(R u78 Z692 78),Z3743,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1364,(R (R Z5424 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2034,Z6915,Z2034,Z2034⟩,⟨(R u53 Z2817 53),Z7466,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R u64 Z3172 64),Z7692,(R u68 Z160 68)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z4344 u48 48) u112 112),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1563,(R (R Z5688 u48 48) u112 112),Z1563,Z1563⟩,⟨(R Z2289 u112 112),Z7091,(R Z2289 u112 112),(R Z2289 u112 112)⟩⟩,⟨⟨(R u4 Z353 4),Z3424,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u117 Z1059 117),(R (R Z4667 u48 48) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1770,Z6061,Z1770,Z1770⟩,⟨(R Z2448 u112 112),Z7228,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u4 Z563 4),Z3621,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1202,(R (R Z5108 u48 48) u112 112),Z1202,Z1202⟩,⟨Z1957,Z6822,Z1957,Z1957⟩,⟨Z2703,Z7375,Z2703,Z2703⟩⟩,⟨⟨Z708,Z3786,Z708,Z708⟩,⟨Z1401,(R (R Z5481 u48 48) u112 112),Z1401,Z1401⟩,⟨(R u57 Z2086 57),Z6937,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z2874 64),Z7507,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u57 Z2922 57),Z7578,(R u65 Z20 65)⟩,⟨Z733,Z3840,Z733,Z733⟩,⟨Z1450,Z5556,Z1450,Z1450⟩,⟨(R u122 Z2176 122),Z6996,(R u122 Z2176 122),(R u122 Z2176 122)⟩⟩,⟨⟨(R u65 Z202 65),(R u64 Z3271 64),Z7736,(R u65 Z202 65)⟩,⟨Z919,(R (R (R Z4441 u48 48) u96 96) u112 112),Z919,Z919⟩,⟨(R u64 Z1613 64),(R (R Z5737 u48 48) u112 112),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R (R Z2344 u105 105) u125 125),Z7133,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3491,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1108,(R Z4939 u96 96),Z1108,Z1108⟩,⟨(R u4 Z1828 4),Z6517,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u122 Z2600 122),Z7259,(R u122 Z2600 122),(R u122 Z2600 122)⟩⟩,⟨⟨(R Z621 u14 14),Z3684,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1296,(R (R Z5176 u48 48) u112 112),Z1296,Z1296⟩,⟨Z1984,Z6870,Z1984,Z1984⟩,⟨(R u117 Z2740 117),Z7424,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u57 Z3001 57),Z7644,(R u4 (R u1 Z37 1) 4)⟩,⟨Z749,Z3880,Z749,Z749⟩,⟨(R Z1497 u125 125),(R Z5607 u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2207,Z7027,Z2207,Z2207⟩⟩,⟨⟨(R Z254 u14 14),Z3339,Z7773,(R Z254 u14 14)⟩,⟨(R u4 Z976 4),Z4516,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u1 Z1663 1),(R (R Z5799 u48 48) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u78 Z2384 78),Z7179,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨Z512,Z3548,Z512,Z512⟩,⟨Z1127,Z5003,Z1127,Z1127⟩,⟨(R u68 Z1864 68),Z6715,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2646,Z7296,Z2646,Z2646⟩⟩,⟨⟨(R u78 Z680 78),Z3725,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1341,(R (R Z5383 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2018,Z6899,Z2018,Z2018⟩,⟨(R u53 Z2763 53),Z7447,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3072,Z7670,(R u4 Z147 4)⟩,⟨(R (R Z784 u14 14) u48 48),(R (R Z4164 u48 48) u112 112),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1535,(R Z5652 u96 96),Z1535,Z1535⟩,⟨(R Z2263 u48 48),Z7064,(R Z2263 u48 48),(R Z2263 u48 48)⟩⟩,⟨⟨(R u87 Z327 87),Z3385,Z7821,(R u87 Z327 87)⟩,⟨(R u68 Z1013 68),Z4619,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1737,(R (R Z5843 u48 48) u112 112),Z1737,Z1737⟩,⟨(R Z2423 u48 48),Z7199,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨Z541,Z3585,Z541,Z541⟩,⟨(R u87 Z1175 87),(R (R Z5037 u48 48) u112 112),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1919,Z6767,Z1919,Z1919⟩,⟨Z2688,Z7337,Z2688,Z2688⟩⟩,⟨⟨(R u78 Z696 78),Z3750,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1375,(R Z5435 u96 96),Z1375,Z1375⟩,⟨(R Z2056 u48 48),Z6922,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2834 117),Z7474,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R u122 Z3201 122),Z7699,(R u68 Z164 68)⟩,⟨Z879,(R Z4370 u96 96),Z879,Z879⟩,⟨Z1572,(R (R Z5692 u48 48) u112 112),Z1572,Z1572⟩,⟨(R Z2293 u112 112),Z7110,(R Z2293 u112 112),(R Z2293 u112 112)⟩⟩,⟨⟨(R u68 Z366 68),Z3430,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u117 Z1067 117),(R (R Z4672 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1789,Z6193,Z1789,Z1789⟩,⟨(R Z2452 u112 112),Z7234,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u68 Z577 68),Z3635,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1208,(R Z5122 u96 96),Z1208,Z1208⟩,⟨Z1963,Z6826,Z1963,Z1963⟩,⟨Z2710,Z7384,Z2710,Z2710⟩⟩,⟨⟨Z712,Z3794,Z712,Z712⟩,⟨Z1412,(R (R Z5492 u48 48) u112 112),Z1412,Z1412⟩,⟨(R u57 Z2095 57),Z6941,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z2879 64),Z7514,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2898,Z7524,(R u1 Z5 1)⟩,⟨Z717,Z3801,Z717,Z717⟩,⟨Z1424,(R Z5519 u96 96),Z1424,Z1424⟩,⟨Z2141,Z6972,Z2141,Z2141⟩⟩,⟨⟨(R u68 Z169 68),Z3237,Z7708,(R u68 Z169 68)⟩,⟨Z890,(R (R Z4396 u48 48) u112 112),Z890,Z890⟩,⟨(R u87 Z1594 87),(R (R Z5710 u48 48) u112 112),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2308,Z7118,Z2308,Z2308⟩⟩,⟨⟨(R u68 Z377 68),Z3467,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1087,Z4692,Z1087,Z1087⟩,⟨Z1805,Z6305,Z1805,Z1805⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7243,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),Z3644,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u87 Z1218 87),Z5134,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z1968,Z6836,Z1968,Z1968⟩,⟨(R u53 Z2722 53),Z7399,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u122 (R u121 Z2973 121) 122),Z7599,(R u65 Z25 65)⟩,⟨Z738,Z3859,Z738,Z738⟩,⟨Z1469,(R (R Z5568 u48 48) u112 112),Z1469,Z1469⟩,⟨(R u122 Z2182 122),Z7010,(R u122 Z2182 122),(R u122 Z2182 122)⟩⟩,⟨⟨(R u65 Z213 65),(R u64 Z3282 64),Z7745,(R u65 Z213 65)⟩,⟨(R Z943 u23 23),(R Z4448 u96 96),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1618,(R (R Z5761 u48 48) u112 112),Z1618,Z1618⟩,⟨Z2353,Z7155,Z2353,Z2353⟩⟩,⟨⟨(R Z462 u14 14),Z3500,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1116,(R (R Z4959 u48 48) u112 112),Z1116,Z1116⟩,⟨(R u4 Z1837 4),Z6541,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u122 Z2606 122),Z7268,(R u122 Z2606 122),(R u122 Z2606 122)⟩⟩,⟨⟨(R u78 Z629 78),Z3692,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1310 u58 58),(R Z5327 u96 96),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2001,Z6881,Z2001,Z2001⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z7430,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u57 Z3012 57),Z7649,(R u68 (R u65 Z64 65) 68)⟩,⟨Z755,Z3885,Z755,Z755⟩,⟨Z1502,(R Z5624 u96 96),Z1502,Z1502⟩,⟨Z2222,Z7038,Z2222,Z2222⟩⟩,⟨⟨(R u78 Z274 78),Z3355,Z7788,(R u78 Z274 78)⟩,⟨(R u4 Z986 4),Z4549,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R Z5818 u48 48) u112 112),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2401,Z7185,Z2401,Z2401⟩⟩,⟨⟨Z519,Z3568,Z519,Z519⟩,⟨(R u87 Z1160 87),Z5015,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u53 Z1888 53),Z6727,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R (R Z2663 u113 113) u123 123),Z7301,(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩⟩,⟨⟨(R u78 Z685 78),Z3732,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1349,(R (R Z5400 u48 48) u112 112),Z1349,Z1349⟩,⟨Z2025,Z6907,Z2025,Z2025⟩,⟨(R u117 Z2785 117),Z7455,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3098,Z7679,(R u4 Z152 4)⟩,⟨(R u1 Z814 1),Z4274,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1548 u96 96),Z5671,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2268 u48 48),Z7074,(R Z2268 u48 48),(R Z2268 u48 48)⟩⟩,⟨⟨(R u4 Z340 4),Z3412,Z7838,(R u4 Z340 4)⟩,⟨(R u53 Z1030 53),(R (R Z4656 u48 48) u112 112),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1755,(R (R Z5848 u48 48) u112 112),Z1755,Z1755⟩,⟨Z2441,Z7210,Z2441,Z2441⟩⟩,⟨⟨(R u4 Z548 4),Z3593,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u87 Z1180 87),Z5074,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1942,Z6790,Z1942,Z1942⟩,⟨Z2693,Z7350,Z2693,Z2693⟩⟩,⟨⟨(R u78 Z701 78),Z3763,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1392 u123 123),(R (R Z5447 u48 48) u112 112),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2072,Z6927,Z2072,Z2072⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7480,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z2907 u128 128),Z7528,(R u1 Z11 1)⟩,⟨Z721,Z3808,Z721,Z721⟩,⟨(R Z1441 u96 96),Z5530,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2151,Z6980,Z2151,Z2151⟩⟩,⟨⟨(R u68 Z173 68),(R (R (R Z3260 u123 123) u125 125) u128 128),Z7720,(R u68 Z173 68)⟩,⟨Z908,(R Z4424 u96 96),Z908,Z908⟩,⟨Z1598,Z5724,Z1598,Z1598⟩,⟨Z2320,Z7124,Z2320,Z2320⟩⟩,⟨⟨Z387,Z3472,Z387,Z387⟩,⟨Z1098,Z4724,Z1098,Z1098⟩,⟨Z1815,Z6383,Z1815,Z1815⟩,⟨Z2576,Z7249,Z2576,Z2576⟩⟩,⟨⟨Z599,Z3651,Z599,Z599⟩,⟨(R u57 Z1239 57),(R (R Z5150 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1972,Z6843,Z1972,Z1972⟩,⟨(R u53 Z2728 53),Z7406,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u122 (R u121 Z2977 121) 122),Z7633,(R u65 Z30 65)⟩,⟨Z742,Z3873,Z742,Z742⟩,⟨Z1473,Z5575,Z1473,Z1473⟩,⟨Z2191,Z7014,Z2191,Z2191⟩⟩,⟨⟨Z228,Z3319,Z7754,Z228⟩,⟨(R u87 Z954 87),(R Z4464 u96 96),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u64 Z1622 64),(R (R Z5771 u48 48) u112 112),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R (R Z2370 u14 14) u48 48),Z7161,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩⟩,⟨⟨(R u78 Z472 78),Z3506,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1120,Z4973,Z1120,Z1120⟩,⟨(R u68 Z1853 68),Z6557,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2622,Z7279,Z2622,Z2622⟩⟩,⟨⟨(R u78 Z634 78),Z3712,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1326,(R Z5346 u96 96),Z1326,Z1326⟩,⟨Z2007,Z6889,Z2007,Z2007⟩,⟨(R u53 Z2756 53),Z7436,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3024,Z7658,(R u4 (R u1 Z91 1) 4)⟩,⟨Z764,(R (R Z4094 u48 48) u112 112),Z764,Z764⟩,⟨Z1509,(R (R (R Z5634 u48 48) u96 96) u112 112),Z1509,Z1509⟩,⟨(R (R Z2238 u105 105) u123 123),Z7045,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩⟩,⟨⟨Z296,Z3373,Z7799,Z296⟩,⟨(R u68 Z999 68),Z4566,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1723,(R (R Z5822 u48 48) u112 112),Z1723,Z1723⟩,⟨Z2415,Z7192,Z2415,Z2415⟩⟩,⟨⟨Z526,Z3574,Z526,Z526⟩,⟨(R u87 Z1164 87),(R (R Z5022 u48 48) u112 112),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u117 Z1905 117),Z6738,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2668,Z7305,Z2668,Z2668⟩⟩,⟨⟨(R u78 Z689 78),Z3738,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1359,(R Z5418 u96 96),Z1359,Z1359⟩,⟨Z2029,Z6911,Z2029,Z2029⟩,⟨(R u117 Z2789 117),Z7463,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R u57 (R u53 Z3122 53) 57),Z7688,(R u4 Z156 4)⟩,⟨(R u65 Z840 65),(R Z4318 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1557,Z5685,Z1557,Z1557⟩,⟨Z2278,Z7079,Z2278,Z2278⟩⟩,⟨⟨(R u4 Z347 4),Z3418,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z4664 u48 48) u112 112),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1763,(R (R Z5852 u48 48) u112 112),Z1763,Z1763⟩,⟨Z2445,Z7220,Z2445,Z2445⟩⟩,⟨⟨(R u4 Z557 4),Z3613,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1196,(R Z5089 u96 96),Z1196,Z1196⟩,⟨Z1951,Z6803,Z1951,Z1951⟩,⟨Z2698,Z7367,Z2698,Z2698⟩⟩,⟨⟨Z705,Z3782,Z705,Z705⟩,⟨Z1396,(R (R Z5466 u48 48) u112 112),Z1396,Z1396⟩,⟨(R Z2080 u112 112),Z6934,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z2859,Z7501,Z2859,Z2859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z2911 u128 128),Z7567,(R u1 Z15 1)⟩,⟨Z725,Z3835,Z725,Z725⟩,⟨(R Z1445 u96 96),(R (R Z5544 u48 48) u112 112),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2173,Z6989,Z2173,Z2173⟩⟩,⟨⟨(R u1 Z180 1),(R u64 Z3266 64),Z7728,(R u1 Z180 1)⟩,⟨Z915,(R Z4432 u96 96),Z915,Z915⟩,⟨(R u64 Z1610 64),(R (R Z5734 u48 48) u112 112),(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨Z2330,Z7130,Z2330,Z2330⟩⟩,⟨⟨(R u65 Z415 65),Z3481,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1104,(R (R Z4914 u48 48) u112 112),Z1104,Z1104⟩,⟨(R u4 Z1822 4),Z6493,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u122 Z2597 122),Z7253,(R u122 Z2597 122),(R u122 Z2597 122)⟩⟩,⟨⟨Z618,Z3677,Z618,Z618⟩,⟨Z1288,(R (R Z5173 u48 48) u112 112),Z1288,Z1288⟩,⟨Z1976,Z6860,Z1976,Z1976⟩,⟨(R u53 Z2735 53),Z7417,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u122 (R u121 Z2981 121) 122),Z7640,(R u65 Z34 65)⟩,⟨Z746,Z3877,Z746,Z746⟩,⟨Z1487,(R (R (R Z5601 u48 48) u96 96) u112 112),Z1487,Z1487⟩,⟨Z2198,Z7023,Z2198,Z2198⟩⟩,⟨⟨(R Z250 u14 14),Z3327,Z7761,(R Z250 u14 14)⟩,⟨Z967,Z4509,Z967,Z967⟩,⟨(R u64 Z1626 64),Z5795,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u78 Z2381 78),Z7176,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨Z490,Z3545,Z490,Z490⟩,⟨Z1124,(R (R Z4995 u48 48) u112 112),Z1124,Z1124⟩,⟨(R u68 Z1860 68),Z6665,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2636,Z7288,Z2636,Z2636⟩⟩,⟨⟨Z641,Z3721,Z641,Z641⟩,⟨(R u122 Z1330 122),(R (R Z5366 u48 48) u112 112),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨Z2012,Z6896,Z2012,Z2012⟩,⟨(R u53 Z2760 53),Z7441,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u64 Z3069 64),Z7664,(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z781 u14 14) u48 48),(R Z4138 u96 96),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨Z1518,(R Z5641 u96 96),Z1518,Z1518⟩,⟨Z2242,Z7056,Z2242,Z2242⟩⟩,⟨⟨(R Z306 u23 23),Z3380,Z7806,(R Z306 u23 23)⟩,⟨(R u68 Z1008 68),(R (R Z4594 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1734,(R (R Z5840 u48 48) u112 112),Z1734,Z1734⟩,⟨Z2419,Z7196,Z2419,Z2419⟩⟩,⟨⟨Z535,Z3581,Z535,Z535⟩,⟨(R u87 Z1169 87),Z5031,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u117 Z1913 117),Z6754,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2679,Z7333,Z2679,Z2679⟩⟩,⟨⟨(R u78 Z693 78),Z3745,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1367,Z5428,Z1367,Z1367⟩,⟨(R Z2052 u48 48),Z6917,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u53 Z2818 53),Z7469,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R u64 Z3173 64),Z7693,(R u68 Z161 68)⟩,⟨Z864,Z4360,Z864,Z864⟩,⟨Z1565,(R (R Z5689 u48 48) u112 112),Z1565,Z1565⟩,⟨(R Z2290 u112 112),Z7093,(R Z2290 u112 112),(R Z2290 u112 112)⟩⟩,⟨⟨Z358,Z3425,Z358,Z358⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z4668 u48 48) u112 112),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1782,Z6077,Z1782,Z1782⟩,⟨(R Z2449 u112 112),Z7230,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u4 Z564 4),Z3629,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1203 u23 23),Z5113,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z1959,Z6823,Z1959,Z1959⟩,⟨Z2704,Z7377,Z2704,Z2704⟩⟩,⟨⟨Z709,Z3787,Z709,Z709⟩,⟨Z1405,(R (R Z5488 u48 48) u112 112),Z1405,Z1405⟩,⟨(R u57 Z2089 57),Z6938,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z2876 64),Z7509,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2926 57),Z7582,(R u65 Z21 65)⟩,⟨Z734,Z3841,Z734,Z734⟩,⟨Z1452,(R (R Z5559 u48 48) u112 112),Z1452,Z1452⟩,⟨Z2177,Z6997,Z2177,Z2177⟩⟩,⟨⟨(R u65 Z206 65),(R u64 Z3273 64),Z7737,(R u65 Z206 65)⟩,⟨(R Z938 u23 23),(R (R (R Z4442 u48 48) u96 96) u112 112),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1614,Z5752,Z1614,Z1614⟩,⟨(R Z2345 u125 125),Z7135,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z440,Z3493,Z440,Z440⟩,⟨Z1110,Z4943,Z1110,Z1110⟩,⟨(R u4 Z1831 4),Z6519,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u122 Z2601 122),Z7262,(R u122 Z2601 122),(R u122 Z2601 122)⟩⟩,⟨⟨(R Z622 u14 14),Z3688,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1299,(R (R Z5177 u48 48) u112 112),Z1299,Z1299⟩,⟨Z1985,Z6871,Z1985,Z1985⟩,⟨(R u117 Z2741 117),Z7425,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u57 Z3002 57),Z7645,(R u4 (R u1 Z38 1) 4)⟩,⟨Z750,Z3881,Z750,Z750⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R (R Z5610 u48 48) u96 96) u112 112),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2210,Z7028,Z2210,Z2210⟩⟩,⟨⟨(R u78 Z262 78),Z3341,Z7774,(R u78 Z262 78)⟩,⟨(R u4 Z978 4),Z4520,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1680,(R (R Z5800 u48 48) u112 112),Z1680,Z1680⟩,⟨(R u78 Z2392 78),Z7180,(R u78 Z2392 78),(R u78 Z2392 78)⟩⟩,⟨⟨Z514,Z3550,Z514,Z514⟩,⟨Z1128,Z5004,Z1128,Z1128⟩,⟨Z1871,Z6716,Z1871,Z1871⟩,⟨Z2649,Z7297,Z2649,Z2649⟩⟩,⟨⟨(R u78 Z681 78),Z3726,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1344,Z5384,Z1344,Z1344⟩,⟨Z2020,Z6901,Z2020,Z2020⟩,⟨(R u117 Z2780 117),Z7448,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z3076 u58 58),Z7671,(R u4 Z148 4)⟩,⟨(R u78 Z785 78),Z4178,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u78 Z1536 78),(R (R Z5656 u48 48) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2264 u48 48),Z7068,(R Z2264 u48 48),(R Z2264 u48 48)⟩⟩,⟨⟨Z329,Z3386,Z7824,Z329⟩,⟨(R u68 Z1015 68),(R (R Z4622 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1738,(R (R Z5844 u48 48) u112 112),Z1738,Z1738⟩,⟨(R Z2426 u48 48),Z7200,(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨Z543,Z3586,Z543,Z543⟩,⟨(R u87 Z1176 87),(R (R Z5038 u48 48) u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1924,Z6777,Z1924,Z1924⟩,⟨Z2689,Z7339,Z2689,Z2689⟩⟩,⟨⟨(R u78 Z697 78),Z3753,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1384,(R (R (R Z5436 u48 48) u96 96) u112 112),Z1384,Z1384⟩,⟨Z2059,Z6923,Z2059,Z2059⟩,⟨(R u117 Z2835 117),Z7475,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R u122 Z3203 122),Z7700,(R u68 Z165 68)⟩,⟨Z882,(R Z4372 u96 96),Z882,Z882⟩,⟨(R u87 Z1590 87),Z5701,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R Z2294 u112 112),Z7111,(R Z2294 u112 112),(R Z2294 u112 112)⟩⟩,⟨⟨(R u68 Z367 68),Z3441,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u117 Z1069 117),Z4676,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1790,Z6209,Z1790,Z1790⟩,⟨Z2453,Z7235,Z2453,Z2453⟩⟩,⟨⟨(R u68 Z580 68),Z3637,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u87 Z1209 87),(R Z5124 u96 96),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z1964,Z6827,Z1964,Z1964⟩,⟨Z2715,Z7386,Z2715,Z2715⟩⟩,⟨⟨Z713,Z3795,Z713,Z713⟩,⟨Z1415,(R (R Z5493 u48 48) u112 112),Z1415,Z1415⟩,⟨(R u57 Z2100 57),Z6942,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2891,Z7515,Z2891,Z2891⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2901,Z7525,(R u1 Z7 1)⟩,⟨Z718,Z3803,Z718,Z718⟩,⟨Z1429,(R Z5520 u96 96),Z1429,Z1429⟩,⟨Z2145,Z6974,Z2145,Z2145⟩⟩,⟨⟨(R u68 Z170 68),Z3257,Z7713,(R u68 Z170 68)⟩,⟨Z895,Z4408,Z895,Z895⟩,⟨Z1595,Z5715,Z1595,Z1595⟩,⟨Z2316,Z7120,Z2316,Z2316⟩⟩,⟨⟨(R u68 Z378 68),Z3469,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1088,Z4707,Z1088,Z1088⟩,⟨Z1808,Z6309,Z1808,Z1808⟩,⟨Z2560,Z7245,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z589 68),Z3645,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1221,Z5137,Z1221,Z1221⟩,⟨Z1969,Z6837,Z1969,Z1969⟩,⟨(R u53 Z2724 53),Z7400,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u122 (R u121 Z2974 121) 122),Z7602,(R u65 Z27 65)⟩,⟨Z739,Z3861,Z739,Z739⟩,⟨Z1470,(R (R Z5569 u48 48) u112 112),Z1470,Z1470⟩,⟨(R Z2184 u105 105),Z7011,(R Z2184 u105 105),(R Z2184 u105 105)⟩⟩,⟨⟨(R u65 Z214 65),(R u64 (R Z3287 u48 48) 64),Z7749,(R u65 Z214 65)⟩,⟨(R u87 Z948 87),(R Z4454 u96 96),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u64 Z1619 64),(R (R Z5768 u48 48) u112 112),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2354,Z7156,Z2354,Z2354⟩⟩,⟨⟨Z464,Z3501,Z464,Z464⟩,⟨Z1117,Z4961,Z1117,Z1117⟩,⟨(R u4 Z1838 4),Z6545,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2609 u113 113),Z7272,(R Z2609 u113 113),(R Z2609 u113 113)⟩⟩,⟨⟨(R u78 Z631 78),Z3696,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1311 u58 58),(R (R Z5333 u48 48) u112 112),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2003,Z6884,Z2003,Z2003⟩,⟨Z2753,Z7431,Z2753,Z2753⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u57 Z3013 57),Z7650,(R u68 (R u65 Z65 65) 68)⟩,⟨Z756,Z3886,Z756,Z756⟩,⟨Z1504,(R (R (R Z5625 u48 48) u96 96) u112 112),Z1504,Z1504⟩,⟨Z2224,Z7041,Z2224,Z2224⟩⟩,⟨⟨Z277,Z3357,Z7791,Z277⟩,⟨(R u4 Z987 4),Z4551,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1712,(R (R Z5819 u48 48) u112 112),Z1712,Z1712⟩,⟨Z2412,Z7186,Z2412,Z2412⟩⟩,⟨⟨Z520,Z3569,Z520,Z520⟩,⟨(R u87 Z1161 87),Z5018,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u53 Z1891 53),Z6729,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R (R Z2665 u113 113) u123 123),Z7302,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩⟩,⟨⟨(R u78 Z686 78),Z3733,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1350,(R (R Z5401 u48 48) u112 112),Z1350,Z1350⟩,⟨Z2026,Z6908,Z2026,Z2026⟩,⟨(R u117 Z2786 117),Z7458,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z3103 u123 123) u128 128),Z7682,(R u4 Z153 4)⟩,⟨(R u1 Z823 1),Z4300,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1553,(R (R Z5673 u48 48) u112 112),Z1553,Z1553⟩,⟨Z2271,Z7076,Z2271,Z2271⟩⟩,⟨⟨(R u4 Z341 4),Z3413,Z7840,(R u4 Z341 4)⟩,⟨(R u53 Z1032 53),(R (R Z4658 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1760,(R (R Z5849 u48 48) u112 112),Z1760,Z1760⟩,⟨Z2442,Z7213,Z2442,Z2442⟩⟩,⟨⟨(R u4 Z551 4),Z3594,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u87 Z1181 87),(R Z5075 u96 96),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1945,Z6791,Z1945,Z1945⟩,⟨Z2694,Z7356,Z2694,Z2694⟩⟩,⟨⟨(R u78 Z702 78),Z3775,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1393 u89 89) u123 123),Z5453,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨(R Z2077 u112 112),Z6928,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u117 Z2846 117),Z7483,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2908,Z7529,(R u1 Z12 1)⟩,⟨Z722,Z3823,Z722,Z722⟩,⟨(R Z1442 u96 96),Z5531,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2154,Z6982,Z2154,Z2154⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z3261 u125 125) u128 128),Z7721,(R u68 Z174 68)⟩,⟨Z911,(R Z4426 u96 96),Z911,Z911⟩,⟨(R u87 Z1599 87),(R (R Z5725 u48 48) u112 112),(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨Z2321,Z7126,Z2321,Z2321⟩⟩,⟨⟨(R u1 Z389 1),Z3473,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1100,Z4728,Z1100,Z1100⟩,⟨Z1816,Z6409,Z1816,Z1816⟩,⟨(R Z2581 u58 58),Z7250,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨Z612,Z3671,Z612,Z612⟩,⟨(R u57 Z1242 57),(R (R Z5158 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1973,Z6845,Z1973,Z1973⟩,⟨(R u53 Z2729 53),Z7408,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u122 (R u121 Z2978 121) 122),Z7635,(R u65 Z31 65)⟩,⟨Z743,Z3874,Z743,Z743⟩,⟨Z1475,Z5586,Z1475,Z1475⟩,⟨Z2194,Z7016,Z2194,Z2194⟩⟩,⟨⟨Z238,Z3321,Z7755,Z238⟩,⟨(R u87 Z956 87),(R Z4468 u96 96),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1623,(R (R Z5772 u48 48) u112 112),Z1623,Z1623⟩,⟨(R (R Z2372 u14 14) u48 48),Z7167,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩⟩,⟨⟨(R u78 Z473 78),Z3527,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1121,Z4977,Z1121,Z1121⟩,⟨(R u68 Z1854 68),Z6561,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2623,Z7281,Z2623,Z2623⟩⟩,⟨⟨(R u78 Z635 78),Z3713,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u122 Z1327 122),(R Z5350 u96 96),(R u122 Z1327 122),(R u122 Z1327 122)⟩,⟨Z2008,Z6891,Z2008,Z2008⟩,⟨(R u53 Z2757 53),Z7437,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3052,Z7660,(R u4 (R u1 Z92 1) 4)⟩,⟨Z766,(R (R Z4096 u48 48) u112 112),Z766,Z766⟩,⟨Z1511,(R (R (R Z5635 u48 48) u96 96) u112 112),Z1511,Z1511⟩,⟨(R (R Z2239 u105 105) u123 123),Z7049,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩⟩,⟨⟨(R Z302 u23 23),Z3375,Z7800,(R Z302 u23 23)⟩,⟨(R u68 Z1002 68),Z4578,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1724,Z5837,Z1724,Z1724⟩,⟨Z2416,Z7193,Z2416,Z2416⟩⟩,⟨⟨Z529,Z3575,Z529,Z529⟩,⟨(R u87 Z1165 87),Z5024,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u117 Z1907 117),Z6740,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2669,Z7308,Z2669,Z2669⟩⟩,⟨⟨(R u78 Z690 78),Z3739,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1362,Z5420,Z1362,Z1362⟩,⟨Z2030,Z6913,Z2030,Z2030⟩,⟨(R u53 Z2807 53),Z7464,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R u57 (R u53 Z3123 53) 57),Z7689,(R u4 Z157 4)⟩,⟨(R u65 Z843 65),Z4328,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1559,Z5686,Z1559,Z1559⟩,⟨Z2282,Z7080,Z2282,Z2282⟩⟩,⟨⟨(R u4 Z351 4),Z3420,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u117 Z1056 117),(R (R Z4665 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1764,Z5985,Z1764,Z1764⟩,⟨Z2446,Z7221,Z2446,Z2446⟩⟩,⟨⟨(R u4 Z560 4),Z3619,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1197,(R (R Z5095 u48 48) u112 112),Z1197,Z1197⟩,⟨Z1952,Z6819,Z1952,Z1952⟩,⟨Z2699,Z7372,Z2699,Z2699⟩⟩,⟨⟨Z706,Z3783,Z706,Z706⟩,⟨Z1398,(R (R Z5474 u48 48) u112 112),Z1398,Z1398⟩,⟨(R Z2081 u112 112),Z6935,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z2865,Z7502,Z2865,Z2865⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2920 57),Z7568,(R u1 Z17 1)⟩,⟨Z730,Z3837,Z730,Z730⟩,⟨(R Z1446 u96 96),(R (R Z5552 u48 48) u112 112),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u122 Z2174 122),Z6992,(R u122 Z2174 122),(R u122 Z2174 122)⟩⟩,⟨⟨(R u1 Z181 1),(R u64 Z3268 64),Z7733,(R u1 Z181 1)⟩,⟨Z916,(R Z4438 u96 96),Z916,Z916⟩,⟨Z1611,(R (R Z5735 u48 48) u112 112),Z1611,Z1611⟩,⟨Z2336,Z7131,Z2336,Z2336⟩⟩,⟨⟨(R u65 Z418 65),Z3488,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1105,Z4937,Z1105,Z1105⟩,⟨(R u4 Z1825 4),Z6513,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2598,Z7254,Z2598,Z2598⟩⟩,⟨⟨Z619,Z3682,Z619,Z619⟩,⟨Z1291,(R (R Z5174 u48 48) u112 112),Z1291,Z1291⟩,⟨Z1977,Z6861,Z1977,Z1977⟩,⟨(R u53 Z2736 53),Z7420,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩⟩,⟨⟨⟨Z35,(R u122 (R u121 Z2982 121) 122),Z7641,Z35⟩,⟨Z747,Z3878,Z747,Z747⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z5604 u96 96),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2199,Z7024,Z2199,Z2199⟩⟩,⟨⟨Z251,Z3331,Z7763,Z251⟩,⟨Z970,Z4511,Z970,Z970⟩,⟨Z1627,(R (R Z5796 u48 48) u112 112),Z1627,Z1627⟩,⟨Z2382,Z7177,Z2382,Z2382⟩⟩,⟨⟨Z493,Z3546,Z493,Z493⟩,⟨Z1125,Z5000,Z1125,Z1125⟩,⟨(R u68 Z1862 68),Z6673,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2639,Z7290,Z2639,Z2639⟩⟩,⟨⟨Z651,Z3722,Z651,Z651⟩,⟨(R u122 Z1334 122),Z5372,(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨Z2013,Z6897,Z2013,Z2013⟩,⟨(R u53 Z2761 53),Z7442,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u64 Z3070 64),Z7665,(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z782 u14 14) u48 48),(R Z4140 u96 96),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R u78 Z1532 78),(R Z5643 u96 96),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2244,Z7060,Z2244,Z2244⟩⟩,⟨⟨(R Z307 u23 23),Z3382,Z7812,(R Z307 u23 23)⟩,⟨(R u68 Z1010 68),(R (R Z4596 u48 48) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1735,(R (R Z5841 u48 48) u112 112),Z1735,Z1735⟩,⟨Z2420,Z7197,Z2420,Z2420⟩⟩,⟨⟨Z538,Z3582,Z538,Z538⟩,⟨(R u87 Z1172 87),Z5035,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u117 Z1914 117),Z6758,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2680,Z7335,Z2680,Z2680⟩⟩,⟨⟨(R u78 Z694 78),Z3746,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1372,(R Z5432 u96 96),Z1372,Z1372⟩,⟨Z2053,Z6920,Z2053,Z2053⟩,⟨(R u53 Z2820 53),Z7471,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R u64 Z3174 64),Z7695,(R u68 Z162 68)⟩,⟨Z869,Z4364,Z869,Z869⟩,⟨Z1566,(R (R Z5690 u48 48) u112 112),Z1566,Z1566⟩,⟨(R Z2291 u112 112),Z7107,(R Z2291 u112 112),(R Z2291 u112 112)⟩⟩,⟨⟨(R u68 Z361 68),Z3427,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z4670 u48 48) u112 112),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1787,Z6125,Z1787,Z1787⟩,⟨(R Z2450 u112 112),Z7231,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u4 Z566 4),Z3632,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1204 u23 23),(R Z5118 u96 96),(R Z1204 u23 23),(R Z1204 u23 23)⟩,⟨Z1961,Z6824,Z1961,Z1961⟩,⟨Z2705,Z7381,Z2705,Z2705⟩⟩,⟨⟨Z710,Z3789,Z710,Z710⟩,⟨Z1407,(R (R Z5490 u48 48) u112 112),Z1407,Z1407⟩,⟨(R u57 Z2091 57),Z6939,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u64 Z2877 64),Z7512,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2927 57),Z7586,(R u65 Z22 65)⟩,⟨Z735,Z3854,Z735,Z735⟩,⟨Z1455,Z5564,Z1455,Z1455⟩,⟨(R u122 Z2178 122),Z6998,(R u122 Z2178 122),(R u122 Z2178 122)⟩⟩,⟨⟨(R u65 Z207 65),(R u64 Z3275 64),Z7738,(R u65 Z207 65)⟩,⟨(R Z940 u23 23),(R (R (R Z4443 u48 48) u96 96) u112 112),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u64 Z1615 64),(R (R Z5754 u48 48) u112 112),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R Z2346 u105 105) u125 125),Z7142,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩⟩,⟨⟨Z450,Z3495,Z450,Z450⟩,⟨Z1113,(R (R Z4945 u48 48) u112 112),Z1113,Z1113⟩,⟨(R u4 Z1833 4),Z6521,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2602,Z7265,Z2602,Z2602⟩⟩,⟨⟨(R Z623 u14 14),Z3689,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1300,Z5192,Z1300,Z1300⟩,⟨Z1986,Z6872,Z1986,Z1986⟩,⟨(R u117 Z2744 117),Z7426,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u57 Z3003 57),Z7646,(R u4 (R u1 Z39 1) 4)⟩,⟨Z751,Z3882,Z751,Z751⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R (R Z5618 u48 48) u96 96) u112 112),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2212,Z7031,Z2212,Z2212⟩⟩,⟨⟨(R u78 Z263 78),Z3351,Z7779,(R u78 Z263 78)⟩,⟨(R u4 Z980 4),Z4524,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1689 65),(R (R Z5801 u48 48) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u78 Z2393 78),Z7181,(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨Z515,Z3563,Z515,Z515⟩,⟨(R u87 Z1156 87),(R (R Z5005 u48 48) u112 112),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u53 Z1874 53),Z6719,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R Z2660 u113 113) u123 123),Z7298,(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩⟩,⟨⟨(R u78 Z682 78),Z3727,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1346,(R (R Z5390 u48 48) u112 112),Z1346,Z1346⟩,⟨Z2021,Z6902,Z2021,Z2021⟩,⟨(R u117 Z2781 117),Z7449,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R u122 Z3092 122),Z7674,(R u4 Z149 4)⟩,⟨(R u78 Z786 78),Z4184,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u78 Z1543 78),Z5662,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2265 u48 48),Z7070,(R Z2265 u48 48),(R Z2265 u48 48)⟩⟩,⟨⟨Z334,Z3388,Z7830,Z334⟩,⟨(R u68 Z1016 68),(R (R Z4624 u48 48) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1743,(R (R Z5845 u48 48) u112 112),Z1743,Z1743⟩,⟨Z2438,Z7203,Z2438,Z2438⟩⟩,⟨⟨Z544,Z3587,Z544,Z544⟩,⟨(R u87 Z1177 87),(R (R Z5039 u48 48) u112 112),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1935,Z6781,Z1935,Z1935⟩,⟨Z2690,Z7340,Z2690,Z2690⟩⟩,⟨⟨(R u78 Z698 78),Z3754,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R Z1389 u89 89) u123 123),(R Z5438 u96 96),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨Z2062,Z6924,Z2062,Z2062⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7476,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z3208 u125 125) u128 128),Z7702,(R u68 Z166 68)⟩,⟨Z885,Z4380,Z885,Z885⟩,⟨Z1591,Z5704,Z1591,Z1591⟩,⟨Z2295,Z7112,Z2295,Z2295⟩⟩,⟨⟨(R u68 Z371 68),Z3443,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1076,Z4680,Z1076,Z1076⟩,⟨Z1791,Z6213,Z1791,Z1791⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7236,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),Z3639,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u87 Z1211 87),(R Z5125 u96 96),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z1965,Z6829,Z1965,Z1965⟩,⟨Z2716,Z7388,Z2716,Z2716⟩⟩,⟨⟨Z714,Z3797,Z714,Z714⟩,⟨Z1418,Z5508,Z1418,Z1418⟩,⟨(R u57 Z2102 57),Z6943,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2892,Z7516,Z2892,Z2892⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2904,Z7526,(R u1 Z8 1)⟩,⟨Z719,Z3805,Z719,Z719⟩,⟨Z1430,(R (R Z5525 u48 48) u112 112),Z1430,Z1430⟩,⟨Z2147,Z6975,Z2147,Z2147⟩⟩,⟨⟨(R u68 Z171 68),(R (R (R Z3258 u123 123) u125 125) u128 128),Z7715,(R u68 Z171 68)⟩,⟨Z897,Z4416,Z897,Z897⟩,⟨(R u87 Z1596 87),Z5717,(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨Z2318,Z7122,Z2318,Z2318⟩⟩,⟨⟨(R u68 Z379 68),Z3470,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1090,Z4716,Z1090,Z1090⟩,⟨Z1813,Z6329,Z1813,Z1813⟩,⟨Z2572,Z7246,Z2572,Z2572⟩⟩,⟨⟨(R u68 Z590 68),Z3647,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1224,(R (R Z5141 u48 48) u112 112),Z1224,Z1224⟩,⟨Z1970,Z6839,Z1970,Z1970⟩,⟨(R u53 Z2725 53),Z7401,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u122 (R u121 Z2975 121) 122),Z7608,(R u65 Z28 65)⟩,⟨Z740,Z3866,Z740,Z740⟩,⟨Z1471,(R (R Z5570 u48 48) u112 112),Z1471,Z1471⟩,⟨Z2189,Z7012,Z2189,Z2189⟩⟩,⟨⟨(R u65 Z218 65),(R u64 (R Z3289 u48 48) 64),Z7750,(R u65 Z218 65)⟩,⟨(R u87 Z950 87),(R Z4460 u96 96),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1620,(R (R Z5769 u48 48) u112 112),Z1620,Z1620⟩,⟨Z2356,Z7158,Z2356,Z2356⟩⟩,⟨⟨(R Z466 u14 14),Z3503,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1118,(R Z4966 u96 96),Z1118,Z1118⟩,⟨(R u68 Z1848 68),Z6549,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2613,Z7276,Z2613,Z2613⟩⟩,⟨⟨(R u78 Z632 78),Z3707,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1313 u58 58),Z5339,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2004,Z6885,Z2004,Z2004⟩,⟨(R u53 Z2754 53),Z7432,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u57 Z3014 57),Z7653,(R u4 (R u1 Z89 1) 4)⟩,⟨Z757,Z3891,Z757,Z757⟩,⟨Z1505,(R (R (R Z5632 u48 48) u96 96) u112 112),Z1505,Z1505⟩,⟨Z2233,Z7042,Z2233,Z2233⟩⟩,⟨⟨Z281,Z3359,Z7794,Z281⟩,⟨(R u4 Z989 4),(R (R Z4562 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1714,(R (R Z5820 u48 48) u112 112),Z1714,Z1714⟩,⟨Z2413,Z7190,Z2413,Z2413⟩⟩,⟨⟨Z522,Z3570,Z522,Z522⟩,⟨(R u87 Z1162 87),Z5019,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R u117 Z1900 117),Z6733,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2666,Z7303,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z687 78),Z3735,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1351,(R (R Z5402 u48 48) u112 112),Z1351,Z1351⟩,⟨Z2027,Z6909,Z2027,Z2027⟩,⟨(R u117 Z2787 117),Z7461,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u57 (R u53 Z3110 53) 57),Z7683,(R u4 Z154 4)⟩,⟨(R u1 Z825 1),Z4302,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1554,Z5679,Z1554,Z1554⟩,⟨Z2272,Z7077,Z2272,Z2272⟩⟩,⟨⟨(R u4 Z345 4),Z3415,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u53 Z1041 53),(R (R Z4660 u48 48) u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1761,(R (R Z5850 u48 48) u112 112),Z1761,Z1761⟩,⟨Z2443,Z7215,Z2443,Z2443⟩⟩,⟨⟨(R u4 Z554 4),Z3595,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1182,(R (R Z5081 u48 48) u112 112),Z1182,Z1182⟩,⟨Z1948,Z6800,Z1948,Z1948⟩,⟨Z2696,Z7358,Z2696,Z2696⟩⟩,⟨⟨(R u78 Z703 78),Z3778,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1394,(R (R Z5457 u48 48) u112 112),Z1394,Z1394⟩,⟨(R Z2078 u112 112),Z6929,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7486,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z2909 u128 128),Z7536,(R u1 Z13 1)⟩,⟨Z723,Z3830,Z723,Z723⟩,⟨(R Z1443 u96 96),(R (R Z5535 u48 48) u112 112),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2157 u58 58),Z6983,(R Z2157 u58 58),(R Z2157 u58 58)⟩⟩,⟨⟨Z175,(R (R Z3263 u123 123) u125 125),Z7723,Z175⟩,⟨Z913,(R Z4428 u96 96),Z913,Z913⟩,⟨(R Z1602 u96 96),Z5731,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2323,Z7128,Z2323,Z2323⟩⟩,⟨⟨(R u1 Z392 1),Z3475,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1101,Z4731,Z1101,Z1101⟩,⟨Z1817,Z6453,Z1817,Z1817⟩,⟨(R Z2582 u58 58),Z7251,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨Z614,Z3674,Z614,Z614⟩,⟨(R u57 Z1244 57),(R (R Z5165 u48 48) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1974,Z6853,Z1974,Z1974⟩,⟨(R u53 Z2731 53),Z7409,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u122 (R u121 Z2979 121) 122),Z7637,(R u65 Z32 65)⟩,⟨Z744,Z3875,Z744,Z744⟩,⟨Z1476,(R (R (R Z5591 u48 48) u96 96) u112 112),Z1476,Z1476⟩,⟨Z2195,Z7020,Z2195,Z2195⟩⟩,⟨⟨Z244,Z3323,Z7759,Z244⟩,⟨Z958,(R (R Z4486 u48 48) u112 112),Z958,Z958⟩,⟨(R u64 Z1624 64),(R (R Z5773 u48 48) u112 112),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R (R Z2374 u14 14) u48 48),Z7170,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩⟩,⟨⟨Z476,Z3530,Z476,Z476⟩,⟨Z1122,(R (R (R Z4984 u48 48) u96 96) u112 112),Z1122,Z1122⟩,⟨(R u68 Z1857 68),Z6581,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2634,Z7283,Z2634,Z2634⟩⟩,⟨⟨Z638,Z3718,Z638,Z638⟩,⟨Z1328,(R Z5351 u96 96),Z1328,Z1328⟩,⟨Z2009,Z6893,Z2009,Z2009⟩,⟨(R u53 Z2758 53),Z7438,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3060,Z7661,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z779 u14 14),Z4108,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1513,(R (R (R Z5636 u48 48) u96 96) u112 112),Z1513,Z1513⟩,⟨(R Z2240 u123 123),Z7051,(R Z2240 u123 123),(R Z2240 u123 123)⟩⟩,⟨⟨Z303,Z3376,Z7801,Z303⟩,⟨(R u68 Z1004 68),Z4584,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1726,(R (R Z5838 u48 48) u112 112),Z1726,Z1726⟩,⟨Z2417,Z7194,Z2417,Z2417⟩⟩,⟨⟨Z531,Z3577,Z531,Z531⟩,⟨(R u87 Z1166 87),Z5028,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨(R u117 Z1909 117),Z6746,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2671,Z7315,Z2671,Z2671⟩⟩,⟨⟨(R u78 Z691 78),Z3741,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1363,Z5422,Z1363,Z1363⟩,⟨Z2033,Z6914,Z2033,Z2033⟩,⟨(R u53 Z2809 53),Z7465,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3158,Z7691,(R u4 Z158 4)⟩,⟨(R u65 Z849 65),(R (R Z4342 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1560,(R (R Z5687 u48 48) u112 112),Z1560,Z1560⟩,⟨Z2284,Z7089,Z2284,Z2284⟩⟩,⟨⟨(R u4 Z352 4),Z3422,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u117 Z1058 117),(R (R Z4666 u48 48) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1765,Z5989,Z1765,Z1765⟩,⟨Z2447,Z7227,Z2447,Z2447⟩⟩,⟨⟨(R u4 Z561 4),Z3620,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1198,(R Z5102 u96 96),Z1198,Z1198⟩,⟨Z1954,Z6821,Z1954,Z1954⟩,⟨Z2701,Z7373,Z2701,Z2701⟩⟩,⟨⟨Z707,Z3784,Z707,Z707⟩,⟨Z1399,Z5479,Z1399,Z1399⟩,⟨(R Z2082 u112 112),Z6936,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u64 Z2868 64),Z7506,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u57 Z2921 57),Z7576,(R u1 Z18 1)⟩,⟨Z732,Z3839,Z732,Z732⟩,⟨Z1447,Z5554,Z1447,Z1447⟩,⟨Z2175,Z6995,Z2175,Z2175⟩⟩,⟨⟨(R u1 Z186 1),(R u64 Z3269 64),Z7735,(R u1 Z186 1)⟩,⟨Z917,(R Z4440 u96 96),Z917,Z917⟩,⟨Z1612,(R (R Z5736 u48 48) u112 112),Z1612,Z1612⟩,⟨(R (R Z2342 u105 105) u125 125),Z7132,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z3489,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1107,Z4938,Z1107,Z1107⟩,⟨(R u4 Z1827 4),Z6515,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2599,Z7255,Z2599,Z2599⟩⟩,⟨⟨(R Z620 u14 14),Z3683,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1294,(R (R Z5175 u48 48) u112 112),Z1294,Z1294⟩,⟨Z1982,Z6867,Z1982,Z1982⟩,⟨(R u117 Z2737 117),Z7423,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u57 Z3000 57),Z7643,(R u4 (R u1 Z36 1) 4)⟩,⟨Z748,Z3879,Z748,Z748⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z5606 u96 96),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2206,Z7025,Z2206,Z2206⟩⟩,⟨⟨(R Z253 u14 14),Z3337,Z7764,(R Z253 u14 14)⟩,⟨(R u4 Z973 4),Z4512,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1659,(R (R Z5798 u48 48) u112 112),Z1659,Z1659⟩,⟨(R u78 Z2383 78),Z7178,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨Z499,Z3547,Z499,Z499⟩,⟨Z1126,Z5001,Z1126,Z1126⟩,⟨(R u68 Z1863 68),Z6689,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2645,Z7295,Z2645,Z2645⟩⟩,⟨⟨(R u78 Z679 78),Z3724,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1335 u89 89),(R (R Z5375 u48 48) u112 112),(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z2014,Z6898,Z2014,Z2014⟩,⟨(R u53 Z2762 53),Z7444,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R u64 Z3071 64),Z7667,(R u4 Z145 4)⟩,⟨(R Z783 u48 48),Z4150,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u78 Z1534 78),(R Z5645 u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2245,Z7062,Z2245,Z2245⟩⟩,⟨⟨(R u87 Z315 87),Z3384,Z7815,(R u87 Z315 87)⟩,⟨(R u68 Z1012 68),Z4609,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1736,(R (R Z5842 u48 48) u112 112),Z1736,Z1736⟩,⟨Z2421,Z7198,Z2421,Z2421⟩⟩,⟨⟨Z540,Z3583,Z540,Z540⟩,⟨(R u87 Z1174 87),(R (R Z5036 u48 48) u112 112),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u117 Z1917 117),Z6762,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2681,Z7336,Z2681,Z2681⟩⟩,⟨⟨(R u78 Z695 78),Z3749,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1373,(R Z5434 u96 96),Z1373,Z1373⟩,⟨(R Z2055 u48 48),Z6921,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u117 Z2833 117),Z7472,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3183 u58 58),Z7698,(R u68 Z163 68)⟩,⟨Z873,Z4367,Z873,Z873⟩,⟨Z1569,(R (R Z5691 u48 48) u112 112),Z1569,Z1569⟩,⟨Z2292,Z7108,Z2292,Z2292⟩⟩,⟨⟨(R u68 Z365 68),Z3428,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z4671 u48 48) u112 112),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1788,Z6129,Z1788,Z1788⟩,⟨(R Z2451 u112 112),Z7232,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u68 Z574 68),Z3633,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1207 u23 23),(R (R (R Z5120 u48 48) u96 96) u112 112),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z1962,Z6825,Z1962,Z1962⟩,⟨Z2709,Z7383,Z2709,Z2709⟩⟩,⟨⟨Z711,Z3793,Z711,Z711⟩,⟨Z1410,(R (R Z5491 u48 48) u112 112),Z1410,Z1410⟩,⟨(R u57 Z2093 57),Z6940,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2878,Z7513,Z2878,Z2878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2928 57),Z7588,(R u65 Z23 65)⟩,⟨Z736,Z3856,Z736,Z736⟩,⟨Z1459,(R (R Z5566 u48 48) u112 112),Z1459,Z1459⟩,⟨(R u122 Z2179 122),Z7006,(R u122 Z2179 122),(R u122 Z2179 122)⟩⟩,⟨⟨(R u65 Z208 65),(R u64 Z3277 64),Z7743,(R u65 Z208 65)⟩,⟨Z941,(R (R (R Z4444 u48 48) u96 96) u112 112),Z941,Z941⟩,⟨(R u64 Z1616 64),Z5758,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2347 u105 105) u125 125),Z7150,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩⟩,⟨⟨Z456,Z3496,Z456,Z456⟩,⟨Z1114,Z4949,Z1114,Z1114⟩,⟨(R u4 Z1834 4),Z6533,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u122 Z2604 122),Z7266,(R u122 Z2604 122),(R u122 Z2604 122)⟩⟩,⟨⟨(R u78 Z626 78),Z3690,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1302,(R (R Z5320 u48 48) u112 112),Z1302,Z1302⟩,⟨Z1995,Z6876,Z1995,Z1995⟩,⟨(R u117 Z2745 117),Z7427,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u57 Z3010 57),Z7647,(R u68 (R u65 Z62 65) 68)⟩,⟨Z753,Z3883,Z753,Z753⟩,⟨Z1500,(R Z5620 u96 96),Z1500,Z1500⟩,⟨Z2215,Z7034,Z2215,Z2215⟩⟩,⟨⟨(R u78 Z268 78),Z3352,Z7780,(R u78 Z268 78)⟩,⟨(R u4 Z982 4),(R (R Z4528 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1692 65),Z5809,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u78 Z2394 78),Z7182,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨Z517,Z3564,Z517,Z517⟩,⟨(R u87 Z1157 87),Z5011,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u53 Z1879 53),Z6721,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R Z2661 u113 113) u123 123),Z7299,(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩⟩,⟨⟨(R u78 Z683 78),Z3729,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1347,(R (R Z5397 u48 48) u112 112),Z1347,Z1347⟩,⟨Z2023,Z6905,Z2023,Z2023⟩,⟨(R u117 Z2782 117),Z7450,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R u122 Z3093 122),Z7675,(R u4 Z150 4)⟩,⟨(R (R Z809 u96 96) u112 112),Z4254,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u78 Z1545 78),(R (R Z5665 u48 48) u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2266,Z7071,Z2266,Z2266⟩⟩,⟨⟨(R u4 Z335 4),Z3390,Z7834,(R u4 Z335 4)⟩,⟨Z1018,Z4648,Z1018,Z1018⟩,⟨Z1746,(R (R Z5846 u48 48) u112 112),Z1746,Z1746⟩,⟨Z2439,Z7204,Z2439,Z2439⟩⟩,⟨⟨Z545,Z3589,Z545,Z545⟩,⟨(R u87 Z1178 87),(R (R Z5040 u48 48) u112 112),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1937,Z6787,Z1937,Z1937⟩,⟨Z2691,Z7341,Z2691,Z2691⟩⟩,⟨⟨(R u78 Z699 78),Z3756,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1390 u89 89) u123 123),(R Z5440 u96 96),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨Z2066,Z6925,Z2066,Z2066⟩,⟨(R u117 Z2843 117),Z7477,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3211,Z7706,(R u68 Z167 68)⟩,⟨Z887,Z4382,Z887,Z887⟩,⟨Z1592,Z5706,Z1592,Z1592⟩,⟨Z2299,Z7115,Z2299,Z2299⟩⟩,⟨⟨(R u68 Z372 68),Z3445,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1079,Z4682,Z1079,Z1079⟩,⟨Z1802,Z6249,Z1802,Z1802⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7238,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),Z3641,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u87 Z1212 87),(R Z5126 u96 96),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z1966,Z6833,Z1966,Z1966⟩,⟨Z2717,Z7392,Z2717,Z2717⟩⟩,⟨⟨Z715,Z3799,Z715,Z715⟩,⟨Z1419,(R Z5510 u96 96),Z1419,Z1419⟩,⟨Z2136,Z6944,Z2136,Z2136⟩,⟨Z2895,Z7518,Z2895,Z2895⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43440 ok43440)
