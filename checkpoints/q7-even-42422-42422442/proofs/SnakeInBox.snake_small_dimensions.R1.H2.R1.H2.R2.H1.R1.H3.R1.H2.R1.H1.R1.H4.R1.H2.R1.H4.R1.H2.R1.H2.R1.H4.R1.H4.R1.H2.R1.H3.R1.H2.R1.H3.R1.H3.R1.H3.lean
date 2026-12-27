import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s34258 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1121531562716496056) (lf 6567788562548890320904) (lf 57349)) (node (lf 7969822186296669536392) (lf 783718705078321192) (lf 7010591503803715354666) (lf 7969822186296669536392)) (node (lf 29140480991253) (lf 6715371531134182948888) (lf 29140480991253) (lf 29140480991253)) (node (lf 679955) (lf 9150404811357684154414) (lf 679955) (lf 679955))) (node (node (lf 79790579942186610048679940) (lf 3326245) (lf 6567806579146423091212) (lf 79790579942186610048679940)) (node (lf 125355601207458) (lf 113262784528436) (lf 125355601207458) (lf 125355601207458)) (node (lf 136351858475176) (lf 8855355973274968883224) (lf 136351858475176) (lf 136351858475176)) (node (lf 1728667) (lf 1117015860944044084) (lf 1728667) (lf 1728667))) (node (node (lf 25840603750411) (lf 3440975) (lf 6493992585651732906004) (lf 25840603750411)) (node (lf 1400875) (lf 1117004870861127756) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 954849988058808350) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 954876376337989696) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013707411) (lf 107212047859728) (lf 936849888300892216) (lf 12013707411)) (node (lf 105015105904783) (lf 1080943082922672144) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644900102929432590) (lf 927837185984806956) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 116009886548010) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1335435) (lf 3219847) (lf 828737105475076104) (lf 1335435)) (node (lf 1269901) (lf 100066497314860) (lf 8781451916583824146480) (lf 1269901)) (node (lf 93696104730989123407757334) (lf 954846689523761176) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729111) (lf 8265060175009817395246) (lf 729111) (lf 729111))) (node (node (lf 110512261111941) (lf 3522863) (lf 7010591487311040937996) (lf 110512261111941)) (node (lf 8486322024707362447522) (lf 954863187500105782) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 35738356146207) (lf 783713199668428830) (lf 35738356146207) (lf 35738356146207)) (node (lf 15101198496) (lf 8265060179407863906358) (lf 15101198496) (lf 15101198496))) (node (node (lf 113811198713999) (lf 3375457) (lf 8560081965106489327636) (lf 113811198713999)) (node (lf 1053937981793255562) (lf 1080987063388209187) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 128107132035269) (lf 8855364983772758523934) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205353373736) (lf 8855446071655795523656) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14295408787) (lf 878288798956634136) (lf 6494019616045590200356) (lf 14295408787)) (node (lf 26941189333009) (lf 1008885487811067920) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750412365) (lf 900819985864507436) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194609) (lf 116009886122026) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 9463472261) (lf 3326221) (lf 6493920523659648335884) (lf 9463472261)) (node (lf 720663361889681550) (lf 123151745122339) (lf 8560145031993947045938) (lf 720663361889681550)) (node (lf 9076653869361651925158) (lf 1008889885857579032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 109955995090996) (lf 1777753) (lf 1777753))) (node (node (lf 10403029131) (lf 3178809) (lf 765699907113009166) (lf 10403029131)) (node (lf 31338833158153) (lf 123158389325882) (lf 31338833158153) (lf 31338833158153)) (node (lf 581699) (lf 7379481342685233922078) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 918844280247222330) (lf 1990887) (lf 1990887))) (node (node (lf 26939175854089) (lf 3195245) (lf 882795697656070180) (lf 26939175854089)) (node (lf 34637904994347) (lf 7379382255796850196496) (lf 34637904994347) (lf 34637904994347)) (node (lf 13893214411) (lf 1080956277062205480) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579048063144) (lf 9150593983432754987092) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10268893319) (lf 927848735823216664) (lf 7674674287159932289060) (lf 10268893319)) (node (lf 91882494649641645491191848) (lf 918813493921579024) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 53331750363153) (lf 131948912050220) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880243) (lf 1044951124375568440) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11208302727) (lf 3408153) (lf 6493992581253686394892) (lf 11208302727)) (node (lf 303139) (lf 900815593925050414) (lf 303139) (lf 303139)) (node (lf 35737953542185) (lf 1080947480969297944) (lf 35737953542185) (lf 35737953542185)) (node (lf 16711950553) (lf 1008916274136809524) (lf 16711950553) (lf 16711950553))) (node (node (lf 9887797121270329483268) (lf 3227973) (lf 7010555459613533536270) (lf 9887797121270329483268)) (node (lf 101716705222821) (lf 131954482479168) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412670172896167502018) (lf 819741997895434270) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 1080980466318344250) (lf 6778560549) (lf 6778560549))) (node (node (lf 114908697043081) (lf 3473785) (lf 1044928582776586282) (lf 114908697043081)) (node (lf 91277957943850287122169894) (lf 8855148803294062952464) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114897932) (lf 900812289283194920) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016382146554406048989228) (lf 1044951121422778380) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10330573028832560988168) (lf 107212987432990) (lf 8560090982201348735014) (lf 10330573028832560988168)) (node (lf 63225610018867) (lf 9150593946049359642640) (lf 63225610018867) (lf 63225610018867)) (node (lf 114912724066449) (lf 1080980466318344236) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712130743) (lf 738678308946083848) (lf 16712130743) (lf 16712130743))))) (node (node (node (node (lf 155655) (lf 2015470) (lf 6789167505832317108232) (lf 155655)) (node (lf 2080595979) (lf 107213658472488) (lf 828755797172748330) (lf 2080595979)) (node (lf 1499191) (lf 7600815246673852039192) (lf 1499191) (lf 1499191)) (node (lf 1728659) (lf 1080959575597203502) (lf 1728659) (lf 1728659))) (node (node (lf 79791760605869320014209030) (lf 3309863) (lf 7674611223571009454092) (lf 79791760605869320014209030)) (node (lf 30239724216359) (lf 123156241842228) (lf 30239724216359) (lf 30239724216359)) (node (lf 136351858360472) (lf 8855364980474223640600) (lf 136351858360472) (lf 136351858360472)) (node (lf 6510321741) (lf 1080963973643714614) (lf 6510321741) (lf 6510321741))) (node (node (lf 43432789794823) (lf 3244369) (lf 6494001592850987663380) (lf 43432789794823)) (node (lf 32438613270539) (lf 1008919579315667022) (lf 32438613270539) (lf 32438613270539)) (node (lf 44535120437257) (lf 7600959365160463040542) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 1080980466318344256) (lf 15503777959) (lf 15503777959))) (node (node (lf 1220629) (lf 918841536031588368) (lf 936856485370658884) (lf 1220629)) (node (lf 131404458746023) (lf 783705504295010320) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405666967751) (lf 1116988373152940076) (lf 131405666967751) (lf 131405666967751)) (node (lf 1974385) (lf 14161281132) (lf 1974385) (lf 1974385)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 8560226073697495678984) (lf 7158066364012550996100)) (node (lf 1220749) (lf 4295327779) (lf 828759095707631664) (lf 1220749)) (node (lf 135802102669491) (lf 783709902341521432) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038938879508502) (lf 8265096203806836424750) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 110512261243017) (lf 3162419) (lf 828739304498331660) (lf 110512261243017)) (node (lf 1384489) (lf 1080971125167358006) (lf 1384489) (lf 1384489)) (node (lf 34638307647519) (lf 86865713922078) (lf 34638307647519) (lf 34638307647519)) (node (lf 827459) (lf 8855392018564662329398) (lf 827459) (lf 827459))) (node (node (lf 113810124955783) (lf 3490145) (lf 801722104780570644) (lf 113810124955783)) (node (lf 24741897609229) (lf 1117015863829921888) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 8855446048566051340318) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915945) (lf 8265096220299510841420) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14295408773) (lf 878297595049787416) (lf 7674611236765148987428) (lf 14295408773)) (node (lf 62125695688721) (lf 7822239221555506102288) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843434569) (lf 4295442476) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192074449) (lf 950363986791481392) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 11074117765) (lf 3326223) (lf 738678309214519308) (lf 11074117765)) (node (lf 855771350710796430) (lf 131952334995500) (lf 1071954575231909938) (lf 855771350710796430)) (node (lf 9076653868811560468630) (lf 7379517368183718068248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385241) (lf 131948912001076) (lf 5973385241) (lf 5973385241))) (node (node (lf 13624270987) (lf 3440955) (lf 855771899660582926) (lf 13624270987)) (node (lf 57728186064937) (lf 136352529055802) (lf 57728186064937) (lf 57728186064937)) (node (lf 1613893) (lf 9150368773764572102686) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 1080973869248479290) (lf 1925315) (lf 1925315))) (node (node (lf 10035244958226898321416) (lf 3162479) (lf 1071946882005975076) (lf 10035244958226898321416)) (node (lf 34637904994319) (lf 8264825971336519286800) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893197963) (lf 9150368779262130241576) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052578913616040) (lf 950352988990685192) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10671546503) (lf 1080953530968047640) (lf 936838889694953508) (lf 10671546503)) (node (lf 132503030849705) (lf 1080943082922835984) (lf 132503030849705) (lf 132503030849705)) (node (lf 114912858317001) (lf 954873077803057196) (lf 114912858317001) (lf 114912858317001)) (node (lf 2040021) (lf 116012436258896) (lf 2040021) (lf 2040021)))) (node (node (node (lf 13355835527) (lf 3522841) (lf 7231862344203410636812) (lf 13355835527)) (node (lf 1351843) (lf 1008901984982138926) (lf 1351843) (lf 1351843)) (node (lf 66524279119913) (lf 927825091357048856) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711884953) (lf 954875276826345524) (lf 16711884953) (lf 16711884953))) (node (node (lf 13758505101) (lf 3293511) (lf 7674728318260832927758) (lf 13758505101)) (node (lf 128105521160357) (lf 927851487487967304) (lf 128105521160357) (lf 128105521160357)) (node (lf 8412670172895966150788) (lf 8855256897381701435422) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876165) (lf 1117024657037197370) (lf 1876165) (lf 1876165))) (node (node (lf 114909770817673) (lf 3219847) (lf 828759099197292592) (lf 114909770817673)) (node (lf 105015240155307) (lf 756683906530738192) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912724033677) (lf 7527172394363048755240) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503521126143666995246) (lf 116009215361044) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 101715094462613) (lf 927831144039825438) (lf 6567833617236861780010) (lf 101715094462613)) (node (lf 92484965266054652776169490) (lf 711652307498156056) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 132506252353737) (lf 1117024657037197356) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023607) (lf 801728703729385480) (lf 2023607) (lf 2023607))))) (node (node (node (node (lf 1204357) (lf 16510730430) (lf 7674638242969750470664) (lf 1204357)) (node (lf 1269907) (lf 1008898686447255592) (lf 8560226092389193351210) (lf 1269907)) (node (lf 34638441930791) (lf 9150341748868272947224) (lf 34638441930791) (lf 34638441930791)) (node (lf 12544200349672429731860) (lf 927837185984954414) (lf 12544200349672429731860) (lf 12544200349672429731860))) (node (node (lf 110510650499207) (lf 3244331) (lf 6789194529629104635916) (lf 110510650499207)) (node (lf 88859811084653856798556166) (lf 131954482479156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11585104751532957909018) (lf 9150539907251877609496) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 778271) (lf 927841584031465526) (lf 778271) (lf 778271))) (node (node (lf 87420906365067) (lf 3490133) (lf 6789167512429386874900) (lf 87420906365067)) (node (lf 90067113590792198824411146) (lf 1117005970372755534) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99135164195684672269221896) (lf 9150485867354883948574) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642281) (lf 1117024657037197376) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 29138736029701) (lf 954842291477438480) (lf 114359947591760) (lf 29138736029701)) (node (lf 8781505959783715618958) (lf 9150368766067990708240) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532684431) (lf 109955995041836) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946225) (lf 950352991003951142) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 2483101701) (lf 3178761) (lf 720654015100207116) (lf 2483101701)) (node (lf 10551960965571011592206) (lf 109962102112300) (lf 1044931877821808688) (lf 10551960965571011592206)) (node (lf 101717107859607) (lf 8855220865286147522584) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777815) (lf 9150593962542034059310) (lf 1777815) (lf 1777815))) (node (node (lf 7379454317793297612932) (lf 3391797) (lf 936825695555420172) (lf 7379454317793297612932)) (node (lf 57727112241189) (lf 13086752826) (lf 57727112241189) (lf 57727112241189)) (node (lf 12819226783) (lf 954849988058644510) (lf 12819226783) (lf 12819226783)) (node (lf 876611) (lf 9150666024534118629430) (lf 876611) (lf 876611))) (node (node (lf 7600842263877932630150) (lf 3228003) (lf 8781695095570539806740) (lf 7600842263877932630150)) (node (lf 59926672416805) (lf 5829855753602429288464) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443769540) (lf 819747494782402600) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835899593) (lf 9150593979034708475980) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3691192343) (lf 89620398686232) (lf 6789194542823244169252) (lf 3691192343)) (node (lf 35737416605713) (lf 79169132642320) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843434513) (lf 123151745237036) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507124957392) (lf 828760193541537842) (lf 132507124957392) (lf 132507124957392)))) (node (node (node (lf 13221798021) (lf 3457297) (lf 801728703997820940) (lf 13221798021)) (node (lf 88521357598865) (lf 136347495456812) (lf 1044936275868319800) (lf 88521357598865)) (node (lf 31339772813337) (lf 8855256894083166552088) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120901705) (lf 113254932676660) (lf 8120901705) (lf 8120901705))) (node (node (lf 1155085) (lf 3408193) (lf 7010501416418004992014) (lf 1155085)) (node (lf 101716168335525) (lf 112163272884288) (lf 101716168335525) (lf 101716168335525)) (node (lf 55531042086981) (lf 900806791724957726) (lf 55531042086981) (lf 55531042086981)) (node (lf 1597603) (lf 1008918473160097850) (lf 1597603) (lf 1597603))) (node (node (lf 10035389090457605734408) (lf 3342703) (lf 828753601639153702) (lf 10035389090457605734408)) (node (lf 25841409253391) (lf 6420178585559972954128) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551710789) (lf 1080956277062271016) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960491) (lf 950340894631034892) (lf 7449960491) (lf 7449960491))) (node (node (lf 1253401) (lf 107212987269150) (lf 6789167522324991524902) (lf 1253401)) (node (lf 131953275027624) (lf 7822347307946563190800) (lf 131953275027624) (lf 131953275027624)) (node (lf 123709085573321) (lf 1008918473160097836) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023543) (lf 6493884492663606050824) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1122313) (lf 3473695) (lf 6272640659568023879692) (lf 1122313)) (node (lf 1351717) (lf 1116999921649516590) (lf 1351717) (lf 1351717)) (node (lf 66524816023577) (lf 1116976278525181976) (lf 66524816023577) (lf 66524816023577)) (node (lf 761883) (lf 954876376337989684) (lf 761883) (lf 761883))) (node (node (lf 17043571204107) (lf 3457353) (lf 765699907515662356) (lf 17043571204107)) (node (lf 128104984289417) (lf 1117002669690388552) (lf 128104984289417) (lf 128104984289417)) (node (lf 5302181895) (lf 918821190502924318) (lf 5302181895) (lf 5302181895)) (node (lf 7449944167) (lf 1008916274136809536) (lf 7449944167) (lf 7449944167))) (node (node (lf 7674638247921714299016) (lf 734170311808974864) (lf 1044931881311469616) (lf 7674638247921714299016)) (node (lf 97318524477583) (lf 79168327221264) (lf 97318524477583) (lf 97318524477583)) (node (lf 112713499443340) (lf 8855446054063609479208) (lf 112713499443340) (lf 112713499443340)) (node (lf 132507192090799) (lf 950360686377500692) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 101715631349909) (lf 1008895937332641822) (lf 7674638261661448142890) (lf 101715631349909)) (node (lf 133602945163411) (lf 7526983234382605828120) (lf 133602945163411) (lf 133602945163411)) (node (lf 8855446076609906966728) (lf 927837185984856110) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8121032761) (lf 87970057912328) (lf 8121032761) (lf 8121032761))))) (node (node (node (node (lf 1204359) (lf 7584096321) (lf 7674647250169005228040) (lf 1204359)) (node (lf 10805797013) (lf 95668450738220) (lf 7010564485504485965872) (lf 10805797013)) (node (lf 65424633258023) (lf 83567179038744) (lf 65424633258023) (lf 65424633258023)) (node (lf 972894631594852500) (lf 1116988373153087534) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 84122371432581) (lf 3359023) (lf 792710507479302156) (lf 84122371432581)) (node (lf 100616656707719) (lf 107214597996598) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738356244527) (lf 756691601769955358) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709622460577) (lf 7527172402059630149686) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 96216999387271) (lf 3473751) (lf 6789194534027151147028) (lf 96216999387271)) (node (lf 95668988559498) (lf 1080980466318344259) (lf 95668988559498) (lf 95668988559498)) (node (lf 110514274869385) (lf 8855355976573503766558) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751488355205487820840) (lf 8855365006862502707272) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10182981044251920580612) (lf 1080971122617221136) (lf 6567788577942053109796) (lf 10182981044251920580612)) (node (lf 35737416622125) (lf 900799095143563280) (lf 35737416622125) (lf 35737416622125)) (node (lf 1071971074416623758) (lf 131948911951916) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7584194665) (lf 950357389318963242) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 4630618117) (lf 3326217) (lf 720657313635139596) (lf 4630618117)) (node (lf 86441664369572064459407374) (lf 113260637044780) (lf 8560118010396182773810) (lf 86441664369572064459407374)) (node (lf 135802505322675) (lf 83567179104280) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023623) (lf 1008906378532012084) (lf 2023623) (lf 2023623))) (node (node (lf 1006739467) (lf 3408183) (lf 6272559595874242691086) (lf 1006739467)) (node (lf 57727112241161) (lf 113262784528442) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362592305) (lf 783713200071098398) (lf 4362592305) (lf 4362592305)) (node (lf 1990885) (lf 116553870213178) (lf 1990885) (lf 1990885))) (node (node (lf 1187857) (lf 3228009) (lf 792723705108496420) (lf 1187857)) (node (lf 11068532859376786292772) (lf 684626311687372816) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8560262142083443769480) (lf 918826688060948520) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803241) (lf 8855446074954330406990) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3691241495) (lf 900827138058944536) (lf 6789203550022498926628) (lf 3691241495)) (node (lf 62126769446953) (lf 1008885487811117072) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192781) (lf 112155286831148) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506722107568) (lf 1044951123972915250) (lf 132506722107568) (lf 132506722107568)))) (node (node (node (lf 2617319431) (lf 3178773) (lf 1044923083876270092) (lf 2617319431)) (node (lf 15100813457) (lf 95668450836526) (lf 15100813457) (lf 15100813457)) (node (lf 66524816023607) (lf 918817891968040984) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564368585) (lf 136347495432244) (lf 14564368585) (lf 14564368585))) (node (node (lf 42334217707533) (lf 3522881) (lf 6789167509130851991566) (lf 42334217707533)) (node (lf 97318121824393) (lf 116561319460928) (lf 97318121824393) (lf 97318121824393)) (node (lf 125907840344261) (lf 1008893184392462366) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 1008919572671742010) (lf 7047258181) (lf 7047258181))) (node (node (lf 97316511015049) (lf 3375481) (lf 801734202898137130) (lf 97316511015049)) (node (lf 34637770711055) (lf 7379409277394614468624) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551661581) (lf 8855256902879259574312) (lf 59928551661581) (lf 59928551661581)) (node (lf 130857655943338) (lf 950357387305697292) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 10330428896601853558792) (lf 107212987334686) (lf 7674638259462424887334) (lf 10330428896601853558792)) (node (lf 131953274978448) (lf 8265096187314162008080) (lf 131953274978448) (lf 131953274978448)) (node (lf 123709085573265) (lf 1008919572671741996) (lf 123709085573265) (lf 123709085573265)) (node (lf 7986798647) (lf 720654014831771656) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 22541666230281) (lf 3195173) (lf 7010510422517748121612) (lf 22541666230281)) (node (lf 88255274414891845003001860) (lf 10939269172) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 136901614297257) (lf 8855337958876459368472) (lf 136901614297257) (lf 136901614297257)) (node (lf 1007691) (lf 1008922871206674484) (lf 1007691) (lf 1007691))) (node (node (lf 43431850270727) (lf 3457357) (lf 936836693356052500) (lf 43431850270727)) (node (lf 8560081976655523119240) (lf 954875284275494988) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13490512007) (lf 1116979577060016158) (lf 13490512007) (lf 13490512007)) (node (lf 7449927719) (lf 954875276826345536) (lf 7449927719) (lf 7449927719))) (node (node (lf 1204243) (lf 783715955024183312) (lf 936846589766008882) (lf 1204243)) (node (lf 131403519221903) (lf 918813493921415184) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028331806735) (lf 95661404307500) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175194287) (lf 90170691575844) (lf 16175194287) (lf 16175194287))) (node (node (lf 119309428007049) (lf 1116982328389730334) (lf 6789203553321033809962) (lf 119309428007049)) (node (lf 133052920774802) (lf 8855148807692109463576) (lf 133052920774802) (lf 133052920774802)) (node (lf 8855446076609906933904) (lf 819750793585803310) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 136905775456441) (lf 7674584199774221926408) (lf 136905775456441) (lf 136905775456441)))))) (node (node (node (node (node (lf 90117) (lf 8255332411) (lf 7674593206973476683784) (lf 90117)) (node (lf 7969822190145161576584) (lf 92369915904040) (lf 7231952432688632627242) (lf 7969822190145161576584)) (node (lf 31339638464533) (lf 756688304174596120) (lf 31339638464533) (lf 31339638464533)) (node (lf 1745107) (lf 95661807058990) (lf 1745107) (lf 1745107))) (node (node (lf 79791760533807327459983364) (lf 3162407) (lf 6789167508031340363788) (lf 79791760533807327459983364)) (node (lf 1026913085091496068) (lf 116559171977268) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 136351858475160) (lf 9150503878454858579992) (lf 136351858475160) (lf 136351858475160)) (node (lf 1663131) (lf 1117024657037197364) (lf 1663131) (lf 1663131))) (node (node (lf 43432789794827) (lf 3457359) (lf 7231862348601457147924) (lf 43432789794827)) (node (lf 32438747504683) (lf 954876381639639118) (lf 32438747504683) (lf 32438747504683)) (node (lf 40136939708425) (lf 1080950779504230430) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 1008919572671742016) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013723795) (lf 89619861864464) (lf 1044936279357980728) (lf 12013723795)) (node (lf 131404458746027) (lf 1116971880478507024) (lf 131404458746027) (lf 131404458746027)) (node (lf 100949364644899552838074382) (lf 954858784151683116) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911023) (lf 116010289201200) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1597579) (lf 3227907) (lf 7674701293364533772296) (lf 1597579)) (node (lf 10805747853) (lf 107214597963820) (lf 7010591507102250238000) (lf 10805747853)) (node (lf 105015777091763) (lf 1008889885857513496) (lf 105015777091763) (lf 105015777091763)) (node (lf 974919) (lf 8265069182209072152622) (lf 974919) (lf 974919))) (node (node (lf 92919001391241) (lf 3211569) (lf 7231952416195958210572) (lf 92919001391241)) (node (lf 8486285992611741450374) (lf 1008906383028650038) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 34638576148527) (lf 86864908615710) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709555343520) (lf 8265069186607118663734) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 96217938911371) (lf 3408225) (lf 792714905525813268) (lf 96217938911371)) (node (lf 26941055131685) (lf 1080987066810892384) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455598217) (lf 9150512888952648220702) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803303) (lf 9150593976835685220424) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10268876933) (lf 89620398571544) (lf 6567806592340562624548) (lf 10268876933)) (node (lf 62125695688745) (lf 1080943082922737680) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843434573) (lf 1008906378532012076) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584161873) (lf 950357389721616432) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 10000343173) (lf 3162383) (lf 6789068428839538032652) (lf 10000343173)) (node (lf 855771900802187414) (lf 123156241842220) (lf 855781792983531570) (lf 855771900802187414)) (node (lf 9076653869361651925142) (lf 1080947480969248792) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 112155286782004) (lf 6510288981) (lf 6510288981))) (node (node (lf 11476770955) (lf 3277113) (lf 792721504877281294) (lf 11476770955)) (node (lf 57728185999397) (lf 131952334995514) (lf 57728185999397) (lf 57728185999397)) (node (lf 1614019) (lf 7527055295275178770462) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 927851479636181050) (lf 1892547) (lf 1892547))) (node (node (lf 44531361898505) (lf 3244397) (lf 936838893184614436) (lf 44531361898505)) (node (lf 61026184060971) (lf 7526956208386795044880) (lf 61026184060971) (lf 61026184060971)) (node (lf 15772262603) (lf 1116985074618040360) (lf 15772262603) (lf 15772262603)) (node (lf 8855486620552901755048) (lf 9150666041026793046100) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12282175639) (lf 954870333587488792) (lf 828752498637864996) (lf 12282175639)) (node (lf 91882494649641645491191824) (lf 927820693310537744) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 62127843385361) (lf 136347495432236) (lf 62127843385361) (lf 62127843385361)) (node (lf 2040051) (lf 116010825646136) (lf 2040051) (lf 2040051)))) (node (node (node (lf 13355786375) (lf 3424537) (lf 6567779557548658819084) (lf 13355786375)) (node (lf 319523) (lf 918829992434565166) (lf 319523) (lf 319523)) (node (lf 35737953542169) (lf 1116976278525132824) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272217) (lf 1080973869248479284) (lf 15101272217) (lf 15101272217))) (node (node (lf 9731940491) (lf 3260741) (lf 6789203537927871021070) (lf 9731940491)) (node (lf 97318121808009) (lf 136350381572160) (lf 97318121808009) (lf 97318121808009)) (node (lf 7822338331541218279556) (lf 7379517371482252951582) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908965) (lf 1117009263874179130) (lf 1908965) (lf 1908965))) (node (node (lf 97317584773261) (lf 3506553) (lf 93469226663978) (lf 97317584773261)) (node (lf 91277957943850287122169870) (lf 9150296708473952649232) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724082885) (lf 1008898681950699560) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 116007872856076) (lf 1957999) (lf 1957999))) (node (node (lf 10330573028832560971784) (lf 900827138461597726) (lf 7674674288259443916838) (lf 10330573028832560971784)) (node (lf 32439150206995) (lf 9150666003643397701648) (lf 32439150206995) (lf 32439150206995)) (node (lf 132506252353741) (lf 1117009263874179116) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023667) (lf 747685508200841224) (lf 2023667) (lf 2023667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2015422) (lf 7674611221371986198536) (lf 77978150488493595035746308)) (node (lf 3959676955) (lf 92369916002344) (lf 855777394937020458) (lf 3959676955)) (node (lf 34638441930803) (lf 7822176175558769311768) (lf 34638441930803) (lf 34638441930803)) (node (lf 1744981) (lf 1116988373153038382) (lf 1744981) (lf 1744981))) (node (node (lf 79791760605869320014209028) (lf 3326247) (lf 8560054939110678544396) (lf 79791760605869320014209028)) (node (lf 30239724199943) (lf 123151745310772) (lf 30239724199943) (lf 30239724199943)) (node (lf 34638576115755) (lf 9150512885654113337368) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820749) (lf 1116992771199549494) (lf 6241820749) (lf 6241820749))) (node (node (lf 43433863667727) (lf 3375445) (lf 7674593213570546450452) (lf 43433863667727)) (node (lf 58827831877675) (lf 1080977171206242382) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729259970569) (lf 7822320294045380313118) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 1117009263874179136) (lf 1908841) (lf 1908841))) (node (node (lf 29138736029715) (lf 927848735286345744) (lf 1044942876427747396) (lf 29138736029715)) (node (lf 131403384938639) (lf 7822203192758487072784) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967695) (lf 100059182432300) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856946281) (lf 950352990869733412) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 1089541) (lf 3482023) (lf 936823496532164616) (lf 1089541)) (node (lf 87971266199692) (lf 10939269164) (lf 8781478938181588418608) (lf 87971266199692)) (node (lf 105015777091751) (lf 7527055291976643887128) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777875) (lf 8855392014166615818286) (lf 1777875) (lf 1777875))) (node (node (lf 6198790635083801870468) (lf 3195187) (lf 8560145011103226118156) (lf 6198790635083801870468)) (node (lf 26940786663461) (lf 1116992774085738550) (lf 26940786663461) (lf 26940786663461)) (node (lf 105015642808479) (lf 900806791724892190) (lf 105015642808479) (lf 105015642808479)) (node (lf 876647) (lf 9150539923744552026166) (lf 876647) (lf 876647))) (node (node (lf 113811198828687) (lf 3514795) (lf 7674674278363839266836) (lf 113811198828687)) (node (lf 59926403964965) (lf 1117015865977405536) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668971721) (lf 9150593953745941037086) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108608430249) (lf 8855392030659290234956) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 954846693886673028) (lf 89620398637080) (lf 8560054952304818077732) (lf 954846693886673028)) (node (lf 35737416605737) (lf 8264961079325340647440) (lf 35737416605737) (lf 35737416605737)) (node (lf 44535523123217) (lf 109955995090988) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192074417) (lf 950373882396278832) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 13221601413) (lf 3375377) (lf 747685508469276684) (lf 13221601413)) (node (lf 10805829785) (lf 131954482479148) (lf 7674701319752812838968) (lf 10805829785)) (node (lf 1515577) (lf 7527091320773662916632) (lf 1515577) (lf 1515577)) (node (lf 6510288969) (lf 136347495383092) (lf 6510288969) (lf 6510288969))) (node (node (lf 11476885643) (lf 3473723) (lf 936836692953399310) (lf 11476885643)) (node (lf 57727649128457) (lf 109962102112320) (lf 57727649128457) (lf 57727649128457)) (node (lf 46734412161093) (lf 819741997224329246) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 1117002666804314170) (lf 1925283) (lf 1925283))) (node (node (lf 10035389073414974177288) (lf 3211631) (lf 765703206855852070) (lf 10035389073414974177288)) (node (lf 61027123601455) (lf 8855121781696298680336) (lf 61027123601455) (lf 61027123601455)) (node (lf 15772246155) (lf 92363272126504) (lf 15772246155) (lf 15772246155)) (node (lf 1925227) (lf 950357387037261832) (lf 1925227) (lf 1925227))) (node (node (lf 12282224791) (lf 1080971123154092056) (lf 1044925280752042020) (lf 12282224791)) (node (lf 132503030849681) (lf 1116971880478670864) (lf 132503030849681) (lf 132503030849681)) (node (lf 123709085573325) (lf 1008916274136809516) (lf 123709085573325) (lf 123709085573325)) (node (lf 16711983317) (lf 720652915320127496) (lf 16711983317) (lf 16711983317)))) (node (node (node (lf 11208417415) (lf 3359007) (lf 7674584201973245181964) (lf 11208417415)) (node (lf 1368227) (lf 1008913530592428078) (lf 1368227) (lf 1368227)) (node (lf 66524279119897) (lf 954846689523925016) (lf 66524279119897) (lf 66524279119897)) (node (lf 778333) (lf 1008918473160097844) (lf 778333) (lf 778333))) (node (node (lf 13758472325) (lf 3375433) (lf 936826795067047950) (lf 13758472325)) (node (lf 128104447385737) (lf 954873085252239432) (lf 128104447385737) (lf 128104447385737)) (node (lf 1630279) (lf 9150404802561591132190) (lf 1630279) (lf 1630279)) (node (lf 1876133) (lf 918844280247222336) (lf 1876133) (lf 1876133))) (node (node (lf 114910844690577) (lf 3416479) (lf 855780696961564720) (lf 114910844690577)) (node (lf 97318524510351) (lf 7822176171160722800656) (lf 97318524510351) (lf 97318524510351)) (node (lf 114362968260804) (lf 7822320299542938452008) (lf 114362968260804) (lf 114362968260804)) (node (lf 110620845065368920025317422) (lf 950350790772703252) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 88520954929289) (lf 927848736225869854) (lf 6789194546121779052586) (lf 88520954929289)) (node (lf 92487031319406406334308386) (lf 711652307900809240) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 123709085524113) (lf 95661404356654) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577781943) (lf 828750301493657608) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1335429) (lf 8121098337) (lf 8560081958509419560968) (lf 1335429)) (node (lf 1269899) (lf 1008913530189774888) (lf 936842188229836842) (lf 1269899)) (node (lf 65424767508519) (lf 783709901133545496) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544182333624451366932) (lf 954858784151830574) (lf 12544182333624451366932) (lf 12544182333624451366932))) (node (node (lf 92919001325703) (lf 3309867) (lf 7010555458514021908492) (lf 92919001325703)) (node (lf 88859811120682653817520134) (lf 136350381572148) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11585104751532957843482) (lf 8855446045267516456984) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1843297) (lf 954863182198341686) (lf 1843297) (lf 1843297))) (node (node (lf 96216999387275) (lf 3539285) (lf 7674611227969055965204) (lf 96216999387275)) (node (lf 90068884532267570048622626) (lf 1008922875703066708) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 99135754527527676485877768) (lf 7600977379558972555294) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129453998121) (lf 7822338331533634011208) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 46732801155093) (lf 954870333050617872) (lf 127554087125096) (lf 46732801155093)) (node (lf 8781505959233624260750) (lf 819734300642934800) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071971074416656582) (lf 112155286732844) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7584211049) (lf 950356289538883622) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 4630585349) (lf 3211529) (lf 6051171644292049518604) (lf 4630585349)) (node (lf 10551960982613777399830) (lf 109964249595948) (lf 7010591508201761865778) (lf 10551960982613777399830)) (node (lf 135802102669479) (lf 9150368770466037219352) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728711) (lf 9150666020136072118318) (lf 1728711) (lf 1728711))) (node (node (lf 7379454317793767399558) (lf 3424565) (lf 1044912086612508684) (lf 7379454317793767399558)) (node (lf 26940786663433) (lf 109964249595962) (lf 26940786663433) (lf 26940786663433)) (node (lf 105015575691422) (lf 1008893184392396830) (lf 105015575691422) (lf 105015575691422)) (node (lf 106994141370981130044981282) (lf 109955995140154) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7600842271574581174410) (lf 3309923) (lf 1071938082557493268) (lf 7600842271574581174410)) (node (lf 59926672416781) (lf 6198790635077291409424) (lf 59926672416781) (lf 59926672416781)) (node (lf 7969930299079227113608) (lf 92362869407784) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835899561) (lf 9150666036628746534988) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2080563219) (lf 107212584730648) (lf 7674638258362913259556) (lf 2080563219)) (node (lf 62126769446957) (lf 900799095143612432) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750395977) (lf 131948912001068) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507124957360) (lf 950360688390766642) (lf 132507124957360) (lf 132507124957360)))) (node (node (node (lf 7231862348606289805445) (lf 3490065) (lf 828750301762093068) (lf 7231862348606289805445)) (node (lf 123705863954577) (lf 136352529055788) (lf 8781695115361749106744) (lf 123705863954577)) (node (lf 66524279136309) (lf 9150404799263056248856) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973286937) (lf 116553870213172) (lf 5973286937) (lf 5973286937))) (node (node (lf 24740152582155) (lf 3440961) (lf 738668411462385678) (lf 24740152582155)) (node (lf 92919941079177) (lf 113260637044800) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681079912863791333380) (lf 918821190502875166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 1080976068271767610) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79724190736521) (lf 3375473) (lf 882796797167697958) (lf 79724190736521)) (node (lf 61026049810471) (lf 711647909451644944) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162629) (lf 1116985074618105896) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 950349690724188172) (lf 16040943819) (lf 16040943819))) (node (node (lf 13745439023113) (lf 783715955963707422) (lf 765703203366191142) (lf 13745439023113)) (node (lf 1080961229026295952) (lf 8265069165716397735952) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132505178595529) (lf 1080976068271767596) (lf 132505178595529) (lf 132505178595529)) (node (lf 8121147507) (lf 6789032397843495747592) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 13745036271623) (lf 3490079) (lf 6494001588452941152268) (lf 13745036271623)) (node (lf 29140078370853) (lf 100066497314868) (lf 29140078370853) (lf 29140078370853)) (node (lf 66524279021593) (lf 7527172385566955733016) (lf 66524279021593) (lf 66524279021593)) (node (lf 778267) (lf 1008919572671742004) (lf 778267) (lf 778267))) (node (node (lf 25839664226315) (lf 3539273) (lf 792721505279934484) (lf 25839664226315)) (node (lf 128105521160329) (lf 1117002671837872200) (lf 128105521160329) (lf 128105521160329)) (node (lf 98531217785703672605851654) (lf 954849988058759198) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986815079) (lf 1080973869248479296) (lf 7986815079) (lf 7986815079))) (node (node (lf 7674638256168252850316) (lf 878285499884830736) (lf 96767761547312) (lf 7674638256168252850316)) (node (lf 131403519221927) (lf 819734300642869264) (lf 131403519221927) (lf 131403519221927)) (node (lf 114362968211596) (lf 9150593959243499175976) (lf 114362968211596) (lf 114362968211596)) (node (lf 16175194343) (lf 950367283447365652) (lf 16175194343) (lf 16175194343))) (node (node (lf 101715094446217) (lf 1008913529518686238) (lf 8560081977201117233194) (lf 101715094446217)) (node (lf 100067571941522) (lf 7600770210677578252312) (lf 100067571941522) (lf 100067571941522)) (node (lf 8265082710607389065360) (lf 1008901980485484590) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13872496543862660726840) (lf 6125057697579801018376) (lf 13872496543862660726840) (lf 13872496543862660726840))))) (node (node (node (node (lf 1335431) (lf 3162371) (lf 8560090965708674318344) (lf 1335431)) (node (lf 1319067) (lf 107214061027372) (lf 7674647272159237783600) (lf 1319067)) (node (lf 93694038668630720082395158) (lf 900803493190008856) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778329) (lf 7527172397661583638574) (lf 778329) (lf 778329))) (node (node (lf 92918464454789) (lf 3408175) (lf 6789203536828359393292) (lf 92918464454789)) (node (lf 127005875314855) (lf 100066497396790) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356244511) (lf 756691603112132638) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101264080) (lf 8265042165009354391606) (lf 15101264080) (lf 15101264080))) (node (node (lf 113809185431687) (lf 3490135) (lf 7010555462912068419604) (lf 113809185431687)) (node (lf 128654538793122) (lf 1080980471888609364) (lf 128654538793122) (lf 128654538793122)) (node (lf 128107132035271) (lf 9150503881753393463326) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807456308923179341512744) (lf 9150512912042392404040) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 83418980840614172431630340) (lf 1116982327450206224) (lf 7674593222366639472676) (lf 83418980840614172431630340)) (node (lf 26941189365777) (lf 918813493921480720) (lf 26941189365777) (lf 26941189365777)) (node (lf 1071970524325265550) (lf 136347495333932) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129722695761) (lf 950360687853895722) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 2483200005) (lf 3178765) (lf 6051198665889813790732) (lf 2483200005)) (node (lf 105014166282391) (lf 113262784528428) (lf 828760195219259442) (lf 105014166282391)) (node (lf 105015642742935) (lf 900803493190074392) (lf 105015642742935) (lf 105015642742935)) (node (lf 1630359) (lf 1080963973643681844) (lf 1630359) (lf 1630359))) (node (node (lf 2885787659) (lf 3424567) (lf 6493920524759159963662) (lf 2885787659)) (node (lf 31339370061861) (lf 116559171977274) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362543153) (lf 6715398556030482104350) (lf 4362543153) (lf 4362543153)) (node (lf 1876163) (lf 123151745286202) (lf 1876163) (lf 1876163))) (node (node (lf 9346855575561) (lf 3309929) (lf 801730904363253796) (lf 9346855575561)) (node (lf 11068532859376786243596) (lf 6715299469142098378768) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8560262142083443753096) (lf 927833887449907240) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789159081) (lf 9150593980134220103758) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3691175943) (lf 918823944382414872) (lf 7010564478907416199204) (lf 3691175943)) (node (lf 62125695639569) (lf 1080943082922786832) (lf 62125695639569) (lf 62125695639569)) (node (lf 53331750395921) (lf 113254932676652) (lf 53331750395921) (lf 53331750395921)) (node (lf 1990771) (lf 116010422992946) (lf 1990771) (lf 1990771)))) (node (node (node (lf 2617368583) (lf 3195157) (lf 87970326347788) (lf 2617368583)) (node (lf 123705863905425) (lf 107214061125678) (lf 123705863905425) (lf 123705863905425)) (node (lf 31339772715033) (lf 927825091356999704) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711885013) (lf 918844280247222324) (lf 16711885013) (lf 16711885013))) (node (node (lf 9887652990688889487364) (lf 3547567) (lf 7674611224670521081870) (lf 9887652990688889487364)) (node (lf 128104984289447) (lf 123156241842240) (lf 128104984289447) (lf 128104984289447)) (node (lf 112713432342661) (lf 1080950779504132126) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 1080977167783411770) (lf 7047258149) (lf 7047258149))) (node (node (lf 114908697059465) (lf 3408249) (lf 828755800662409258) (lf 114908697059465)) (node (lf 61027123585063) (lf 7526983229984559317008) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827939109294114947140) (lf 9150404808059149271080) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722466349) (lf 950360685840629772) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10330573011789929414664) (lf 89620801339422) (lf 8560081975002093977638) (lf 10330573011789929414664)) (node (lf 1466419) (lf 8855391997673941401616) (lf 1466419) (lf 1466419)) (node (lf 132505178595473) (lf 1080977167783411756) (lf 132505178595473) (lf 132505178595473)) (node (lf 16712130803) (lf 7674485120582419595272) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 40133852274697) (lf 3227941) (lf 8560036924712169029644) (lf 40133852274697)) (node (lf 88255274414894044026257412) (lf 13086752820) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 136901614297241) (lf 9150485864056349065240) (lf 136901614297241) (lf 136901614297241)) (node (lf 614427) (lf 1080980466318344244) (lf 614427) (lf 614427))) (node (node (lf 25840603766799) (lf 3539277) (lf 87970863218708) (lf 25840603766799)) (node (lf 8560118005452542083208) (lf 1008918479804039244) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13893165191) (lf 900806791725056030) (lf 13893165191) (lf 13893165191)) (node (lf 16040927463) (lf 1008918473160097856) (lf 16040927463) (lf 16040927463))) (node (node (lf 1543675923) (lf 89619861766160) (lf 1044932980823097394) (lf 1543675923)) (node (lf 105015105904807) (lf 927820693310373904) (lf 105015105904807) (lf 105015105904807)) (node (lf 100949364644900102929465414) (lf 95661806960684) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507191861423) (lf 116009483894820) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 6789122479188201341064) (lf 1116999920575774750) (lf 7010564482205951082538) (lf 6789122479188201341064)) (node (lf 1089971177395601554) (lf 9150296712871999160344) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8855446076609772716176) (lf 819750793988456494) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16712016057) (lf 8560027915313891016712) (lf 16712016057) (lf 16712016057)))))) (node (node (node (node (node (lf 155653) (lf 8255266875) (lf 8560036922513145774088) (lf 155653)) (node (lf 7969822190145161560200) (lf 819747502097350696) (lf 7674674290458467172394) (lf 7969822190145161560200)) (node (lf 1387139475112869924) (lf 756688304577249304) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1728707) (lf 900815587818029102) (lf 1728707) (lf 1728707))) (node (node (lf 79791760605864921497911300) (lf 3211559) (lf 7010528436916257636364) (lf 79791760605864921497911300)) (node (lf 125355399856260) (lf 116561319460916) (lf 125355399856260) (lf 125355399856260)) (node (lf 1116994424628641944) (lf 7822347312344609701912) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 14094516378) (lf 100059853570102) (lf 14094516378) (lf 14094516378))) (node (node (lf 43433863536651) (lf 3490127) (lf 7674584206371291693076) (lf 43433863536651)) (node (lf 25841543503883) (lf 954876383787122766) (lf 25841543503883) (lf 25841543503883)) (node (lf 57729259986953) (lf 1116979577060065310) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 1080977167783411776) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013756563) (lf 107212047908880) (lf 101165808058424) (lf 12013756563)) (node (lf 131403384971407) (lf 783705503489703952) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405666967755) (lf 1008901980485435436) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040714415) (lf 116010423418930) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 1335443) (lf 3252619) (lf 7674728314962298044424) (lf 1335443)) (node (lf 1319061) (lf 10939220012) (lf 7674674293757002055728) (lf 1319061)) (node (lf 101717107957927) (lf 1080947480969183256) (lf 101717107957927) (lf 101717107957927)) (node (lf 581655) (lf 8855364992568851546158) (lf 581655) (lf 581655))) (node (node (lf 110511187435657) (lf 3244337) (lf 7674674273965792755724) (lf 110511187435657)) (node (lf 8486322021408760414342) (lf 1008913531129298998) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 34638576148511) (lf 819741997224263710) (lf 34638576148511) (lf 34638576148511)) (node (lf 843877) (lf 9150512902146787754038) (lf 843877) (lf 843877))) (node (node (lf 113810124955787) (lf 3440993) (lf 8781442893991406600212) (lf 113810124955787)) (node (lf 26941055131661) (lf 1080987063388209219) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906181) (lf 8855392005370522796062) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404873) (lf 9150666034429723279432) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14295441557) (lf 107212584615960) (lf 6789167521225479897124) (lf 14295441557)) (node (lf 35737416622097) (lf 1116971880478572560) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535523155985) (lf 1080963973643681836) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584161841) (lf 828759094029910064) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 11074084997) (lf 3244303) (lf 7231790286609372577804) (lf 11074084997)) (node (lf 855771900802187406) (lf 123151745310764) (lf 1044932977333436466) (lf 855771900802187406)) (node (lf 9076626847213796245654) (lf 1116976278525083672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 113254932627508) (lf 5973385289) (lf 5973385289))) (node (node (lf 13624254603) (lf 3359035) (lf 801728704132038670) (lf 13624254603)) (node (lf 57727112224777) (lf 131954482479162) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630403) (lf 7822203200455068467230) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 954873077803057210) (lf 1892515) (lf 1892515))) (node (node (lf 26939175837705) (lf 3309933) (lf 1044925284241702948) (lf 26939175837705)) (node (lf 26941189316623) (lf 7600743184681767469072) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980235) (lf 783718697629237288) (lf 13758980235) (lf 13758980235)) (node (lf 9150634525732254580904) (lf 9150666047623862812768) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10671546515) (lf 1008895936929988632) (lf 855774096402137124) (lf 10671546515)) (node (lf 91882494649641645356941328) (lf 954842291477413904) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 62128917192721) (lf 918844280247222316) (lf 62128917192721) (lf 62128917192721)) (node (lf 1990869) (lf 950373883738456132) (lf 1990869) (lf 1990869)))) (node (node (node (lf 10134610055) (lf 3473689) (lf 6789140486433576091660) (lf 10134610055)) (node (lf 352291) (lf 927837191689322542) (lf 352291) (lf 352291)) (node (lf 66524816023605) (lf 900803493190172696) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711885001) (lf 1117002666804314164) (lf 16711885001) (lf 16711885001))) (node (node (lf 13758472331) (lf 3293509) (lf 7010591488410552565774) (lf 13758472331)) (node (lf 128104984289445) (lf 136352529055808) (lf 128104984289445) (lf 128104984289445)) (node (lf 8412634141899923931268) (lf 7527091324072197799966) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 1080987063388209210) (lf 15638241477) (lf 15638241477))) (node (node (lf 114910844559501) (lf 3539321) (lf 1071950180540858410) (lf 114910844559501)) (node (lf 91277957943850287122137102) (lf 756683905188560912) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724082829) (lf 1080956277062369320) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856700463) (lf 950356287928270862) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 88520954929301) (lf 918823944785068062) (lf 8560118003799113007142) (lf 88520954929301)) (node (lf 32439284424723) (lf 711652306961285144) (lf 32439284424723) (lf 32439284424723)) (node (lf 123709085556881) (lf 1080987063388209196) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577880247) (lf 765699906710355976) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1106053) (lf 1949886) (lf 765686710691774472) (lf 1106053)) (node (lf 3959644171) (lf 107213658521640) (lf 7674728333653995716650) (lf 3959644171)) (node (lf 31339772796967) (lf 8264898033328603856920) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544200349672429731908) (lf 900815587818078254) (lf 12544200349672429731908) (lf 12544200349672429731908))) (node (node (lf 84122371432583) (lf 3162411) (lf 765688909715030028) (lf 84122371432583)) (node (lf 88858040197222780681601030) (lf 123158389325876) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11584834533905444192282) (lf 8265096191712208519192) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 794719) (lf 900819985864589366) (lf 794719) (lf 794719))) (node (node (lf 81604190059559036492267526) (lf 3391829) (lf 6494019607249497178132) (lf 81604190059559036492267526)) (node (lf 32438747488267) (lf 1080977173353726030) (lf 32438747488267) (lf 32438747488267)) (node (lf 57729796874249) (lf 8265042151815214858270) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738633) (lf 1080987063388209216) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 46730922074131) (lf 954842291477176336) (lf 107762877825092) (lf 46730922074131)) (node (lf 131404458745999) (lf 8264925050528321617936) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405532717255) (lf 3892740140) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211053) (lf 950356289404665892) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 872488965) (lf 3514795) (lf 8781587002582412951560) (lf 872488965)) (node (lf 1302559) (lf 4496818220) (lf 882802291236175920) (lf 1302559)) (node (lf 105015777091735) (lf 7600842268271616311320) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777863) (lf 9150539919346505515054) (lf 1777863) (lf 1777863))) (node (node (lf 7379382255801213173892) (lf 3227955) (lf 855760902262603788) (lf 7379382255801213173892)) (node (lf 31338833174565) (lf 1116999922186387510) (lf 31338833174565) (lf 31338833174565)) (node (lf 12819292335) (lf 918821190502809630) (lf 12819292335) (lf 12819292335)) (node (lf 942183) (lf 8855446061760190873654) (lf 942183) (lf 942183))) (node (node (lf 6420178585566483398790) (lf 3539297) (lf 828743702544842772) (lf 6420178585566483398790)) (node (lf 59926403964941) (lf 1117024659922944112) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035209) (lf 9150666011339979096094) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789388489) (lf 9150539935839179931724) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1237015) (lf 819744752580083736) (lf 765702103854563364) (lf 1237015)) (node (lf 26941055115281) (lf 8855256889685120040976) (lf 26941055115281) (lf 26941055115281)) (node (lf 62128917192783) (lf 113254932627500) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507191877809) (lf 1044951123838697520) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 11074183301) (lf 3408145) (lf 765699906978791436) (lf 11074183301)) (node (lf 10805829777) (lf 136347495268387) (lf 882806689282687032) (lf 10805829777)) (node (lf 35737953558581) (lf 7600878297068635340824) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120967257) (lf 109955995140148) (lf 8120967257) (lf 8120967257))) (node (node (lf 13624500363) (lf 3350935) (lf 87970460565518) (lf 13624500363)) (node (lf 57728185999369) (lf 109964249595968) (lf 57728185999369) (lf 57728185999369)) (node (lf 55530505183301) (lf 86865311334430) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990851) (lf 927853678659469370) (lf 1990851) (lf 1990851))) (node (node (lf 10035389090457605750796) (lf 3244399) (lf 792724804620124198) (lf 10035389090457605750796)) (node (lf 61026184060943) (lf 9150269686876188377104) (lf 61026184060943) (lf 61026184060943)) (node (lf 8634004080183119200394) (lf 927833887449972776) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 950360685572194312) (lf 7449976939) (lf 7449976939))) (node (node (lf 12282159239) (lf 1116999920173121560) (lf 6494019617145101828134) (lf 12282159239)) (node (lf 132503030800529) (lf 7822320286348798918672) (lf 132503030800529) (lf 132503030800529)) (node (lf 132505178595533) (lf 1080973869248479276) (lf 132505178595533) (lf 132505178595533)) (node (lf 1876181) (lf 6051162634893771505672) (lf 1876181) (lf 1876181)))) (node (node (node (lf 13356032135) (lf 3408159) (lf 8560027917512914272268) (lf 13356032135)) (node (lf 1400995) (lf 1080959579020197934) (lf 1400995) (lf 1400995)) (node (lf 35737953443865) (lf 1008889885857677336) (lf 35737953443865) (lf 35737953443865)) (node (lf 761931) (lf 1080976068271767604) (lf 761931) (lf 761931))) (node (node (lf 918813498284261508) (lf 3408201) (lf 738678309751390228) (lf 918813498284261508)) (node (lf 101716705222793) (lf 1008916280780783688) (lf 101716705222793) (lf 101716705222793)) (node (lf 5302198343) (lf 86865714036766) (lf 5302198343) (lf 5302198343)) (node (lf 15369543845) (lf 927851479636181056) (lf 15369543845) (lf 15369543845))) (node (node (lf 6493974569610265067656) (lf 3383707) (lf 882802294725836848) (lf 6493974569610265067656)) (node (lf 131403519221931) (lf 8855193839290336739344) (lf 131403519221931) (lf 131403519221931)) (node (lf 936861435992506508) (lf 8855364989270316662824) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175194347) (lf 950352989795991572) (lf 16175194347) (lf 16175194347))) (node (node (lf 101715631349911) (lf 954852741804097566) (lf 7010555475006696325162) (lf 101715631349911)) (node (lf 92487031301390908245950482) (lf 711652308303462424) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 132505178546321) (lf 95661807009838) (lf 132505178546321) (lf 132505178546321)) (node (lf 2039929) (lf 936836692550746120) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1597573) (lf 8121098305) (lf 792708308456046600) (lf 1597573)) (node (lf 10671579283) (lf 1080956280485314600) (lf 1044928579286925354) (lf 10671579283)) (node (lf 34638307680295) (lf 819738698689380376) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368581) (lf 1008901980485582894) (lf 14564368581) (lf 14564368581))) (node (node (lf 110511187370119) (lf 3326251) (lf 7231916387398939181068) (lf 110511187370119)) (node (lf 88859811120685952352403462) (lf 136352529055796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564735) (lf 9150593950447406153752) (lf 1564735) (lf 1564735)) (node (lf 6510321745) (lf 1080963973643763766) (lf 6510321745) (lf 6510321745))) (node (node (lf 113809185431691) (lf 3359063) (lf 765693307761541140) (lf 113809185431691)) (node (lf 90068884478223274941366282) (lf 1008922877850550356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135754527527676485861384) (lf 7822338308443889827870) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500509225) (lf 8855355999663247949896) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 46732801122309) (lf 1008895936393117712) (lf 6272640672762163413028) (lf 46732801122309)) (node (lf 1450033) (lf 79168729939984) (lf 1450033) (lf 1450033)) (node (lf 936862535504150670) (lf 113254932578348) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129856913457) (lf 950373881725190182) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1409392645) (lf 3227913) (lf 6567680478356856487948) (lf 1409392645)) (node (lf 10551960982613777399822) (lf 112155286667299) (lf 7231952437086679138354) (lf 10551960982613777399822)) (node (lf 105015642841255) (lf 819738698689445912) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023635) (lf 100059450884148) (lf 2023635) (lf 2023635))) (node (node (lf 7379454317793767399556) (lf 3506485) (lf 8781695091172493295628) (lf 7379454317793767399556)) (node (lf 57727649128487) (lf 112163272884282) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738356228145) (lf 1080950779504066590) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892581) (lf 112155286831162) (lf 1892581) (lf 1892581))) (node (node (lf 7600842271574581174406) (lf 3178857) (lf 747687708834709540) (lf 7600842271574581174406)) (node (lf 59926403915789) (lf 684626311150501904) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560226109437932765320) (lf 92363272060968) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108474212521) (lf 8855392031758801862734) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 3691175955) (lf 89620398735384) (lf 8560081973902582349860) (lf 3691175955)) (node (lf 62125695672337) (lf 918813493921529872) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843418185) (lf 136347495383084) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124760752) (lf 950367285460631602) (lf 132507124760752) (lf 132507124760752)))) (node (node (node (lf 1105927) (lf 3522833) (lf 882793497290637324) (lf 1105927)) (node (lf 10805780625) (lf 95668450787374) (lf 1071957873766793272) (lf 10805780625)) (node (lf 35737953558569) (lf 83567179153432) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120901657) (lf 123151745286196) (lf 8120901657) (lf 8120901657))) (node (node (lf 42332338626571) (lf 3473729) (lf 7010510423617259749390) (lf 42332338626571)) (node (lf 128104447402149) (lf 113262784528448) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681115941660810297348) (lf 927828389891833886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 1117004865827602490) (lf 1876069) (lf 1876069))) (node (node (lf 97316511015053) (lf 3482023) (lf 91270203408422) (lf 97316511015053)) (node (lf 34637770743823) (lf 6715326490739862650896) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535388872717) (lf 819747495453573160) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 950352989259120652) (lf 16040943787) (lf 16040943787))) (node (node (lf 31337759285257) (lf 878297595452440606) (lf 6567833615037838524454) (lf 31337759285257)) (node (lf 131953275027600) (lf 8855364976076177129488) (lf 131953275027600) (lf 131953275027600)) (node (lf 114912858284177) (lf 1117004865827602476) (lf 114912858284177) (lf 114912858284177)) (node (lf 8121147447) (lf 7674476113383164837896) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 40133852209159) (lf 3522847) (lf 6567788564747913576460) (lf 40133852209159)) (node (lf 88255274414894044227608610) (lf 10939220020) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 94300641405253634983526424) (lf 7600959361861928157208) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 680011) (lf 1080977167783411764) (lf 680011) (lf 680011))) (node (node (lf 43431850270731) (lf 3375437) (lf 801728704534691860) (lf 43431850270731)) (node (lf 6789194545579406164104) (lf 927853686511222860) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13893181639) (lf 1008893184392511518) (lf 13893181639) (lf 13893181639)) (node (lf 7047274567) (lf 1117002666804314176) (lf 7047274567) (lf 7047274567))) (node (node (lf 7674638256168252850312) (lf 734173610343907344) (lf 828760198708920370) (lf 7674638256168252850312)) (node (lf 105015240155279) (lf 79168729874448) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695823) (lf 9150666016837537234984) (lf 1695823) (lf 1695823)) (node (lf 132507192058031) (lf 1044951121959649300) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 119309428007061) (lf 1080953531370700830) (lf 792727000153718826) (lf 119309428007061)) (node (lf 133053122240674) (lf 7822131139562495524888) (lf 133053122240674) (lf 133053122240674)) (node (lf 8855378520966094717072) (lf 1080959575597154350) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16712130793) (lf 6272631650169745866760) (lf 16712130793) (lf 16712130793))))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 7674674271766769500168) (lf 1597575)) (node (lf 10403094669) (lf 10939170860) (lf 8560090987698906873904) (lf 10403094669)) (node (lf 93696104730989123407855654) (lf 918817891967926296) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 729159) (lf 8265042160611307880494) (lf 729159) (lf 729159))) (node (node (lf 92919001325701) (lf 3457327) (lf 7010564465713276665868) (lf 92919001325701)) (node (lf 100617059360903) (lf 107214598045750) (lf 100617059360903) (lf 100617059360903)) (node (lf 35738356211759) (lf 8264898036627138740254) (lf 35738356211759) (lf 35738356211759)) (node (lf 123709555343520) (lf 8855337975369133785142) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 96217938927759) (lf 3539287) (lf 7231916391796985692180) (lf 96217938927759)) (node (lf 1053937981793255562) (lf 1117009266760155220) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 114912455614601) (lf 7822347315643144585246) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751456828358694338600) (lf 8855392028460266979400) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10182981059645284720644) (lf 1116999919636250640) (lf 8560036937906308562980) (lf 10182981059645284720644)) (node (lf 62125695688749) (lf 927820693310439440) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 100059450884140) (lf 1712209) (lf 1712209)) (node (lf 62129722695729) (lf 950367284923760682) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 4630683653) (lf 3195149) (lf 6124985642184786214924) (lf 4630683653)) (node (lf 105014166282383) (lf 116559171977260) (lf 8781478939281100046386) (lf 105014166282383)) (node (lf 135802505322663) (lf 918817891967991832) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023575) (lf 1116992771199516724) (lf 2023575) (lf 2023575))) (node (node (lf 2885804043) (lf 3473719) (lf 7674512145478718750734) (lf 2885804043)) (node (lf 26940786647049) (lf 116561319460922) (lf 26940786647049) (lf 26940786647049)) (node (lf 1441187619047669808) (lf 783713200473751582) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876131) (lf 131948912050234) (lf 1876131) (lf 1876131))) (node (node (lf 26939175854093) (lf 3342697) (lf 828752502127525924) (lf 26939175854093)) (node (lf 1433647) (lf 684626312090026000) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 954855485616783400) (lf 1663051) (lf 1663051)) (node (lf 136904835670185) (lf 9150666037728258162766) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10268893331) (lf 918841536568459288) (lf 7674647265562168016932) (lf 10268893331)) (node (lf 62126769446929) (lf 1116971880478621712) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843418129) (lf 116553870213164) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023667) (lf 950367285863284792) (lf 2023667) (lf 2023667)))) (node (node (node (lf 9597689991) (lf 3277077) (lf 6125057699778824273932) (lf 9597689991)) (node (lf 1008894837821472912) (lf 95668450885678) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 66524279136297) (lf 954846689523875864) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564368537) (lf 927851479636181044) (lf 14564368537) (lf 14564368537))) (node (node (lf 9887797105876965343236) (lf 3178821) (lf 8560054940210190172174) (lf 9887797105876965343236)) (node (lf 128105521160359) (lf 123158389325888) (lf 128105521160359) (lf 128105521160359)) (node (lf 117111478853765) (lf 1116979577059967006) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 1117005965339246650) (lf 7315693637) (lf 7315693637))) (node (node (lf 97317584773263) (lf 3424633) (lf 882798996190953514) (lf 97317584773263)) (node (lf 61026049777679) (lf 7600770206279531741200) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 92363272175656) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429734148749317144652) (lf 950367282910494732) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10330573028832560988180) (lf 107212987383838) (lf 792724801130463270) (lf 10330573028832560988180)) (node (lf 32439284441139) (lf 9150539902853831098384) (lf 32439284441139) (lf 32439284441139)) (node (lf 123709085556937) (lf 1117005965339246636) (lf 123709085556937) (lf 123709085556937)) (node (lf 2040055) (lf 720657313366704136) (lf 2040055) (lf 2040055)))) (node (node (node (lf 40134926016521) (lf 3260709) (lf 747674511205515276) (lf 40134926016521)) (node (lf 125905424130181) (lf 112161125400628) (lf 125905424130181) (lf 125905424130181)) (node (lf 136901614182553) (lf 7600977376260437671960) (lf 136901614182553) (lf 136901614182553)) (node (lf 1007643) (lf 1117009263874179124) (lf 1007643) (lf 1007643))) (node (node (lf 43432789811215) (lf 3359055) (lf 1071944682177413140) (lf 43432789811215)) (node (lf 8560118009301034123400) (lf 1080976073842098252) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8486430125394151096454) (lf 918821190502973470) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577798375) (lf 1080976068271767616) (lf 16577798375) (lf 16577798375))) (node (node (lf 3422724115) (lf 107212047810576) (lf 97867273175090) (lf 3422724115)) (node (lf 96218744414351) (lf 954842291477250064) (lf 96218744414351) (lf 96218744414351)) (node (lf 100948774286038799349235726) (lf 900815587817930796) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943823) (lf 90170691674148) (lf 16040943823) (lf 16040943823))) (node (node (lf 7969714099905612644488) (lf 92369915838504) (lf 7674647268860702900266) (lf 7969714099905612644488)) (node (lf 31339638579237) (lf 756688303235072024) (lf 31339638579237) (lf 31339638579237)) (node (lf 696403) (lf 8264961095818015064110) (lf 696403) (lf 696403)) (node (lf 16711884985) (lf 738665112927502344) (lf 16711884985) (lf 16711884985)))))) (node (node (node (node (node (lf 90119) (lf 16577847487) (lf 6494019600652427411464) (lf 90119)) (node (lf 1269787) (lf 92369915953192) (lf 8560118005998136262698) (lf 1269787)) (node (lf 1387139475112869908) (lf 7527028270378879615000) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1990867) (lf 1008901980485533742) (lf 1990867) (lf 1990867))) (node (node (lf 79791760605869319544422404) (lf 3227943) (lf 7231889365801174908940) (lf 79791760605869319544422404)) (node (lf 1368103) (lf 123151745187875) (lf 1368103) (lf 1368103)) (node (lf 1116994424628641944) (lf 8265069170114444247064) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 6510321749) (lf 1008906378532044854) (lf 6510321749) (lf 6510321749))) (node (node (lf 25840603750407) (lf 3539279) (lf 738671709997269012) (lf 25840603750407)) (node (lf 58827026571307) (lf 1008919577168183374) (lf 58827026571307) (lf 58827026571307)) (node (lf 57729796874309) (lf 7527172388865490616350) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 1117005965339246656) (lf 16577781927) (lf 16577781927))) (node (node (lf 7748434236364146507923) (lf 900827137522073616) (lf 104464342941758) (lf 7748434236364146507923)) (node (lf 105015105872015) (lf 6715398548333900709904) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300559) (lf 1080959575597105196) (lf 114912858300559) (lf 114912858300559)) (node (lf 8855513644349823500462) (lf 116010826072120) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 1597587) (lf 3293443) (lf 8560172030501967134728) (lf 1597587)) (node (lf 1319053) (lf 13086703660) (lf 8560118009296671146032) (lf 1319053)) (node (lf 101717107957911) (lf 1116976278525018136) (lf 101717107957911) (lf 101717107957911)) (node (lf 974871) (lf 9150512897748741242926) (lf 974871) (lf 974871))) (node (node (lf 110512261177481) (lf 3309873) (lf 8560117989505461846028) (lf 110512261177481)) (node (lf 8486322024707295297670) (lf 1080963977066709046) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 34638576082975) (lf 86865311268894) (lf 34638576082975) (lf 34638576082975)) (node (lf 876645) (lf 8265096208204882935862) (lf 876645) (lf 876645))) (node (node (lf 96217938911367) (lf 3473761) (lf 7674647256766074994708) (lf 96217938911367)) (node (lf 59926672416811) (lf 1080987068958376032) (lf 59926672416811) (lf 59926672416811)) (node (lf 119310502109321) (lf 9150539910550412492830) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835915977) (lf 7822347340931912024140) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 117108257235077) (lf 783715955561054232) (lf 7010528450110397169700) (lf 117108257235077)) (node (lf 62126769446959) (lf 819734301314039824) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750412361) (lf 1116992771199516716) (lf 53331750412361) (lf 53331750412361)) (node (lf 111225344864161882050265136) (lf 950360688256548912) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 13221568645) (lf 3293455) (lf 666609717912698892) (lf 13221568645)) (node (lf 855771900802154638) (lf 123158389325868) (lf 8781695112063214223410) (lf 855771900802154638)) (node (lf 9076653869361651826838) (lf 819738699360550936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901717) (lf 123151745237044) (lf 8120901717) (lf 8120901717))) (node (node (lf 11476787339) (lf 3391803) (lf 828750301896310798) (lf 11476787339)) (node (lf 31339370061833) (lf 136350381572154) (lf 31339370061833) (lf 31339370061833)) (node (lf 1663171) (lf 8855220868584682405918) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1008916274136809530) (lf 1990891) (lf 1990891))) (node (node (lf 44531361882121) (lf 3342701) (lf 90170691780644) (lf 44531361882121)) (node (lf 61026184060967) (lf 7822104113566684741648) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772278987) (lf 8264925063722461151272) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579047833768) (lf 950340894362599432) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12282159251) (lf 1008913529116033048) (lf 882795694166409252) (lf 12282159251)) (node (lf 97318524493969) (lf 1008885487811166224) (lf 97318524493969) (lf 97318524493969)) (node (lf 101553901283135817486237712) (lf 927851479636181036) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2040037) (lf 116011630952516) (lf 2040037) (lf 2040037)))) (node (node (node (lf 11208351879) (lf 3490073) (lf 7010501415318493364236) (lf 11208351879)) (node (lf 417827) (lf 954858789453594670) (lf 417827) (lf 417827)) (node (lf 31339638497305) (lf 918817891968090136) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564270233) (lf 927853678659469364) (lf 14564270233) (lf 14564270233))) (node (node (lf 9731940485) (lf 3342661) (lf 8560145012202737745934) (lf 9731940485)) (node (lf 101716168319113) (lf 918844288233209928) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412670170696942895236) (lf 7822239229252087496734) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 1117015860944044090) (lf 15638241445) (lf 15638241445))) (node (node (lf 97317584773257) (lf 3187075) (lf 801737501433020464) (lf 97317584773257)) (node (lf 97318524510375) (lf 6420223621556246741008) (lf 97318524510375) (lf 97318524510375)) (node (lf 112713566560397) (lf 1116985074618204200) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503521126143666995278) (lf 950360685974847502) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 84122774184073) (lf 918841536971112478) (lf 828753598149492774) (lf 84122774184073)) (node (lf 63225610002451) (lf 6420178589958019465240) (lf 63225610002451) (lf 63225610002451)) (node (lf 132505178579089) (lf 1117015860944044076) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023655) (lf 792721504474628104) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 1138821) (lf 16510730430) (lf 6789194527430081380360) (lf 1138821)) (node (lf 1302683) (lf 918841537642201128) (lf 882798992701292586) (lf 1302683)) (node (lf 65424767508531) (lf 8855193843688383250456) (lf 65424767508531) (lf 65424767508531)) (node (lf 102762089264516544363790356) (lf 918829986595995694) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 92918464454791) (lf 3195179) (lf 6567833600744187363340) (lf 92918464454791)) (node (lf 88859811120685952419553314) (lf 131952334995508) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 11585104751532957909034) (lf 8855392002071987912728) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 778319) (lf 918834384642506806) (lf 778319) (lf 778319))) (node (node (lf 81605370723237347941498886) (lf 3473749) (lf 6567806583544469602324) (lf 81605370723237347941498886)) (node (lf 58827831894059) (lf 1117005968225271886) (lf 58827831894059) (lf 58827831894059)) (node (lf 99135754527527676485877828) (lf 8855337962174994251806) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642313) (lf 1117015860944044096) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 46732801122323) (lf 954852740864573456) (lf 1044949473497514064) (lf 46732801122323)) (node (lf 8781442908838841073806) (lf 8855220860888101011472) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405532717199) (lf 4295393324) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946257) (lf 116009483468836) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 5460875833932270125068) (lf 1409359877)) (node (lf 34636696838159) (lf 13086752812) (lf 8560226095687728234544) (lf 34636696838159)) (node (lf 135802505339063) (lf 8264925054926368129048) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023641) (lf 8855446057362144362542) (lf 2023641) (lf 2023641))) (node (node (lf 7379454313395251101828) (lf 3375413) (lf 882782500026875916) (lf 7379454313395251101828)) (node (lf 22542605918217) (lf 10939269178) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819292319) (lf 927828389891768350) (lf 12819292319) (lf 12819292319)) (node (lf 942187) (lf 9150593966940080570422) (lf 942187) (lf 942187))) (node (node (lf 7600770206283894702214) (lf 3162467) (lf 1044916484659019796) (lf 7600770206283894702214)) (node (lf 26941055082509) (lf 1117024662070427760) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906121) (lf 92362466754600) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789388457) (lf 8855446073854818779212) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2080579607) (lf 878301993096364056) (lf 6567833613938326896676) (lf 2080579607)) (node (lf 62125695672361) (lf 9150404794865009737744) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750412305) (lf 116553870164012) (lf 53331750412305) (lf 53331750412305)) (node (lf 132506789224625) (lf 116010288775216) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 13221666949) (lf 3440913) (lf 792721504743063564) (lf 13221666949)) (node (lf 15100813471) (lf 136350381572140) (lf 936849884811231288) (lf 15100813471)) (node (lf 31339772813353) (lf 8264961083723387158552) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288921) (lf 112155286831156) (lf 6510288921) (lf 6510288921))) (node (node (lf 7453250302387237781643) (lf 3375425) (lf 6272631653468280750094) (lf 7453250302387237781643)) (node (lf 97318121824421) (lf 112161125400640) (lf 97318121824421) (lf 97318121824421)) (node (lf 46734143692805) (lf 86865713987614) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990819) (lf 954875276826345530) (lf 1990819) (lf 1990819))) (node (node (lf 10035389090457605750792) (lf 3285391) (lf 801732003874881574) (lf 10035389090457605750792)) (node (lf 34637770743847) (lf 711647908914774032) (lf 34637770743847) (lf 34637770743847)) (node (lf 1679437) (lf 1008898681950601256) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 950373879711924232) (lf 7315742763) (lf 7315742763))) (node (node (lf 6715326495144419672198) (lf 89620801224734) (lf 6567806593440074252326) (lf 6715326495144419672198)) (node (lf 97318457376912) (lf 7822338300747308433424) (lf 97318457376912) (lf 97318457376912)) (node (lf 114912858316945) (lf 1117002666804314156) (lf 114912858316945) (lf 114912858316945)) (node (lf 136355684057300) (lf 6272523563778688778248) (lf 136355684057300) (lf 136355684057300)))) (node (node (node (lf 7305658333200028598407) (lf 3440927) (lf 738667311950757900) (lf 7305658333200028598407)) (node (lf 1466531) (lf 1116988376039227438) (lf 1466531) (lf 1466531)) (node (lf 66524816023593) (lf 1080947480969347096) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007709) (lf 1117004865827602484) (lf 1007709) (lf 1007709))) (node (node (lf 1171471) (lf 3424585) (lf 747685509006147604) (lf 1171471)) (node (lf 128105521225897) (lf 1080973874818842696) (lf 128105521225897) (lf 128105521225897)) (node (lf 6912860231) (lf 900806791725006878) (lf 6912860231) (lf 6912860231)) (node (lf 1892455) (lf 954873077803057216) (lf 1892455) (lf 1892455))) (node (node (lf 7674566190327676371080) (lf 10939293748) (lf 936845490254381104) (lf 7674566190327676371080)) (node (lf 105015240155303) (lf 783705503087034384) (lf 105015240155303) (lf 105015240155303)) (node (lf 114362968260748) (lf 8265096200508301541416) (lf 114362968260748) (lf 114362968260748)) (node (lf 132507192090831) (lf 950356288330924052) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 101715094462601) (lf 954870333990141982) (lf 7231916403891613597738) (lf 101715094462601)) (node (lf 92487031319406406267060242) (lf 7379409281792660979736) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 132506252353681) (lf 918829986595897390) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147497) (lf 1044923083607834632) (lf 8121147497) (lf 8121147497))))) (node (node (node (node (lf 1138823) (lf 8120967233) (lf 8781442887394336833544) (lf 1138823)) (node (lf 10671579275) (lf 1116985077504344104) (lf 6789203556619568693296) (lf 10671579275)) (node (lf 30239992635415) (lf 83566776385560) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295802005) (lf 1080959575597252654) (lf 14295802005) (lf 14295802005))) (node (node (lf 110512261111943) (lf 3391789) (lf 8560081960708442816524) (lf 110512261111943)) (node (lf 100617059377319) (lf 100066497347638) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738356244535) (lf 9150666008041444212760) (lf 35738356244535) (lf 35738356244535)) (node (lf 12986944728738600517712) (lf 1116992771199598646) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 87420906365063) (lf 3424599) (lf 6567833605142233874452) (lf 87420906365063)) (node (lf 90068884532267569981440010) (lf 1080980469741125716) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128106595147973) (lf 8265060166213724373022) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487820872) (lf 7822347338732888768584) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 10182836929063844724740) (lf 1008913528579162128) (lf 6494001601647080685604) (lf 10182836929063844724740)) (node (lf 26941189365801) (lf 79169132593168) (lf 26941189365801) (lf 26941189365801)) (node (lf 1071971074416656526) (lf 123151745187884) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7584210993) (lf 950356289807319082) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 2483134469) (lf 3293449) (lf 7674485122781442850828) (lf 2483134469)) (node (lf 10551960982613777367054) (lf 112161125400620) (lf 7674674294856513683506) (lf 10551960982613777367054)) (node (lf 105015642841239) (lf 83566776451096) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728663) (lf 100059853537332) (lf 1728663) (lf 1728663))) (node (node (lf 1138699) (lf 3359031) (lf 720657313769357326) (lf 1138699)) (node (lf 31338833174537) (lf 113260637044794) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362592313) (lf 1116979577059901470) (lf 4362592313) (lf 4362592313)) (node (lf 1925349) (lf 113254932676666) (lf 1925349) (lf 1925349))) (node (node (lf 7600842271574514024582) (lf 3211625) (lf 765702107344224292) (lf 7600842271574514024582)) (node (lf 11068262641749675245580) (lf 6420151563962208682000) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8560262138234951729288) (lf 900812289283031080) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803273) (lf 9150539936938691559502) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2080563207) (lf 107212584779800) (lf 792723701618835492) (lf 2080563207)) (node (lf 35737416572945) (lf 954842291477364752) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535388905489) (lf 109955995140140) (lf 44535388905489) (lf 44535388905489)) (node (lf 1085498367650955440) (lf 950373882530496562) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1006706695) (lf 3358995) (lf 936836692819181580) (lf 1006706695)) (node (lf 15100813465) (lf 819750800632234030) (lf 15100813465) (lf 15100813465)) (node (lf 35737953558553) (lf 900803493190123544) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272277) (lf 131948912050228) (lf 15101272277) (lf 15101272277))) (node (node (lf 42332338626565) (lf 3506497) (lf 6494019603950962294798) (lf 42332338626565)) (node (lf 101716705222823) (lf 116559171977280) (lf 101716705222823) (lf 101716705222823)) (node (lf 117111747322053) (lf 954849988058710046) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 954876376337989690) (lf 7315726437) (lf 7315726437))) (node (node (lf 114908697059469) (lf 3252619) (lf 792727003643379754) (lf 114908697059469)) (node (lf 61026049810447) (lf 711647910256951312) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928820162573) (lf 8264961092519480180776) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 950356287794053132) (lf 15772246187) (lf 15772246187))) (node (node (lf 48932092846089) (lf 89620801290270) (lf 6789194543922755797030) (lf 48932092846089)) (node (lf 1080961229026295952) (lf 9150512881256066826256) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132506252353743) (lf 954876376337989676) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986896951) (lf 630578721870413832) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 13745036271621) (lf 3178789) (lf 6789149493632830849036) (lf 13745036271621)) (node (lf 88255274378863047984037892) (lf 13086703668) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 101717107875993) (lf 7822320290746845429784) (lf 101717107875993) (lf 101717107875993)) (node (lf 1007699) (lf 1117005965339246644) (lf 1007699) (lf 1007699))) (node (node (lf 17043571204103) (lf 3391821) (lf 828750302298963988) (lf 17043571204103)) (node (lf 8560118009301034123428) (lf 954875282128011340) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15503794375) (lf 1080950779504181278) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 927853678659469376) (lf 7047274535) (lf 7047274535))) (node (node (lf 7674638256168252833928) (lf 878288798419763216) (lf 882803394237464626) (lf 7674638256168252833928)) (node (lf 131404458762415) (lf 79169132527632) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535523106831) (lf 95661001654316) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194319) (lf 116008409726996) (lf 16175194319) (lf 16175194319))) (node (node (lf 101715631349897) (lf 1080971123556745246) (lf 8781442906086034505770) (lf 101715631349897)) (node (lf 1089971177395601554) (lf 8264852997332330070040) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8855446076609906966672) (lf 1116988373152989230) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16712130745) (lf 6493992579054663139336) (lf 16712130745) (lf 16712130745))))) (node (node (node (node (lf 1204363) (lf 3195139) (lf 8560117987306438590472) (lf 1204363)) (node (lf 1269909) (lf 13086654508) (lf 801737497943359536) (lf 1269909)) (node (lf 93696104730989123407855638) (lf 927825091356885016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974937) (lf 7822338317239982850094) (lf 974937) (lf 974937))) (node (node (lf 110511187370117) (lf 3506479) (lf 801717706734059532) (lf 110511187370117)) (node (lf 6715398561535624495238) (lf 927841589735833654) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 35738356211743) (lf 9150341752166807830558) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101264032) (lf 7822338321638029361206) (lf 15101264032) (lf 15101264032))) (node (node (lf 113810124972175) (lf 3318163) (lf 7674638249566820237332) (lf 113810124972175)) (node (lf 128654337392778) (lf 1117009268907638868) (lf 128654337392778) (lf 128654337392778)) (node (lf 128106595147913) (lf 8265069173412979130398) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487591464) (lf 9150539933640156676168) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10268876947) (lf 734173610880778264) (lf 747687705345048612) (lf 10268876947)) (node (lf 35737416622121) (lf 954842291477315600) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535523156041) (lf 100059853537324) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584194641) (lf 1044951123436044330) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 4630814725) (lf 3244301) (lf 6272559594774731063308) (lf 4630814725)) (node (lf 105014032031887) (lf 116561319460908) (lf 7231979458684443410482) (lf 105014032031887)) (node (lf 7010591510958326464662) (lf 927825091356950552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108004269683425430) (lf 4295442484) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 9597722763) (lf 3506487) (lf 738678309348737038) (lf 9597722763)) (node (lf 57727649128485) (lf 123156241842234) (lf 57727649128485) (lf 57727649128485)) (node (lf 565315) (lf 783713200876404766) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 136347495432250) (lf 1925351) (lf 1925351))) (node (node (lf 44531361898509) (lf 3178861) (lf 855774099891798052) (lf 44531361898509)) (node (lf 26941189349415) (lf 684626312492679184) (lf 26941189349415) (lf 26941189349415)) (node (lf 5302231115) (lf 1008898681950535720) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579048063176) (lf 8855446078252865290324) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10671562903) (lf 927831143637172248) (lf 801730900873592868) (lf 10671562903)) (node (lf 91880723694654925561987088) (lf 900799095143661584) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 62128917192777) (lf 123151745286188) (lf 62128917192777) (lf 62128917192777)) (node (lf 1990835) (lf 936849883133509688) (lf 1990835) (lf 1990835)))) (node (node (node (lf 10134560903) (lf 3375385) (lf 6272631652368769122316) (lf 10134560903)) (node (lf 1335331) (lf 107214061174830) (lf 1335331) (lf 1335331)) (node (lf 66524279136281) (lf 1008889885857628184) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101272265) (lf 954873077803057204) (lf 15101272265) (lf 15101272265))) (node (node (lf 9887797121270128132100) (lf 3195205) (lf 6789194530728616263694) (lf 9887797121270128132100)) (node (lf 128104447402121) (lf 131952334995520) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111747289221) (lf 819741997492781086) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 1008922871206674490) (lf 7315693605) (lf 7315693605))) (node (node (lf 97316510998665) (lf 3449251) (lf 936842191719497770) (lf 97316510998665)) (node (lf 91276186993368266130636814) (lf 7822131135164449013776) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939109294114947084) (lf 1080956277062320168) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429734148749317144620) (lf 950373879980359692) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 84628054252196339615170568) (lf 89620801388574) (lf 6789203551122010554406) (lf 84628054252196339615170568)) (node (lf 30240126951443) (lf 8855446040869469945872) (lf 30240126951443) (lf 30240126951443)) (node (lf 132505178579145) (lf 1008922871206674476) (lf 132505178579145) (lf 132505178579145)) (node (lf 16712130791) (lf 7674512142180183867400) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 40134926082057) (lf 3309861) (lf 6494019602851450667020) (lf 40134926082057)) (node (lf 92370051022980) (lf 113260637044788) (lf 92370051022980) (lf 92370051022980)) (node (lf 101717040758936) (lf 7822338305145354944536) (lf 101717040758936) (lf 101717040758936)) (node (lf 1728715) (lf 1080987063388209204) (lf 1728715) (lf 1728715))) (node (node (lf 43433863553039) (lf 3408207) (lf 6272631656766815633428) (lf 43433863553039)) (node (lf 8560118009301034107016) (lf 1117004868713644108) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1646665) (lf 927828389891932190) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 1117004865827602496) (lf 15638257863) (lf 15638257863))) (node (node (lf 82814444134824463330082835) (lf 819744752043212816) (lf 855785095008075832) (lf 82814444134824463330082835)) (node (lf 131403384971431) (lf 1008885487811002384) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929465358) (lf 918829986595848236) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943791) (lf 116009618112550) (lf 16040943791) (lf 16040943791))) (node (node (lf 7969822190145161576596) (lf 107213658357800) (lf 801734199408476202) (lf 7969822190145161576596)) (node (lf 31339638579221) (lf 756688303771942936) (lf 31339638579221) (lf 31339638579221)) (node (lf 942163) (lf 8855256906177794457646) (lf 942163) (lf 942163)) (node (lf 136904835801273) (lf 6494001586253917896712) (lf 136904835801273) (lf 136904835801273)))))))
set_option maxRecDepth 524288 in
private def p34258 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cd42048423084a408c8019337062640a436d86f7056209dc43b896711060a4c147805b067a0d3c1ad8fdb258a402a189d3350852109c189826f1e9e0bbc3df92cd0ff61b8c0c087cf091219749968618a66f09f499b8ff8a68f159c342534384fa3fe4137934320164d161949302a68709f47fc8f4f25a24cfc9a0cfd5066a40aa99fc2210d094cf627c80288627404413e8ff906260aac80182a9084a09bc15f90290e020a94035806d00323d3c1fb86b90f8218fc3ff84850cce1d12997d32f054d0fee13786bf0d8e0a9c00c83faa677126c24b8cca86270c4c2129334868f005c00f82a70d820fea189d01104de400c189833d068d0c4e808827d1ff20984189896710ee4cec992933704ed4cee13e8ff926730cc48155337807600dc9748fde8627400c808831326694cc6815902d24b64c2e3a6875ea61302e409e80da86272234441826f04fa3fe4130840926620a3435586f9000e016c8168fdb06260c54985900a862709bc13e8ff9065e0c8c7ea900b01864c22188c88d11060c4c18886ab000e0a4299ac26f0f7e0fd2999c27d1ff20c8c18f900aa66309f47fc82610812109480182ab051d4cbe00c83f2a65b145c31f86ff0e894cae32c863ea6531fec80e53278dc61d0a992c27d1ff24c8e36f902aa63b4c74812532180da0a9298fc7090c7d4c7613e8ff908023f7c98dc04f253d4c664ab8938a62f1e941e0531584ca220c4468291000e0c52989c3c10f4240aa988d02d071a3f6a987c7512059206e40d800aa60b0cf4208805b20464c14148530d903e002a985c0c726130e14940530784c60cf41478291082a016c81183811fb54c1637c83832059104619e826308220a3c14686f900b640b41c28fdaa6073f54980c2271fd9496613492589153259c454486983c220be4178868a58f4b1c24452ff80d218fa274c4c309d14bf6036863e84ff09a4024827ea5f7019c151483b92d2228a140c269050120a627f84e6903b20a44a3428592ce220a13ed2cb050a22ac80c92e50092014413e804d1fbe40947ea902b0ae6156440e4825904a221a142c269050a20ea963c1f11fd90d2e26280690b221c0c27e434986960d2496352f78e9e0c4a964c4c70d094b060e68446850b01247ea828520220ccc81548ab84d24b02142c26925b640749738fdf25920a12410c969111d0a161428359859e4b2a142d2e71fbe4b6c80e82692006098c37592f720461044140828505520b9400780110092014481486f725f60d641478885104222ac97e92cd20314bf60be83e886b30d3c1ac900aa5f740947ea92cd2032122c805831f06321d541e4902b0ae640b42ac878b1cd90d6619e835b06b24b1a97cc26905094bde81586eb04d20a14007804900a23f5481285730ab2364c19692d920154bd66bd83c91a694b0e13492c2a5e7130c02886ed09cd4bc619e813907a94bbe13486e705014bb64b3888ca5d725a445552e99faa088c7f652e7809a4b96134883aa5c7130c274802925c315142b752df803213e40d586670a714b7641f88e192ae238296dc2e1259709a496552d986d20c6296bc26904fd4b5613480510dda0a0a969c943146b255c43d427b8dbe00ec13d481d9b2628dc1ff8401203a3fe451a82850502404417482d1103a40a2968c757019a0c7a967c181259b1efc1fc4a35946a3f7c964901d05c24b2e3758280a5930ffc80c92c18dd61efc1fc8011050928d6026883b8dd60a1240ed2c920061c2c1ca82b51b261bdc19e8a35146e004401580491faa4b0440e900b070a4b2a40ec0bb01be2074441888d051e0c4420483dd07e6406206fc83b01bd4b2e81687950f6e374a498c82512621aca964d003146e0e546bf8347a55a0d141a392c79fb64b1681680c725014b0e1f983f500221ae414252c19faa0e547ed8171027a2de295fc26500b60d4414852bd90964aee4b6886aa57308dc09ac62910de257c48b41338266005c09a52b78f7e1f3a95ac26f256708441fc52b180b21bdc14849639dea31ec2318e6492c30334342482d982635dc0c98d82905725844b1882b105a23c443385130c4a077a957c95511e14ab68019011067e402a3a4c65f0bd61a7208bc1170a751d1e3a486b50e8d4aae1de83a518614aa61d4839b1b814a9e30186570c7d3fee15a82ab1ff54a96330869ea547172c950c5410b2914ee10782408a2f149428b863e8a6b14ec3168534a53f130c30b86e909d14a7619e80fb25294a6e3a98684a533151c34252978cce080294acbe701fe2fca949c211042600a2948c66704051c864b5890c8e3f1c84352871e8abb14fc2ae528fa2820b848b6528da0920b8482742fb84d209ac17d4905905a2412945c65f0ba21a6a944c4f50a8217242ca528789ea1662942c5dd0d354a0e2a0856a9fd33fac7f1840d1fd14a063aa8320a4ff078493ec86b12da217a102c47b0cd2080a0fdc2050c6207ea93dc0cb063d49e63a7875ea4ef1bc43a8876aa4eb0e2c15352738dc61cfa938c44d092e49be1ee841ea4db18e4317926b815214da934c3dd080d499e54a8a930da5499624f925ca4c7069412a866b83fa07fc05184808c3717f430d866b0c2149861078242a4bf498492f8e9708a23962930cc7118a61134622525f88c6115c71e525d837208ca92dd02d20561e4480840c1818203143425259809a0a1292bc26104ed) (ReplayFast.packedGroup 6 0x1d2c36f833104ea21ec4ab89430ebd09d618a8003204602dc80c848b20160d1c35f86b7000e0dfc1a0901104fa3fe415f90290576407415487fb04e90d0618a901104fa3fe481583310dbe098413b803b2691001e0019023016e4064245900b062a404419e827d1ff20984801841505560d047ed8385205a1be4147888312ce24fc43b83491faa0d1c815874b0dbe0cc4003434984fa3fe41558261065e00dc2084341862a404413e8ff920060aac05b90190006408c20a848b20160cf413080ef00b60e441468755110622144b3896910ee207c1a092ed07c60d1c7ea8037017209dc354800a868f09b4061831e868309b413e8ff9065e4ccc0618fd4862b0c543558347205a0d0481543478e9a40aa18ac003204602dc80c8315068e102420a840b200640741b982d7205a1bc41889028868f1bbc0019023067a02dc80c827d1ff209841a3902d06da0dcc1bc900b20063f6c24586f700b602f481483170dc61eac4488957110e0a3415482ad26521d021a3c6ad0006408c19e80b7203209f47fc82610df21bc4801902906ce0dc416d900b1fb6122c05e83171122255c45683ef07d605f41fe8fdf203a1fec9634315a0560d0418a902c8683000c811833d016e406413e8ff904c20db41b983792016400c7ed8347082a016c448882505290c56815800320460cf405b901904fa3fe4130834112d2223c1a3900b06d60d9c7ed900300b6105414a888712ae253418a434784c2122c19592f6868340ac19e894b062b1e343b442ff8f261da2001c27d1ff2000c805934505fd000e001827d1ff20da41bd90110556400a17fc00304fa3fe413082ff12ae224498790110556400c1c4838726a90bfe00182a9067a09f47fc8261110e0bfc1b7837506ee400c7ed902d055a0ac402d86f9203a40a414a840906231fec24042ffa64a000c13e8ff904c24044155900307120e1c8168fdb26a622544668947266109d63da8740800709f47fc82610006400c1b7837b07120e1c808900b205a3f6c191875126a6224444a8957119a21ec4a39323000f02dc80c827d1ff24bb42008fdf04c209dc015803f204a40ac92d929f0a9e1d82001c33d016e406413e8ff904c209d4805902b0dbe1d3c19582ff08023f7c18883dd0642255c44883150006001c13b92c505190c86130887b110e09dc000828c862309f47fc832b0dbe0984188896710ee0c4e13b803725d10bfe13a900b04fa3fe497686a710ee3f6c4b3838d262a40b213ac0b7203209f47fc83690706404481686f9260e220c4b3893f10ee4ce481680b7203209f47fc826125da40ac92d86df0e9a1d8413b854f007e4c7205bc27d1ff20984189901d016e404415d935b26864c0443b8967110609d480182ff096e408c190900b07024c147ed4321896e408c17f827520064d6c9a1930110ee259c189901d04fa3fe405b901105764c54353931085ff0c4c80e827d1ff202dc80882bb04ea0bd417f92ad26b6351217fc2ff265e3f6a17fc27520064d6c9a1930110ee259c4418313203a09f47fc80b720220aec1378261068a1a9c02d900b05221be4816928101863f5425d838a84eb4d6c9a1930110ee259c44680b7062609bc13e8ff904c209d4811843506820fec1a382ff06423f6c805935326590d0613a902326b64d0c980887712ce223413e8ff904c20dec1c4838726aa402a17fc06711820bfc14f42758626407405b9011096a4d6c13e8ff9057609841a0833d0692402c1bf902b24b61b7c19883c1107609d21c5d35b0626407413e8ff9016e404415d935886930d0419e8313203a02dc80884b526b609f47fc82bb06464c0443c896911460f041df925b07163f6c09e930286830c4c80e827d1ff202dc80882bb0692402c1a084b506464d6c980887912d2228c98943498626407405b9011096a4d6c13e8ff905760d249978fdb2682030c7ea9359865e04f4980883b077d4d061378318a65f09bc0638318907720ec43c4349816e4044137834891831c0446053018626407413e8ff9016e404415d92ec816f4d6c9ab80b69187032c34240b79fbe40ac13e8ff926023f5401b88c304de098436f833504f634bc43b887b12ce255c441888d128620fc05b878907921d7c93c874b0636402a96cc0c325b14c3e1bb930f265d0d1e1378346a65f09f47fc8261067a0dd418a80bd1fb54cb68168705265d230e4618313203a09f47fc82ad0586400c9ac9028a5e3199431f4411a64609da05bc27d1ff2098405b900b0e9e02ec18a92f101b502de189901d04de104418c83d5016e4cb2461d023096f4d6c189901d04fa3fe425b8fed1b1e089c9a048c180ce0a9a352c2611182230c4b3894f110621f4147828d0d4a000413c535b8626407413e8ff908064d5c7ef535984de10d438082db06de0a829abc26f259d4c563a89314a6ab40b47ed93538ea20d5c05e8314a69f0dc438082db25f54bb613e8ff904c24d4a353c05b06a2098435382910d4a1aac13a92ed269d1a9e1308883110a259c4b48877111e09d4353934ea6a74c8c13a53518c5e20229a7c0bd06a20c5298ac3530df24c529a6c23d09654d2e03682a2882309f47fc836706d2400c81182ad08214d261148fdea5db4bb443b533784de1efc1fb48e5923e2392996c13901b54b1614288769e9f0b5c1b783d086b70b5c1524313a68609bc13e8ff904c2)) (q (ReplayFast.packedGroup 6 0x2c48f8826a6db06bc0ee53158b3a16bc2dd8dbb262a36e29b3c69126ce49746bd84951a614dae0fd936983fa070c24053678d2212a492e536589ea40b2488d2af10c9236e495891090ab236c42a5363a4b6213a9b0c6850c7e161c064806902614d7e47e857c9a8725b447e4d3f87720edc5c041e3886a02cc807807900fa306a0ecc1e30c42076269cc5df0ae534de92d88d2877f180c1df4d358e2a194403e84ed0b56144a699c8131b8134c63bc880c99330ee41cf8d869143236c4504bfd80e214e25b2c5d3250d240e4aa889c886b34fc69884351a8634d4699824f04b2095c64c8b6517fa06bc414886b10e225b44aa885f12060e2c03d8d370cbe34e29aec5410d094d6e3418570a6b314f434244418f8a1b4a21fc43f0c7a11029a5c1af0e954c3e0d281c30cba07fa698d34b17fa10d46a186551a6232640d78d3508e234cc414886b12da217c0f08d3f26b2197c69b807b261e2d929acc69f1a7d34c66989355839612bc930530f9a6a10d46a18815261d4d2e9948d3f9a6a10d46a188171a7d4d260529290a68b4a4c11553438e42256a9a0c099011a00a2088c20f0482045c088815b0d5207f2999c20b26654ce633381fea667107c24888b9118f25ac46353318bfa132c306532f92da22da996c3dd24654ca6331869ea64b1dfc6a0531d89da24564b689150c5135063f187e70da534c698e8d31086a350c69a8459102a205c6a08d3f04b2095c1278b6517fa32640d88655264634dc03d81e110be25b443590231a654c8e2f4865f0d35236646d88d8a6432554481531f81d2179c2b7531d9a6210d46a18d3508b2205440b8d411a7e1a7c350865f0cc617bc69b80b317fa121c5b2807b1fd54c5e03d81e09a731a4421a8d43102a34e46a053158eee13d4989c5410b254c463ea845324dd4c3e6a093098bde1a82983c19303b54c163808742a607048c01453018bb6166297bc5e30d354bb603d81daa5d3132c8c452c7842a00a2959c64b0b821a5a43ac8db10e94ab635b87429177257c45d529f924a496e4af88629a771f7c3ed86d29a731a6c2ce85ef0bc6175c2f48b651a7234ec69b853f01fa13b42be502d8eee164a815c1b1094a40a2446c68d04161a5c490896d035e129c446488f911e21aa814c64f0d1a082c7ed8232a04b03a42e785410ad9408e0dc8828a03b235c2088234a007072c6a24929925624a27efc2590d3d0fce0c083f29fb749f40ee4fd5835e20a26a2c24d24c134f62588d2f8ef2203a05ac4f90c7d02ce059800d016927fe38589fd889620024a5c77f0f061b4a4a3c07b0a2124e60c9861091db1f7440548a58eda1dcc36948a38cd207fa383c6430bfa06bc0c982330e0e184244ac451083d223e4b68920911b21ac11946a78cd21a9a08bc1c9022d085e10b8111048120f6231883c8e9719242fe874a910f24a4441c92b11ad21ee12b92a4907b17f432481af0326077442f886112da25ac435890d046619c430844b78cca1cdc4004435886a1f2469e4435907a12dc21a46a98346067c01444b78d0e1aa221acd2f107a17f421a896b121a220c308819317fa19a425b887a91071904321887b8d3e34fa21ac83d124610d4354d2a51a7d10d669a89fd13fe1a343218697103216746a087c30f8e1aa421a87b0907b34d42fe883d19320934125824f16ca2ff469f86490d1a1a1c697846303261844486896b10c2248c0f183e300e201ec40c859d0b5e34dc6a08d3b0cca1cdc433c4f50a7120f641e8bfd04ae12dc69f483d9a6a06bc699882910d625b442f883d032634ba41ec64903ba118c69748298d22126c1058232903f14543b0c90d0ebf25ac476475187ba12423a5c61103ba1c26486896b10c11c1e486896b10d91bbe0df81fe8d7f1bec40446a98fba1c8c369876d10111a9e0e181fe896f34d44fe89ff1032350425ac7dd101210d63b9876d082b1f0c3e386d2882324ac439440b87ba45d21fdc86b12da233a1f5c54b0d090f8e327869684ef00fc13b43c38cb218621dfc4d70c310e2e238865503c10df6042888312ce20c21a4c7090e0e18fa190c7e910150c5699b87bf004e1b4a189c26b0e124c82188c26b062210cc31f870926950c4613582a109021f7c98f42ab8d8e1b2c95941f18d961afc03082a2800709f47fc831520224ce400140079256219a001c1f1000e0c548088003204612e471f41f1816e406413e8ff907fa4074155900303e2102418982dd06210c4e05b901904fa3fe42008fdf062a40440019023067a098481482bf0db60c84452895710f60c4a190c4b9262d07c61559003016e406413e8ff907fa407419082dd0ff607c47f6432184fa3fe481586df016e40642008fdf000e0c54808826120520afc3ce832112ae21ec456893904ee00ac002803f07de409435684c30dd2185c414871a86430c54808902b20521e7413e8ff9057e000c811833d114a12e41e042ab816e40640019023082a09f47fc831520220cf425c902b05561b7c3d083210782255c45241f1816e406413e8ff9080212240f88fde84eb1b8c3a040078006408c05b90190916402c003837f06fa0c5413a901104fa3fe47ea832f1fb604f492d8037067a0d241e188a312d220f498443498006408c18a84b920210d0637285170e8909d60019023016e4064245900b000e0dfc18a901104fa3fe41a3902b24b6) (ReplayFast.packedGroup 6 0x25a443c491f92d2250247cc95511f121464aa885090af257c42b491d92be2572459c95f116523de4b588f6916325ac458489792d6225a0bfc96d02fd23164b688c4913325b444c48cd919a254248dc8cd1279239e46688e689e7247c2794847923e211a41bc91f106d21764a7885c8d67259c359481b92ce206a48cc9671291210e4b388428d6724bc359491792661aca314c9190c5123a648e862890af245c3144823923618a2279c8e909e505fe42b817e8017208c00552d18dee0a4e1318292a59b06e4119c69104654ade32786978d1a1a5a213c7bf0306109c1fb5285841e092c0df8242a4cb1a4493252818cd24e5a93dc66727351a9e23d86a687e709bc1f943c38c060f0a912c26526a5466e13592faa0331bac95b500f84de4b327fcc26d2501138626184e089cf130c273490d84da49ea0c3c609030d0a0e1348282854b09ac15242a784d60a9a18cc26d06310a8e13582a2854309ac150429f84d60a7a30cc6030c311536263854c89c7130c27144e58986139227ec4c509f90c6e136831a863f09b418f431d84da0c7213ec27d1ff102de05b901887f309bc1fc43f784de0fda1fac26f07e908160e182048d3b197c34e48fd84d64d3a478c26d25a11c4632f928487c7095407380e306b700a435481bd03f90466334870b059a0ae416282cb0a6a14e496a863b09f213dc8e091b3233608141ad4113814a0954074816f02ee0f4408981190d524f8c341929309b615b20f1c43518320f8c0f18dc30e224c8c6db871316ee23c434f86a10c6216749bd85d70bc64d7c4758dbb1b7232a44b6868f09da14fc29d88fd01de15f2478c71316ee4c8c6db807f0caa11cc1278863195221949af89550d3623c431686571a6a36f46dd886b1b7222de2db938c90d71504816471384b24c22388cc1903c6370c32a84351b821c443898b7707b201e41dd88b70cbe1a7c34d824f195206bc435471384b21d247ef86a11b6e18bc32b859d0bb2179403f88091b7a36ec6dc876309961a3c276853f0af64e1428a41e3983210d43308fdf0d3e1a6c5bb824f0b3a01e4654869103c64c8c97b85d71b6e36e46dd865309da14fc07e857d11fa25b4475884b10be144c0a782c910c5078e60c843527f210d43308fdf16ee37041dd8c1900f20f6434d869f049e32a40d7886b016636dc38990130ff6078a435c6910b3a17446dd80fd029e212c4b6886b046223be1058da8916f02cc3a3901290c7093c9f881e087c74f4445b8c19086a4fcc9fc8dbf201e306421a8b7700f224346db85c107c61f846cf81b127ed0f8e4868db70c9e1a349fa93d307c61894492895f11de218c28981d90e16200432d93e91b79243632786650e6e20043f08d9f03620784430896b1b1e243449c500f983210d45bb80791b820f641dd85c51b1e1f7423381e3244a403c332852d10014fee26480d10ab234e46dc53f39b7e10d49f993f988ce363a9f9d3ef27e54fde9e993f58d0e4e529f9cd8f0f924f3c6de86870e954fc60d78ca8a7634ec40ee53d1916e4f446df53ef835e06c465490031b3d4fb627b863ea7d7112c3a593e98326363a9f3c02927cb071429d53e381d208aa9f0c2310cf615f29efc4f50baa14e29eec53f0ab54f6e49193d992d62434306c5fd0c194f5e00c81aaa7ab06c49e9c64f0d1a078494f83e2a7a3112c60c8d8f08fe4f3c476938b1b5212546549029835e40a29e7c193272924e632787c91b7a17f43438938a00712bc80153cd808202aa9e5ca2b145e4f24404416982d202ca45bcc19116e36fa699c4eb17f922de6e188b71a654ece0d884208d7f1f9c35f48b7a76636f421a8d8f08e6193c9e58809101a1f443f484951b3e06c46d4931107ba22dc4b688af12b2217c0f08405058a1fca9e5ca2b145e4f263e687c511494ece9d98434a78f1f549c58d9ea78b0a248f153c383261d2a9d9c68708e6363c0c9874b27664f060d78d9f271632a29dfc0e7035208aa9decd331b854eee0718028a77313d431f53b78b5e36ea9dac51f0c7d4ece22d81b10e951a762ee869ca76306c46cf475f89da1574288875f11ed4ebe3b0850ea6874d0c3f953ad8bda02940fe863b0a714eae34881af04654ea640c8c24a74f06240ec53a5a4b60782441c95f11dd21ce439888309794e8e1cf901d8d1e40729d0d38b19654e7e9c2850ea73b233c25e539b837e094405281fca03b042c80e52ad896234c2460c5ab16fd22b64ab88ac874710d46cf8d7b051237041d183d1145636dc2df871323b2230431f87030b120c4c3c392ad23b523063408fad1f26230412051d99f5647649ccc3130c7d4e5e3f0847b10014e563e48dbca72325b49c8886b271e36ea9c9c4ad1af54e463bb84f50ba6202440692870b261fa4259854706ea350439687b6a71f1a449b38d9f0fd2202c24a84ad046a042c6bd53018eee202440686390fd212cc0909300a71b1c5403e84cb0a294e2e2578320a7131ddc08f9387901218e498053859a8623aa307c5fd0c1d4e0e03e8150a70323bc4af884ea03b407425e537f89da144a44ec955113a0d929becd4310954d7e2ce86912646175c2f1937b1b6e36ec6dc88eb01fa13b429f896d26bd4dee99185d71b6e34d46dd537989da36ea9bbc0fd1b754dd651f8a3d09694976348925d26e7125447653718b7216fc2d68db91b6e4dbe9448dba904f))) (q (q (ReplayFast.packedGroup 6 0x2de60c8d8f016e09f41e2840103b102861df80a1012e088c97d530b89da15f2974d3e11b7540460d681cb03c211446cf400396ee000c6bd83d5127a4042971c0ff1af54b3e264860ca2f34fa4308407580ea16748bc92cf0d41071e0e681c6a59f09648bc52c18cc21a6a8bcc0750b3a078c6df9179079a4b046dc85b3256636da960c0751b7e4b046db85a71b761674963c54101d215ba960c1e322f20f3403a859d25671cec3dc5179a2f24ef28c7c0e9204a08ac26d9292a2f336fc03a859d03c645e49718dc0a2f316fc2d68db71b76029c332873d27bd23e6265860f0ab6219647c890e899b4c446d44157896223b203ac1571b8630649fa807481c31a2c26593af0c1d01d62668c1901c201d42f58db70ca6055c8c785e51b7217bc6e085d91b76370c387886527de0772432c4ed10ca4abc28784cb22f1463e9f491799b7a056e32b869e82af01d406dc6611fbd01d607084cd183236fc8bc80db1242350c03a81ad0c4a06c40d78d9f195212bc3f4824701de047c6dd92b3102101d660c91791b7e193c07080db124a496c03a93f503b901d68bc80e1099a078c60c8a2b145e01d4038808f0136056c8c78dbf0c9e036c492925b261501d660c93ef031203842668a2b145e4ac46de80751952045c10793bf0456055c07193e6a53f07140144075983236fc070917901b624846a192bb099a078c5158a2f253e36e434480751b5222341058d7b046608c41e38495094a03bc6cf816d0fd20a5c07180e72582071c22340759b7e078c26680e1183245e406d89212576350c94f8db90d12112c03a93d2a31f06b40d78ca9042e4b1c12051799b7e370c8bc918ea5671d8c2c0529f8bc2173c0748db71b7613b44b480ef02164acc0b6518fa80e4e528bccdc325624e523e5cdb702eb197c35140e1899a1a8460c80e102ea4fd46e14175a31e133487c81751b7a038451581a91b1e1f2c97c914307fa4b3c8bc518f983203849fa81e3099a306407081d503123fb4053809b011e05d46de8a2b145e370c32d92930c324f8c41dc6e909c905d60ba8dbe878b02dc1fe827c82eb501c30580e1099a078c60c8a2b145e06240ea8fed011e026c05392931b6e4f8c0ba41d38eca16020bacdb909c64ba2070c4cd0d4213346df929f01c205d46548a2b145e460487c940703a636f2070c0e1253e370c26681e302720aa48c08fed05e60b9c17680a7231e450c8b78db70e1a00ec387925710760f129f0c53f0af903862668dbf253e03840ba8ca9281236f45158a2f2302074c87c538d8cf615f20e9c1170352068401484830396085a0bacc190c9e06bc8c093e103b90386a048dbd253e13345158a2f031246040708ca9041e045c9df822b01c6120c01481cb030e108c12140e1899a30648c0802f03a601c46df84cd0272078c1548da902ea1a246dc80e920ae05dc07082e105de20fc8a1938d231d05d660c864f0d2e248495d84cd03c6082c44682311af603bc1e38174a8134c246df54078d0e306432794058d2e248c3908610a53f4a7c6df5403838a061aa00c7610a214ffe94d8786a71b1b6c51a9256a53f13348c093951b1e3064327868703261a5c94f938ca7fb209c48b53f98dca13929cdc297088d4b0614c92c0a69f195c34d44cd98324d3c6e18655049a09646548dbf035e4e6c06d892524b61334985d3f503c1133660c934f1b864fd460c934f1b8609646df939b01b60934654807580ea363a06dd2b70d12204c6dc85e71b8101d60d78655027228b451489211246249495d8d4311ee496c0ee802f0316204c6e085ed0bb6179c6db8dbb1b7201d4276853f0d1225a42bd81030016250c41f80db0aba157c266930aa7ef206c42c53f588d6363a9cdd39b04b236fc9a78dc303c628ac51788131b820f349f9d3c90f694ef69de8dbea7e3014437692f8a7c330640d7885f24b64aec49292b70ce2120c11993d5892a0c829e8c6230a1d4ec63bb8808a75b14fc2bd539b983209646df934f1b8619546de86870d2e248c3908611272f4ac46de538d83c63064225847927614dee0ed93658e12183a9afc297087d4d4e39e8534a69f09646df930d8f924c246de52df89924b7a984cc190d0e4adc49187210c9e4c069588610a5f715b40d0854500514b8e1e687390f714b7e9f4860ea5670f1c6bd52b1a7d23062954c02f031a02144978832a4eb13d4298526388b64f527fdc5951b7534fe02180470c3132660e6896d80c618fa0e3c1c7005123d62ad857b1a8623d24b5c04f25c525a634793e08e0f1a1c383411184a204424b3c65d24c5257e9c493009057194c415495d801a4b7a4abc667275922de32288b6911b193c446483d8d2220f218ac26f06290bfe37882fe92ab113493449518ba64d924a7c3ab1a7d252634692b292830eac64c42778dc209da159c2b31ff524f61d292a892670ae4958427b84c209ea11ac69104690a36131828c925709ac93a43ef84ce0fba1f6c26707d90fa613383e88523098c148429584c60a52147c263051d0c5e132831689a712fc26944d5897e1352309c5fd0c2515f6347857c8c2317f430842398d2208e2118c691046108de34882368b071a3c2c145818d1e16022bdc68f0af515fe347857e84f3098413c48239256208a429c92b10a5002e4ab800a906b255c41a492f92d24c3246fc96911bd216e4b4885a90f3) (ReplayFast.packedGroup 6 0x1a7a9c9c0a1099921ae6e08dbf22f221aa986c3c304561374a08486b9b7a36fc60c8dc10f961a1c34b89230e42204c4358dc2a6031e146bd52f5809613923e5c59d014201d45bb85c50b861f2c6df41db835e03f40ed9011a4b6404296fc1290a752ff605f80ec9273178c2eb8db91b76132c27694010c1923ae2e993ee82eb17a40ba45d189da03f480888830a25133632f869e8783013c11540b78cca18ec9678536814330642668db70ca601d45bb807b0ba202842ce80b71b860f046df85d7049e36ec6548d8f09da03f40d7846b114f4e9480843c1878236f430184cd1b6e174403a8b77145628bc349825d041e229c4a4868927ce36e2453c0b71b8601d4349825d041e0f046de8c19099a36dc3298b7700f61744050859d145628bc492888324b6088c6cf92f5047a363c23581d903c2062431285110992186431793c9101d0f0660c84cd1b6e194c03a8b7700f61744050859d078236fc2f185d7049e36e46dd8ca9099613b407e81af0a22220c80843c1816e370c60c84cd1b6e194c03a8b7700f61744050859d0d261a1c34b940704ba2484492892d1b72083c6a1888324b621541e040b7a72a1744050859d17fa36fc2f180b70d1636e2431c1cb0fd212bc22146998c4a078205bc5d103c61ce42fe8c19099a36dc32980a10b3a01d45bb86990bae093c05b8dbb19521f4434784ed01fa06bc96f44cd8ba202842ce8075183217a42ef8dbf04ba36e432786890d2e248499788631b86229c6de8d8f145628bc9e4938b101a367c24a81b10999229e2e880a10bd236fc60c864f0b3a177c6dc86890d2e248c390930090c7174405085e9127236fa1e0c2230b9a367c6dd92f509da03bc288857d0296132429e80d10ae103e63f484af102103d60a5815101f203d407f83c1104e229a2e8d30d049e30649c98dc30caa23ac6dc80a1261a37042ce807516ee32a40d78da91b1e082c23593cf1b7617446db807b10c6217c95d8231046603ec2528d7b1b3e50663c294178fd220229e7c1af0caa14fc07e823110de21c448e93210afe15f431187930fe54e4e986824f279d02de0f18c19272620040d880b6a79f4e5465488eb1b724c3434593cf1b6e132c3ee8c1900ea2ddc03d8649195206bc05086990b3a4e4c385940aa79f23ac6dc868b183206bc050930d0d32078c39e87dd272523ae050930d1b82167403a8b77183217742e58db71b7601ec32984ed279e370c387851311d64aec6a1940d049e32a29e7d30d049e028498685dd1b6e172c6dd84ed1832194c03a8b7700f6167465481af01fa404492d81db279e363aa06c1af01fa25a29f5c80b101212543b182370afe4e5e9908870816b019405a539398324fac400537b8c561a12986cdbf1b8234cc49cc0a10b3a4c32435c9391b1d02860509393269e36f44358db90d164c8c6db84cb00ea30645bb807b2582370c32a824f195206bc9cb937a90d702841278c1901424e4c9608dc3264636dc03a8b7700f64d3c6de85fd0d3618b4654886b1b3e505c317940d1016202411284ad0eee363c09981932179505e9a793231b6e2ddc2db85ab1b7236ec2a0856f0ad6012ca0ac6e909cd1c2638481d8a827150c36953939b82306405092c11b86195403a8b77272636e42de934f0d3636f432f868b1b6e01ec38784cb2815504606080eca7273064050824f195206bc6e092c11b86195403a8b770e221a6c6db862f281a01ec2e1880b092a08dc437887124b62144111814f1b3e0ea49c953798c524abc289536f81de03f49b7476f8a8e1dbc2c9486b8caa06bc34887d50446217c48a886b26f15036077940ca81f010c056540d81f603f46bd8dbb0a821e142cb540b8a2a1d863b0860c84fb039413e52df90ae4046437890112d102de23c8d9e814301d45bb8c191b7e0974327820f014236dc03d85c120224b7c6dc868912922494496925b10aa501c6de80b70c061f246e182231b3e4bd4077805d029e02b41ca800f0d0a163c3da540780ea2ddc344894912461c8460c864f26614b7e8088dbf00ea02846db825d041e28ac51792df1b7a180c9f3c685277b150c3e693c9275f350440452df80ea2ddc2e08c1900f6083c327868712922494496888324b621545fe8dc30446367c97a80ef280e052c38580d1277a14528bcc7c91a653efe31285109a67204c6e14bfda75e363a050c07504ba083c60c8dbf0c9e2ddc0f193e720221cec0508db90b761a2434b8921124a350c92d91791b7a180c32c8d8f17fa34cc96f87e90c7d34ce60c8dc31b1e11ac327868d1b3e120c0d887d525d23efc6998914a2f336fc0508db90d123064327807516ee16ec8bc52f5839612bc12452df839613d41e28dbb01de03fc12484ab1af502860f190110e7601d46df8b77055228ac51780a11b7a4b7c07792891b7603fc97a87b8a5bf1a1c60c864f28121a5c491872103c61ceca03807125be14d2a04c075262a2ddaa03c6871832193c34b892d10aa01d45bb814f27eb0e543dc53bd899215ca808d3e727792ff631d8bfd2021163e94d858f0a994fbe27a8594a7cf01d46df8b771b1e1f246de93af0b7616bc6dc8dbb27bf1504113856ea75f306432786870d2e248c3908938a5f71f7440051798d2e248c3909178a5d306c422881e0878b13ac27a92e881431cec26b8659014214d213ec5450ad9088e0d8845f03c1)) (q (ReplayFast.packedGroup 6 0x2ddc03a822b078a36e407685bb017e0eec6d486870c8628ac5178ca904161a5c9c88920878b28ac5179293045601d433380e5005206f40c381ff0902108c9428938877706fc29d414b80ea027c04a80a9086a02945bb80710d0e190c12581f7195213dc6e189391b7216ec34b8921124624b495d8d430e4221541dd87cb0296363c234860d214a4fec927414b96ee0344076814b018a02fc1e2493999522ddc2ef936f127216bc6dd84f5251215042c9856f0ef6039409649398d0e190c34b8923125a1c8442a814b01a21f6e967857289ef28ac51784b4825336f4343864302521cec27b8189236628bc515807502521cec6de84f70fb636e40c486670d0e190c29c853509d613d42648dbb0c1e168429f890b1a8615ec3b187b08fb7177c4ae44f780ea199c27b81fd12ae18ec0df8b770a7232a42ef87da89ef01d433386870c8628ac517824b04aa32a45bb84f71b72177c9b7853909ea36ec2d786971272249e990892690d706fc101412980ea36f43438643086a04a44b5886b0312068c6c78c1923671674a024ffb8c4a15f260cc1891b7201d43338dbd0d0e190c7fd8dc308d2184448587211a86256c60c870b0e5a1fcc27487d10c4614cc27a88091b761d8c8c7c5a127593fee39b8c19a63614d2435cdbd0c861a1c094896b1b7201d433381fd037e32a443585ed09ee2dda4b5c4351b7a01d45158a2f0bbe30640c48d8f12ba1c2c39b8dc308d2184448587212576256c3f987d10c4e4f1c404880b0ef232a43bb8da9092a35ec6dd820b021608e24aec19f0a6a257426c896b01ca1aa260cc5df10d7199c0fe863b0a721cdc9b5412980ea36f4125825519522ddc09487db9b7213de2dd86430d0e1a5c4908d43257613dc3e5c5d31b7614fc07e857d0c4a23bc11844f78b76190c34386971242350c1dd892300ea199c29984c927b10f1607e8ffa825301d412a8b771b7a177c094807504aa2ddc1258ca926de4c542ef80750cce1a1c32186971242248c6a18721078a4b3c29943c580ea199c5158a2f0c7618e4275863309ea13dc6dd857d0a7a15ac1a08938825301d433386870c861cdc09485390d2e13d49db43bb89ea4ddc1e241298e6e14d426493da800737046df8dbd10d6000c699411980ea070c0df8d9f19520286252820b2599000e6df8dc101422ddc2e28075145628bc08c8003013e02a404a9293086a0f641dd8129195206fc12087cb0bee049435480ed04551f2e5158a2f252601d47d58c190a471aa40648684825302842058b76800736fc08c8dc101422ddc2e280750cce28ac517840b1952083c0df8241252207f423e81a325ae000c2fb812502521aa2205cdc10b8a1a1c321869712424aec3e541199b8202845bb85c500ea199c5158a2f081632a410781bf0482046402e809f015210d41ec83bb231e148c28e87db0d5203942a285708fb71a9c11580e5005218240c3863f0fb60fd28c7c075145628bc60c86a91f4703949704c1980ea1a9c6cf8da91b1e0f7490d87c307e9046603a80a1081632a40df820f04824a146e08b770b8a199c1028d9f252207f423e81a3086a0f646c792d70776000c3ee84b126c236a41f983dd1f45000e6e08b7700ea4a4423e843507760f6410286671456000c8d98119055e48bc3fc91d8881737045bb85c50d0e190c34b89212576102a1adc1c106b521ae6df8dc11b7a21ac69949398a6a14e426d84eb0c6613e494993590af921ae6df8dc101422ddc2e286430d0e1a5c49092bb00ea092c65487cb945628bc3ee81111012078c07d8d7a88172ddc9b78110822719ec118411191da12544778234816f02dc94b40a19b8234cc6e080a100ea029412a86670d0e190c5158a2f040a044c6dc88ed0fba20243b181e31af6102c0c4931b0c22242c6a187cb0baa36ec29f857f021632a40df81108f97199c29985350c761fec948440ba4f612ca0f1c7830efe1052089c0750cce28ac51785e1022611f439e92fa814301d412a8a2b145e16b49b885b91b7636e408d81150d52463a03ac0a100ea2ddc60c886b0f96078c9918db70d3e1a8403d86570b3a178c6de8db90d1624e20f1d2b103c618bc43593cb0f95078e9848dc3256230646df886b0f9602845158a2f1b1e11ac0f1930d042236a49e4900f10121fa46cf84830815078e03a8b7703c616742e085bb0b5e36dc6dc8dbb0e76135c93a530d983201d45bb930d1b6e01ec9848dc32562363c23586031b7e21ac3e580a1145628bc34293930312076492d8925256e1a249de8db8a727180c34286190456012c2b39410a61b21ac3e581e30e7630649848dc32562363c23580751b7e02845158a2f261a06249c98db90d121a5c492925b03ba06c49e053938bbe4f243d8530d8c060efc98653098f924ac66df8dbd00ea2ddc43587cb26121704a048db690d7028460c864f0caa36fc9528dc28f9721ac3e580a102b51f2e6de8dc1014221ac9528dc3272636dc3878c1900ea2ddc03d87cb256236e49f4881ea5633064958820f195206bc1038dc1014221ac9528dc3272636dc387807516ee01ec3e593950c5e1a842e5880b1b76125427682330a264abc43852b19b82028443592a51b864e4c6db870f183201d45bb807b0f964ac440f8db9272a18ac31786a10b9620246dd86850ec613b429e8513270a15ea40fc4cb0d16207c30753958142) (q (ReplayFast.packedGroup 6 0x20343b68d40a85f21c4990886f0d2203f427688570cea15f2981c65503b907261fa87c1101507160e2942f24c2083c12281a903924c0aa19c5f9077e17daa18ce6b077f19641df44dd8cb2137430c542fa4c207141078631039209141158619017e012c014542d817e04c2992c80b264a20323dbc5d30eee1edaa15d3f105f150a648d8880a84f132c2ae54258c6218ec29b542389f6046c2ca54218d8e1f3a7edc0a71fb54eee07393baa83f17b40bb5403842a500a9c7c4a503724f2c10588bf082208e20e2c1c524c149a6308938f24d1507619783352245506e38d8085281320dc49d54078a7e15faa00d3cb279e028294fc1c9253d4fee08e8244a7df191c3288c76a7d31d8c40453e78ef21eca9bcc68f09da4de29a1c647268618429edc5e50d414f660388532a79706e49e546f58dea4ff29ebc2110a9a1a129e7c411117d4f36085931ba63608e22b0c68b099615829e5c4a52621076e27681da880f18449c78406a697128c18191fa9fb71cec2f68534991b00349eb49659bea39241818d9892b7003c00f81aa8dff1a1c9a545058c9a1bfa280c5fd0a02242c4898721122a20bc4ad81df0a0a1fca30dc1af1fb64eaa280c5fd0c36184c64681df10be20bc48a89650a013236281850b122a25643f941db80f6076a37fc6470caa3232295c68b0c21146e295851b0c7d1bf637f86fd0c7d4f1e3438610a78316d440f53bd9922193c7a053b78dd61f3a432c68b0abe2194308521b8752486a9d2c1b103b94e56265860ea723175c350538f91b622d2818c5e30d413f668188fd9028a430a9bbc0a908ee070c94841718bc203a40b8537189ba06a41e1536f911e498a9b3c6650e6e14c292bc82710fe495a9b0c00f015923e632288f8a6b30ea40a7437f8eaa0dfc18e531ba72e160298ac5cd0f694c360c9845103b94c26061831ca6034cbc42f52e38ef64b862e68596a59f01849e652c7948612d2280c5010fe54a0e03e814ea4c71a1c34b525da4ba02828bcc3a901f6053a7fdc6fb0dc61b4a6e1c4a901f608da6e0c4a7046936fe02492f88e571cac39a86d29b7b245c47284d281bf206c06f411381fa044c2bf4dbb8e7a20026dcc0fd0461198e3318c210c9e377a331c6490c86308a03ac07924c5000e00180750cc61a7c03a8257000536de3c0877d0da536a63ea84530fe535ee404880b0ec612546bd85809b3f13f431f4d8f81fa4c2a2b0c60d10ca15822aec68b0aba21943064d7b920e21d411a4ca9899215c2517cffb046128ae26493d910d928a695d823489c31ba427048b78cba4f24404863d03fa07fc17982ed0f65000e0018075195228a432e8a2b145e06943e493c9101218f43f481fd03fe259c69f8481272622dc9494d3392421a5a654c0750006363c5148a2b145e092c3e48ca91b864f24404880d0fd212546cf81b91b524c4410588bf08224d9a5bbc6390a7128b60e182028b2713d42c94a29800637048bc8dbe916f024c27bc1c103f9044604981c1029503d612a80a503f5000e07a80031b7e36f434381890c86184439089230d2e36dc2ce85c10b4e16cc5bb8dbb258e36e207ac111000636fc6bd80f4899f18bc31e81fc8233179c3dc40f59b6e36f4343864300ea36a407a8db90b66132c08c92cf1b861834485890f265e350c9578d3310122034317863d0fd212540fe8d8f1b3e01c47df9310823336f46db80f51b72132c2d986870c8610d4306890f255e13dc6e18715116e143c5bb84ed12be36ea07acda92506363c9278b770b821e24343864300ea28b45158a29145e1a5c4908923125a4aec6a1872110aa046430686110992133c0c783a31b7613b407a81fd0c5e20243b1877925c6160207ac2a900e2024c04e80f52526034411552cf8cd211f447792b18c7a07fa941d24f16ee17043438643086a01f427b8dc30e2a502c26483a31b7634d444189250d2d493e9f185e701d246ce341856e9af736f40018db71b7e04446bd8db909961a1c32185b327b61a5a6bdcdb71b7a1a1c3218075049609546548b770b82252449089232576350c390860d09920e8c6dd84ed01fa15f433d938e9a671d8c3bb8dbb125713b49d648ef8cd21ce423e8800824f048c09380288777019c49543a38b9a4a0a088cdbf1b8234cc1dd8dbf000636dc6e085bf1b7a1a1c3218075145628bc33488ed0fba20248d98b7711de044465481bf271612c41d18da91b3e35ec1ea847d127a4bec9ab87291b1e10541ee877d0bf2486a088c6870c861a5c49092bb022203f407d93011b7523be4768db71b8216fc9278ca911de49764478696a49f01d435387dd0cd206fc25881ff08fa0e8a8d9c3bb000646cc3ee880911da01d45158a2f12ba493c051820512d5493e3ee880911da01d45158a2f0f8e078c25992810d7e1d0a8d9c7dd101223b403a86691b7e28ac51786a7245e46cc0df84b1074548be23e91d9814607ea8d9c6a71f471f7460cc80911da25ae0f184b292bb06fc10b81170d51255e3ee880891df01d43538d9f11de49721ddc07504aa092c1dd8ca892731ccc369440b8fba1e1440443bb96ee36fc6e08dbd081634ca0a5c66908fa0802094c6ed09d1000e0018dbf1b7a1a1c3218075145628bc0948071013e0294054809516ee052c27b83bb03121aa4308872112460f146dc87cb8b761a5a1e2c5df1f450eee5158a2f2526) (ReplayFast.packedGroup 6 0x52e4a5b54d18a7214cc37284e88ec3017402080ae8a1f1de4404408b8cce07f40ff80a9090102263b0850e80030224000808a834f3fcc0d3883aa99f070c051847704054e6e25687e9038611dc9cd54cd838202540fe54cb8d3e18bca64c4b1101551de342854d28431adca1052878ef64a1aa28c7e90fc60fdaa02c19301c14f2e09087850b314e563459394a78309aca3b44e584aa13929dec3dd279545ee32293c092bb09344ae481f8c8a207a070c64501c1370e34394048c5b18b48bd46018a0a4ef2279c1b91b85088e32a822282ff18040bf44c1898213ca247c6e9091d4b3e16c92cea7df0114a2842778caa4fba130c26104ed4b6613692d8a98f064c32786870c22242c95d93aaa98b195c30c54c384ae4ca208bc24d022d4cae301932a8b1f169c276857a81931a14064858ea98309643a446ef84961bba47ac53f11e94d6603d9358a97f14fc8de54bd8c0a131433487dd0c7d4fee126820f27f552ee3278649162952e636186bb0e8a0ad43a051b58986131436186bb0cbe17ac2988533014e1d028cec5e10ad9401618190da856b17b4a5042b3856a46d4159919d057a4012a5bc4c3098a199c29b54b58c0a13143fe87f70c7d52ce2f394a6a96306e455254afa95a482419891eaa95b0c8c1959228a4d7199c26184c50e7649aaa55c605098a1c1e3f48706a9531734a534af58b3a4c24a538af50b4216cc5744af595ea169c57354a78986131c2b54ff38cba3fcaa52c4c70c0a528e1078684a943130c26280a50cce14caa49c5db26cd512626184c70ae14dbe84890a9064e420a9b3c4c7098a40b28edc015003a02c42f680aaa36b0ad480991b5055e476a984c4c3098a4d9a917c2e529250876a2488190da6526c10e512b8cb61862862c6690c0a13143f08707838618fa10ec4c70c0a131400e8ae50fba23b43e48957092a2b6438386690c7e06b498481bf2256278410e82550d0a261410385c504674dbc119421d8c0a1f7426286690c7e06fc4f081c3153a23b453d8015043a062455884b307ba0ddc1c6878515aa43144c2922f141a0a0c00183af04e646ba862c0fd2189087630287dd098a19a431f81bf13c2070c0d687c915b21a1c32188ed092a131ca5081e70d0a081c10e86110966242c1bb838d0f0a4aec0b68ad5047203f44c254a18c0a1f7426286690c7e29eca50801521ee43bc23e81ef141a0a0c7ee82af21d9528630287dd098a19a431f81c3153a1f2456c86870c86112c22781fb141a47640548611130a2b34390892312911c1e3e48ad911da125453d868d136e528454e938b156227841058706a943064c24a8451098e181455886852052527e10789e0a59b21cc96654498da6526c595949f0f92255c47687dd15ba18142628ac1151a5284334863f038606fc55284b307ba0ddc1c18015098e181434292f9148e08841d9944923d152865468495162a131c30289c70d0a083c41e89f2a93f009c1fc549d873a47d2a4dc813102a2b722cacad109962b6208ac1150a92165293ac5d90cfb096435046178ba649d2247c61709cd1236247867d091924e639489388eeb1dd46c080fb16f51dd608580fd16dd0e16063875507091dc63ba87710da524ce1318932a59f057c967549984da0c7c3648028a92f2064774549581860c62a49c6e700920a0aa48c15d06ea04caa47c42b0e020a82a46c20b27550b2e32882ca85d71b9c17580450505521e16f94869b8b15646e2548b8e020a92a44cd01099633eaa43c70100c20a92a42c7050541520e033829ea903384407e8b88a8ff15e493b4043808602baa3ec061054551ee030829ea8f31c04151547380ae0212962d2c528e551de151801d0da551d602c8292a8e7016c1ae946ea8e30184014546f8df20a426b6c5af0b8a35b2a36c92124c7190c931546b8aa635a2a34c29128cf1c6ca32c91b11151076334880088371074313841aa5bb00e426992dd01b90e161c2831ca8c7021491bc8e7107146f627685a70af944ae31e880910161c141c4843b054d4416882912b2382100491b512788060ffc8d75105a20a449c20191bca20b0ff41ff9104a8c3518420183ff237d51868e1840124754c260c1843707ed478629486e5008e139a8cbc25702e945ee31d851f03f9158632285609fff18743128697111e08ca0d3c65d0132069c0fe44e5834a197430c86e9277e08ac9f180e309ca02941ad81fc9fe7069430c42cb8b66509a15acfff057e0ad41658ff29fff45ec16282b11ffd45ee8cb8ff6a08b1d54984501ba0360b141589000a0374784157901a807f44ec8a782b122f500de01d803f006e4112a02c6432809517ea2f8a1ca6df190c9b7545f94420f74512545d9b360f746da439786060e5aa2dc36d28a951664788755121a1a12a2bcdf30606391aa2ac7550635514e19590faa32f0ae48cb4397872e4682a28c2e325ad513e7408ee707ba3abaa23c27322754f2e10593cb094a511aa26d44d289e0cac194909ea89f46fc1969062a89b47fc8d183352101512ea25944d243e0c8c8df544d864e0cac8d7544ba3fe47a419891a2a89351248318323211d51261948325235d511e45c88c709190eee38283baa88b15fca21c66d0d2d51063e694368ceb19d442b543f92761c6aa1ec04d00a21862a1dc6c30d921e1a17cc09b05f201240bb54398bbe1ee2a1bc80b286b))))) (q (q (q (ReplayFast.packedGroup 6 0x125488285ed12be202440b8813044e55b4ac492cb0006515499585a1214a481419491c0a6573c04ad28c68a20b205c409956d2b46568221bc2fb0fd2202c256880904aa205c409864d265606b421684370f9a5624ad491050f8a5662882c7cd26e20a0c12a956d0eda17b411291050f8a1684ad355a98d120954ad48ef318de35942d9807f27a556a630182550eda086cad5868485f71fa440584ad092a202412a881710261934ab682fb089610b499595a32b424acc7848c6f2b4b06bca70532b90121d8c12a86032656086c342929b2b5619643e693b90f8a569c782532b8d12168434b89211a8656a48c784eb26550bee12a88171026086c17d95a32b425694959c3cd0bda4aca17dc6030d0a4a6c26395ab014e1f343e29599114a1cec17d55ab8d12153cad58ef318de3af470b85b3111956ae263895f0a9a00849e45599ab3231baad3c95f0ee6569aad4d4071256042c70655a795a62b5436955a59e12567463755a38d1219342d986971242248c95d87212aa231aca468eb8ab433194acfceef2b3b06bcacdc46b29c155b63448c391cae38fc6f6895f2ada2232accc68915c22b7c75e8e171b6e53d4446558d8b7e5632a6cc4ad29b2111aacbce951cae4e3c75e55959ca63a4c9c78eb8ab2716b477654f58b7253d2ac8ce9501423af208dc11b1d1a537c7064acb95962b7c2d3895f15a5563ea598ae0ab1b169c782558b8ec6505aac4d589180a11a461c558988d611cc6a5558780621b7c13c55858312133aac1c6bf24e5123e22c8471189d013e027848eab030cd48b954eba9d630c41cc8c24aaff03a40b64df9893e37e2abec2fd05ea1cbc97c557b809a4b5aabcc46508de11c45ff488f911e5232abbc1b9093e08daabac3cb0ef2179c3da55738d3e18bc405557187720eac6b8556f89ea4f2a9bfc42b10152446276859f0a21077e0ef891126fd08c64838875046155a62d484ed021655a2950c7631255173e2e792a0aad7028cab5556d8b423942ab5c3cd02ed55a625387652635559e9b7832d066647aa0e9c4ed03a555960d7927f0461558e4368871118e240c246835f07b60a1c2225561918e1c84249866f0c2154b6a968234a9cf0e940a74df9894237e25b6c94f29ce0ee45b6552181821532955c4cb2a4224ae2cf892a89ef4aac59b83a71695137e26b8ff28427139432e81a51fe6084c10884df00524d0427b555f8c661a12048c4d70cb24cf40488532aabb11c430d555ba3c215caaacc1a51fe6159c1155557874e0e945d14a299452233aaaad5550b62170c63a5555968216a45a24b87877a2e1a61ac45908ca11c461a4e358936127c71a5553893e3a22023cff31076069402381faaa435484aa6555189965532aa7c8db113d5536323868b0c19552e6f9939b1a9d388eaa587770ef2388aaa5cf390f0a38baa9bc0fd0a7e54daaa4d047080241baaa3c1c308ee0802a9fc66704aa06949b894cd1fe6130ca9f55458a1e12cc4055543838602a423b9296aa8311dc8ec553fa5261392a9ecc552a77500462348fb821635ea2afc5bd01b223ec2af5537846e4e5ca9b5539874a053207bc0f7103554de2d2857c9b1f16dc29f8d8eaa6b18d4404533d898a4cf20a8c5b702a123ee0a6885511f554ce235845f1c6d54c6425814ea68b256c0719344aa5f1fa425688108abf16f406c875b0abd54b695e814caa571ddc2eb93510d350e4614b83c90721156e47b855a92c3258418c5529aa520e9c1d98d84aa5338bc1cc8de49a8f351c1cc8434aa4f03f41189397280d023e0478028a9d3209c44444fb895a34c208dc5a3021653a2047c1c70532023c08d84fb00dd54962d1810b04724e5ca7455239ff203341098684aa434c84487551f82ee162c0b6551d8942126c703551b86920a92a8cc6bb0d861cfa2a4c4c70a921aa2a8bc1210be1545605f805d02591f96223843f0fca0fe2a0fc0a5283d302e605807d168d04a60288128a93b0c0c3ad949caa2706041fc429f853e0a840358348aa231d6ca87c3b501b24262066c0cd06394fe631786310889148629093f88b0f161c34244f98c5e18c4221409789f2025c29b550d80ba02aaa85d18521f607547f85255a45249443ca925489d31ba402584e8aa1306bc6dc5507a8c244b4883912987fa44a221cc439086e18faa82c7e9101d540e4788684aa03030c07654ff8c4a160aa7ed27d29191ede3bb87b6a87f1bb46df44c1898250fa3dbc9510f6e151c39693aea9f7129ca4654f9832614aa943c5d3250d53de4ae927aa9eb168478254f384aa4ddc07a411589ea0452a78c061015d165e2cb859b09ea17eaa77c0fb0469534627c94d0a9db0c0c2494d3f834a20ec69f81fc987711942388c3aa9d70e9c1d98c12a9d31d94a0354e7929e0ec421a54e58a7e03f411894e3a72e15f21dcc3b9076610d2a70c68b278506a60d081a900510e2e24d81af291a49f41c554df895a0c821c8c779095a0e42a6ec31f0d6e4be2a6dc4c50c0a18fa9ebc01f0c124f5aa6cc37306de204241dc83b1fe50d6e318835a80a70ba429080528cd718bc31e87e90cd5483e315863703f947be8f78333064a483a8f7d22d065a47baa6bc1bd030d4da6315863703fd4ac631792b081eb199c052936901e9033e1098549019d5356823903b06624102a69c26f04d61112a5cc6350c0e0fe422254b7814a) (ReplayFast.packedGroup 6 0x51b62d795bd28d9570e78584df1de908c607e82310afd5706405849501fa16bc99586210c3a4fac33d931aab7f13b434a55bd8b5e4e32addc5df0add56e6085932aab6f064c6e149698b5e03f4325894909da248434a8d4312d156d63bc8956ab671ce44004d6b8fbe20025b5cb6b00f635aaad8c6e724b156be79e85c517ad56b6304860707ed56ae3be8781082956a673b810b1bed566608595988137026c9725593a5120de42c9558dab26563477955938b7e564a22dc07908b607829c6cd43257603f411b82350c4a4e32ad3c1af046d56961d28bacaa6754cc61c8453188d55be2ea956eaa7303eca9c55a38cce52aa08ac5d5022956860508a9c8e4b1cb4392550180925402accc4a1046d3a162538e848e4b1c9436952c98c0a4b22acbc3b1029956569498684ab2316bc776556daada2f12a9dd53b177e1714779556d8b5e3c02aafc5710ae615042fc553d8d761b343e7553b8b8216fc5e454e18bbe15aaa22c6870c19510e2a0955f0b354f9e1de83b11b494c762a085cd0add4b8e39d8530a5c3150497050a58a824b8a6e0c8df126d176e07e8113822618942c045c981f64d622ccc20b0bb5164e2a085c90b250bee2cc881710260bec5e4864d1d7a082c6e08efd0d1216ec81486971e0a248495d95910fd220244058785092a53bc70b4dc18b320bec40988171792429478285af1b81429675e8bc90a82086c34280030c6a20243c294551c2e0f5449e83031f2d3a3618193f49b83193407e932b0fd2565a3edc07b029d1a5643892bb26422484a21857c8c2f129c6e045998d2a205c32687db0b322abc5588eb70eee38fc404821b0c5e18d431c87e90d0a223c85285470d1216ec6a086970f9a1ba437189231d72185c39095511d6516663ed8695102e1934105931d0d1216ec34b892112464aec39080a10b32143c404880b0eee1254a778e108b3318d431c87e90fc61f9c54e8a9b1d221ddc406821b092a1a1411a854701de1b4c2cc87cd0ba63a4caa88e8ca63b082c001931d27ce143c40487630eee384407d839b0606129c9fac23506c6240c43853e78c721fa44478e912802394298ecef71c9e1ddca0b90a48fb7193434a85af01fa4cac3f488170fb64c72995c80910161d8c24a8951046a19c433d8697124e15fa98ec0fd0b5e1a4411695451d0a18d43e887e30fce06e410d82270d0a4c7475a86890d2e248495d823709e612546988e02a63b2ac455785430da61f343748eb90ae617f493185df12424c7475947db8d2a03f42d7864d041640a43ed87e91012202c3b1849512a208d2814c5af0d121a5c49092bb1a8640a23edc22d2a8a1f9c3f187d10c6a1a4c17d825d0d2a205c10d82270d0a1f6c8528e4e8fb7131c29e80fd0b5e150c3ed8a9b0da61f3437495950ae6498c2ef89211d1a44166a191bc8fb7082c2d7864d0372500405084a5046650bc72984df1c991a5617d88170d2a2ec45e18b970eee500440487e9174d1a5617d88170c9a2ec44c2898304162e5ca008ba709f61fa45c48809094e042c3b1823510da2544390859d0b421a545e093c9044e1f6c5e247cb8d121f2a816c6710d2d40a629f8a2f81fa28ba6e0c39b15970c0c1b1495190e24aec99089212889223e2a085cd2059176e07d8dc08ab715044a845178bb640b217dc2fb102e204c2ad888f05f6145c3e68817102608b4aa29029214a55d456584b31019429674794011d6940a67278a7914f64c7c515c5431a81223e40b851704aa0bec11695450c6a086c1138685000623c44478c552a7630e2447c22d2a8a1f8c32687ed2a66223c1fa87cf086e1bac515944c911f38fc85284a51c6d145e17d88171026145c2adce951cae500475e451785f6095440b864d12be40a4a9e864d102e0bec28b895f205208b4aa2862f0f9a09543f684830c061a24a9982250436089c30c86850006130c264853d11e2223c5578eb7286e168425986970796248cab3855a911f1a2440b864d28022a6c74894370b4212544478696a0531a247288e3f1c6e168492e451785f6095440b88130a2e3c246378e95035e117c882451785f6153c12a881710261fb4116954512be18d43f187e707ea086c113868528ee000c263854b11e2008436986e30dd6513428b956d145640a462a83dd188d40a6a99843694573ae41ee8e928a2f0f2c9f342fb84aa0bec3f488171026202c40484950ec6145c3018a2b18de3af477e948d10e24c8472b846b205206241df8ef304361a1429e85410b1e3c12515c51705f61fa440584ad1012205c4098a2b1597180c3b6952312be08b4ac785e7263e4f24112854500362b4c5578a5d077e000c09b810b15964012515cad1159e4f2228bc2550fd2202c24a88171026145c7848c6f1d7a082ca638e568a2f095417d87e9101612b424a88170c9a257c28b8c5518d230a46338c6b0416042c07485e70ae61a1c51582348a2f205c17d895f0fd220243b1880b095a125432681af044e42942358517086e3bbc75c8e131e02169c8e0c4ed04164f3228bc5ed000610dc77c8ad915ae3ae47098f01263e0f142b9948d0606042c33f84db10e2071c481851727ea0d8a852ce4f1ca638fc2f38687291a28ac2b946ff8416531a21bc1930dfd0bee3f48255102e204c40584ad05f610dc8528f0918de35940d78473220b538472b50a584aa1fb424482551016)) (q (ReplayFast.packedGroup 6 0x43c487e8341065643e40a185792449066eafd95fd028e09ec0cd4355a17e44fc1aa913687db15e42e343418f5e146c3a342838c6210c4035427b8dc61c043fd87410f5609eca47880e84f70dbc697419ba2aa051cafd95fd25de44d420083db0ff61b8c2408489081207440e18449033657e413d914b066a4b64825419b880200ec0be887710fa22a442e83ed03361eec30587ce84eb1bec13a4147abfa57ec8a68485050610940a3916685071c0437382a5001a0a0a0a3c6e70d5e1c043fd87451f0610c41a0851b028e14bc9da46af9e320a0a0a3cfe722de45b41418049209e05dc0a385550ae62e6a242c7fb090901ae18982a500d618fa242d0f3227200ec8a687011f0657f4afd8485081210c4212834122ce45b4200817d0dc21b8c3a2874109fe146c3c4916f22e6154c26988dd11ca22a44a283ed0d5e1d72242c701054a1214a6686e30e89580628485532bff134c47289450eb909d63d58274abfb57ec3fc87e9090157ee17782dd22994b169628278abf30cac13d55f79de216ac78155f5802e003c05755f3802e003c05555f1885e1fe41798480abdf543402e9285025d4e960fc852f0165066e0be819aa44b02f4912810f108e224a9b8c6db04f148de2069236a62f0ab413c474988ae4e9226bc2530e91096e12d93288343194c98b40918bc24dc41df84d704fa068404881a8abdb093429d55eb841e0922a71c70927293ffe08584a1046a3ffca7141a7aa7e095410981a6abd3032440455e788464cdaaf2c6e925e9578e2a3859aabc34b5414186e70a6d031e063831c857f39fc9c78ee485770aec15f4d479a8e0e7c1d58d84a46f0a1445494750d5a0fb2000c6d90a16000491b84d2abbf191c3268e78abbb52f454a55db9c7237ccaecc2891a9d575e06383188597036416555d5841e0c6410b863712c1574e10581b9094a08e2ae8c25902b5084e12a821288831f3422055cf8dae1bdc286879b0e35573636c893309a6237c442539f8dc221e446f939f04f1571602e80ad001e04c25c3cb871bfd570e31086250a2556fe4b58d88ab2b07ec10181a30c6e0704aca51038b3a08ca834c44f05120f748ef434585120d92164c77712ad00e602d8345052100de01b8039207600f48344039806a00e488142bfa27244f41649144848b083c12242bbab7e0afc15d9182ab7f45c41619168ab5f0d246cf556d986a497aa4bc7710f654fde9fb8198945f350c95d8a2ea6b3170c9ac47db8b821f6a4a8c5af2b7a2544578c92115e14a0e12792609e331bac1408049209e013487983ff22d21bac9419157017601448b680451fce00ac15482e905a23c648b8914d1062237428586d900b24e9e043939f83261352941c04d21e605f4133805122da012482780451fce00ac007828105520ba41689171229a142c36c86f700b23d0c148902d867a0c627a1c4bf110a222446f892f106e134c06a80849e370044007831f0d8e0fe278cc05122da12fc0228fe7009a43cc015826707fe05f48b4881b05a201648a64e11805a1b5c2ac8d6d8a16134a58fc1392a763bc42e18f0c8bb34e9c11542779b0e35fc994869f02b61d2413b862f0d42360c6be88090b3a176438784cb0ec6360449584ed273d2c2e3b192aa96071f74477496b902e000a30bc20b093608d226fc01107f107960e187e11c2102de09c822d0c2e57340f285af0b82171405b88ed09be3c6473a896b08f64a04256873d026638941eb8d6d074a03ec23090de92d717142d78b0b161a255c476822d12d5137e3ee8f1b038655120f5c44d097902de1168eb71dda3c1426f87372ada190c34381eb121602dc78d41eba57602849408e9083cb185c0f28b1f03d6498c40c87c9160a2c0c25a8f3483d707ac58f81e50c2e57341168921257602842cc8829035a52f440c88ed1e363d0c2568e249e87255c47684b3153e078a78dd4bd0fba551425a8e1188f6534a58fc1eb03ca185c708892124c62c7a708d2bb014216647488e1103db12b447641eb83ca2adc55c8eb70c2e206425a8eda83cb03f430b87dd03ca4e344908af127d225420f2d3730c2d02de0f681eb03ca02da58fc7c91e012bc611b82350c4240b22edcd432576176a515c3b7250525464388951264218742c0411381fa4aec6a1938d092a203c3b181128c2f04e417d95cd292e28ac2ce85af0b8256bc5888b0f1e36137c1138f371bba15bc69c86430d0e150c26484d91a821834404850f12161d8cae28e271132185a515c2fb15e22c445878b1f24c63cdc30187cd1456571a58fd49705f6248495d80a10b323a9471384fb2b8d2bc6a4b820b2b9a0bec07e95cf271a08d4490887101ee498c99095c310322bc426f8b1d163e3d0c2ef82270ade34e429e854309b215fc6a093e895e356fc5788af31e4a180c3e68a2ba792086c4048a2b0d09573e17d8495094a126c1908e96a92f573417d8ebf1dba16bc07e9497271a24849318ee309be3b2c4a480f70ce208d2a4bc4950942382c6989496ab9b04e4349822d04b9572e07d8616a78f190c9e354458c8651129cac64527291d860a98760a99b199ca6640cd8eae0332280c6530a0150be2d5942ea8171914a05475f8b3e1d7a78cc5c50b823c6207bc64b01ed56fe78f8f1b0b5e498a07bc5c101fa56fa078c0f101ed57265e5881917c5571e78388191e79571607e80fb1c4d) (ReplayFast.packedGroup 6 0x1abc1898e950fba2aa47584bad897a0fec7ea4b879d2a31445c38bad06261f7475884711d1232847ea92bb119e4f9c25e4b87862618bc5c38fdf1d592e1e18987dd21f92aa640b8eac954f01ec0d084bb029d0c4e74a8e9d1d5a42dc60c8ce91d2a2a9c5548ea9049606fc78c8e3b062637fc6ac847d114625740d1819f024e2e1a6ffc39f076e37fc08e8bac9c7706fc78c928506ea0f4494281bf1e320dd4334824b154e2aa46bf895d07a90c4e7548669183233a40df8f190496083c74a8aa715523e0c31f80690a4608ac189847d03fd0c4e71d8d5908c245a43fd831322e24534158827f2271148e0df8f19041e148a754ce951d3a3ab46288c1919d238ec23187c91d52202ca6484951bfe43e425e83991b4943e66288e3b0326234439093c698333a7475690f91d6208b45538aa9183149fe23192258326186a74ece951c76530c6288e9d19d2202c24a92251d3a202c4048aa715521f343e2894b0965489641e8ea89d3b3a5471d94c318a2118c12792a5090622a4316869f0e221a849ed86311d3a172c5d6853b00f657147f5520d8ea615325e6c1af08da2f32429c85311ad0d6e31886ae811b19a407180e706b602349a086a9037a228a1adc35b040547de074820f12ba08aa87eceb121f3205c74a50b7902e3ac2805c541251213d42b681530a653f7633285389adb1b646b64f19849614ea38cc29128ca1c62701d20d0a16402a408c4b1102119d6438932110de1a44276810b0cea160a1d0c0a925210d161d08344830f07f402080290c12061c1fa808b0fc618fc1a588089bf7070496f4df99a82143a6dec49f09363a2a6c2c01b004204c26c1c1a52725360666884cb19ad35fe0fe82ed03fd35f60df86ef05da07f23a3c74705de35e617881fa808701840214d77aaae37d25c3d5a5170d2db60d180e704550ebe5b68003075e35941da8b68875f0eb41d78bc899bf12c49424cbd8aca1a1265dd04f02763f9a5eecbdd197a337c24c8cba997b125c24e8cbc9943126caa94c7791ce20e40414c138a164b72605c20f13c2277c949496d838225b25eec49b1bf12f6ea90868497b30cb48d04bd18a3a2dbe03184fc903f380c65f84a51bf5161e0e181bf096508fe11f858682eb361440f8c1304ae05d240fc81f1b0920b625988ec903f05d41278ca1035e09645b780031aee118c6bc849b105221bc95d925b119e068425e8d7d077a4c8c6c3427780f60e2a0bac1751b0e1a7c3308d89102a000a0bad03117a209dc0ba8d7d02b6360c6bf869f272218bc6c08b0b101109de6bf93291826361c9528d8904ee2dbc2de815b099a360c6be870f00f620b440f4bd1a54a36225e7d455101109d6495864b0d1209d23a0c7430e821f849784bcd80f2192493f948c978b0b949774bb78b6e132ca054ba989da16ac07e931a973f023405281ef1b3d2e2e334847d1b752df63d4895696d708f4a484b5f9b821c72188c2e105010a7e14f8431062123a6276865526f223a43f8882f034122a6107824f11512d1e0e18442932713b49e6429d8fc2070c33488ef088e110c8079357053a00440578200931f0064807498d82f62f12493c8bb24e109d6493869682f705ec5ec8993131e205c40c8bdd096a2f6a0bdc27517ba26345af8bb70936530c5a381af02f62f3c1058993131e12d44ab8bdb13222e2ca9295ab17a126460f1895684eb26345af8bb70936530c5a3948d10e24c840bd8bcf102a2f6c991952b04ea2f345e8869f125618bc9f4498d849e083c0bd88a98d3e18ac31786312bd214ea43bc06d05451ffe33086af849e1a7a0f8c2050d4e11ec0e187dd11da255c94084ad0f861f1c9ab86fb0da6111416f81f08b8f072c941448583820254948417b9326263c0bd8bdd096a2df43578b8b176e0c0c2e39455178a0e640bd8bdd17b60f5440c8bd925824a942e5824f17a204cc5af810b21ad05ee5e286af1716171c0bd8ba90ffe4e2c5af8b8b178a2df41cc8763176e0c0c10584850eee0fb45e847ff89322eda3c7cc8d026105ee2428b7d178a171c3578b9f17160e6422c849d0ec626344c88777176e2f4418183dd091a232446588b31176240c4aa840526220d8c0bd803b036206ec08293f68d5f2f142e38993131e1abc0f18bdc8d5f171c3bc881517b518b612794ca8b8f171ca978ba912ae20345ee84b116be2edca008b9e8b8f171c2ebc809101a18d43f494a30965171e5e285c712ae20245ee862f25ee205c5ec45c7976e15045e88b8b17b61d942a28543063a2f6c5e28b8b074e2df41ea830323ed12165ed8815178909d65e2881517b6205c5ec8b7d176e09d45e792f70c5e54ac404850f10162f443b18b8b092a0e64181824f16be082c1f6c10b27e909d65db9323179a093c12b8b5f168e126c32981af173e5234231886f10e24aec92d9321119e078425e8275072a0e645c583ed17ba500427d8ba887db4b0439c85d70f664a845e84367889a4b32141c4bf1b7909d613a8b6b00fe01e45e64275981631da0cdc6e509cd051e2a9850909a501aeafd95fd028e01ac13a87fb03361c04244848103861b8c141874484eb453c3fd82750902108ca8242838cce18b431f419b9f0a1094ad6406babf657f40a392ef033643b487790fb26fe01aa13dc78f07d901ae47e90b71ed21c0414194870542522c0358fdd067a0d9c1b980550ffe))) (q (q (ReplayFast.packedGroup 6 0x196c6ac8311178a35de6bb832d22c21fc48ad4d77a3261fc48c2465b8dd6196ca1e92f89ab31bac9738d4b25ca0c44140943d03f622ac167862f0c62111492f915b065a46126a6d1930a1646326a5cd371a6a35346ac8f8922c60c8c6a591469ab30cc419391371f02352a6a6cd371a6a455c8b98f83065644e46a5c049282134de69b8333065a455a69bd163064a45ca69ad04f20b60c9c8264c51814602d25c5c3b109792b2e08b93ba950b0764515cd37097922de24d85d7841649fa291c6650fc211e46dd4485a81e02b4020822a882f31449ca43bba53e18fa1afc5c322f203ec425884f2576220cae1823686974c9c94042cb819a51542eb41278936116443980a0816b19a4165404fa986013c05a8e54824b13b42d58580816b530c027824b26aa38e445b83f3151a2a244ae8ba1037e14ec0cf81a3024e37cc1d281a51cf204941af8e7f102a3a0433487dd12ae0eec1a58b8b07ae576c7c980b50a450d2e7398ba11cfe16c42fe868f01de39842fc834b09da191431f8a2b1f2a3edc20b890086bf530c027824b26aa38e445b8e47151a2a244ae8ba1037e14ec0cf81a3024e37cc1d281a51cf217f40928e730d1e03bc9428495096a365c74094572bbe1f542428e6109da16ac51588ff1202241c463885711420d7c2464485a986013c546824b037e14ec45b819f03462a240938d9728ae083c4ae82292bae4d5425a8ba1034a04943338a85002e0174242806909021cec29c85df1cd651dc06c8f54950b530c0278a8d049606fc29d88b7033e068c54481271b2e515c4ae82292bae2e8409281310a460f147aa80d91cd528ae2c08d590af9280e29e85d6882f106420b885689eb199c05480970a6e18cc291404f916e06940278a851506394c40c88171cf612d473e404f837e190c343804f1a6a206440b8a2b2bba1d8c56581bf2bba337c1259355116e062429d80ef250a125408b821712ba13d452a8a8f14e62c0c501839f05121844aa783649a6b22dc53c8a7b12ba2e5a515c1bf1032205caee8a2b159725ec5d184b5174928ae45b81bf0496045c10b895709e9013e02785af116e06246e1404f824a22dc5408a7f12ba2e74728804f0b8a39d440b84b51ced013e0928a81049606fc29d88b7033e068c53f81271be225745ce92851ca20e940d28e71009e3974077849524c624b446c885529ce01c4948844b0979013e45b81a5033e068c092824b037e14ec077804f150229fc738812712ba37c45ce85c11ca2498c40b892d1cee215433494e7145601c46a682cb88fa080a027c5a709fe013c40c8817049622dc9aa94a519be06940c48125298606fc29d95d70596045c10b895d09ea1b141358a5514e629d45478a1d0cd21f7458184fd0606280c31f82891f210b2eaeb8d85159612d41654acb8bf235dc4b283d523e10b2e6e18e7c809f52942d3864b09fe22dc0d28189049606fc29d80ef14f2394c4ae8687172e2b2c72c800304520b2c727804f0c2215c4485853d22092b2e45b94a514f225745cb8cdf1bda092c27f8125298606fc29d86690fba255c25a834b1cae17e431f83a907aa3eaa45bd4c3159639546fd8e590c9a0494728824b037e14ec0779285092a083c71f935519be022c71b8ded1c9a3a5447f8901120e231c45088131cae08ac0018303091a22dc7448b96916f220c27687d50d1e29ec53c8d351a9622dc72985fd0736215c1afc41706bd3a562d384ed237a16046acc53d0ec6175a565ccdf1ab22b2c40b8dfb037e092c732935501152b2e125820f045635646fd8125049606fc29d80ef250a3a5409c85c1285a01740fe84cf0cba2b2c40b8e7c959712549318817124220246fb8d9b1c9622643b183a515953a566ac8dfb1d12205c5d24e898496083c0df853b27c6054c701c4cf241e57a26acc1252986092c1078a8d15124d541158d5917424f8c08b93bb1bff535c9eb86c707e93566125820f298637ec74081bf26aa022c7308e3908b214ec11580bf1be604947398139074a16ac6ff8d59285a003402e920f041e08ac7018cbd0be5380e107822b1cc2391c6f980ed1b2e0c6434283030ace47c470182ef242135660928139049606fc29d820f1ab207ea6ffc08b1cc23a0424094831a9e576c9b492b123c61c548eb834123c937ee66f81bf049619a40fe81250a76083c6ac927b19d1356602e8a95a85a08aa27aca9515261aa2092c24b26aa13d46ac8667049606fc29d94a5024a37ec53c86a91bfd13d66ac8667049606fc29d94a5024a37eca6184f515121aa49aa8dff83fa022c04f87dd005218249dc44f59ab213d4333824b037e14eca5281251bf64a141078dff0d521bbc0fe809f00521824a6b863f084638ee3e083f49bff3564333824b037e14ec09586bd0d8a1b2c3678a5526aa29cc6ff8e3b1d1211f440b92669d1329cc135848114061f741448f7f277138ee1358667040645440548289140537fe333844b08aa080c0548a029ab35294a618d59151229e440b8a930fba20649d88a8e9ab3092c0df853b024a37ec3548ce9030f092c9aa81bf0a7604946fd86a9041e08ac0c3862b0c5e4d74af44ce9849606fc29d820f0cd2228c0fe847d19431d841154c519216350c4954c198e7a3f721d6c3ad27052e1e55492bd2a712aa625094ee86270c4c3ee8eb11d2a2e1ca618aa8970f0c4c3178b8719d2) (ReplayFast.packedGroup 6 0x130421386dd05820cb4193803107ce138c17182ed085241246fd854f09a608a446e88e311ca43b4142885d12760a44147871d0012117c229819689c7031489c44c185521b74160832d0e9e0c9c1328031060a0d441a9834f02fe0f9c3cc871b126e237c269854f0aa610a46a5904f02c245ba214c2e3209242fc020815f17f90f9e7f082791f9505fe36e84bf00b210a449a893712760a14359881b11be20dca3a85ff028e35b426a8087010a06c41f387d70eb61544324818d029a212c4288d4302fe15fc33984c10c5110a602c86dd097e1c7438d95cf0eb635b414188dd11ce1f4c142881b107251d4043808503620f9c22f814d083e22ec42744278dee142c01986dd2b9a24cc3ad9466872705f491b42c18062353489b42af80b21bdc15c829284f3012497241998dce36fa062c04525c900ee02292d680633ab419886df06560cd48ab904d00623f94020815f03320bb41ec83cf0f120cf418880c5015e02cc3b0805500c601840f981f90c7e452c74e803b04f63a2415886f705221c6444287ed10f209e420084810852456213dc7ab05810316020915702be0bb418883cf067a0f643c48ead09fe031407682210452564c13d82c5229643041579161274a0b0a188c05f03de02aa162c3752bdd09ee176804104d6018496781ef03f2546c212843329ae536c01440c589fe455c176815f079e0cf41ec87891d5a005c06280bf2be623ac86081ef03e607e41618e89055e452ca8d8349086618fc5e8827a85871eac28f806b0c7e0a1c160d5f1072509ee19e87890e1609ec8a582af85621bdc02d946884f70dcc3d84271808202ccaf984ff0a5203b4708854f09a506661388dfb06620cac8ab8335209a00c47f28ead03323a7401d840304f60abc708915f02be010436f80c128221e7c2b58221098e150c1608279262e0b0c8a5916104d6521c03092cf0e021b8c01494d707e21b4a160c55310fe2204472881d09a61d74283874d22c2459417887ab07b10abe0af80412822159c99f427b82be0104756819d8442030465e80ec83330cac19a8229209900c61958335209a00c43518b5e80df0b6c982403186620cac8ab827100de38440188335209a1b7c0cc82ef05820f640ce81650a12457a0cec0310dbe0f641e8813902aa05940ce90c122be0abc0a38553229623841b9890904f64592160c7890f561ebc8b2915f0e9a58020cec13902aa0594860915f00ae518c0a341999d121e64744827100de384428582c500621b7c0cc854f09a623944a2893b0e361aac3ae41999d120664138806f1c22142c162807106560cd4826833122ae1b7c0ce816522be14d42a98f15079a35a20cec2711c22142c162803100e208a474e819d05ae452c37b80591ce21c6a0cec48907b20f3c267850e833309c40378e110a160b14018832b066a413419891571d5a1fb43fe87f70f321c7c49b88792b0e08a474e8e71080201648ac914b084e0b5c212939880df0cac19a904d0662455c36f8ead033201bc0e8822104523a740ea915b0dd2066c7448799033a4d1c3f68e890062579427f871f062224ec09c8155106e021402b90c0833b120c244840905ae452c37b805925a2222c48d95cf0e36457c27f856925e9066e17787fb09110666114819c80df0cac19a904d16be0cac19a904d009600c419891570dbe3ab40cd84010d464564110806f01821a1402b856721820554076406f884e09bc02584c300e2088406086850ace579427480ed09fe182c0aa80871066216c0cc8179266e4eec99e842500dd066e0258031033609e20cec2c505820abc8b0806b22b5066e43e887f10ba20dc75884ff033a182c0cd84e31d1215a432d46a384e237ec0ea84030582062403881fb17fe561c43f883711ca21f442e803b06560cd4826833122ae1b7c7568ea922c21b8c16d914b00b2021c04086a31c22051c8af87af18861d6c61e8565267d1a8e27f95e50096139c2b486150d46457c2e08c409d5300ec75884ff0a161434754915f0ad25792758c0870012065a708cea9228137ee89e832b22b5353696592e70dd64b946df82a9005601440228eb11a6e37ec5e282cf05c238448b190fb231a35348c9950b22aa099405d84bf0dee01640438831050a206ca3a817d08124b0c8be4e11865a43c48ae916122b6452c2858e1103aa01647bfc8e71072021a758c2a9207234d482d90551f962f1416782e10dba416482590530a161bdc02c81d5010e20cc41c8e9591be246c269875b0e350c461888e950f9213a2756cf8106563e22754d18d0656457274ed45321e13a56826832b20b53a268b0832b232539c649b893b273e20dc0434dbb85da07cc2444b5f845243c2188c3111b760ca45af43118622352c9f78dfb9fe20cb47f24dbba26e0cb48a34d59aa264ad41154311862235641968d778652451a6acc311226e2d7e19a91628cb714348af431196be356432d8d4b25ce0cb43f68129005a01c48c686eb06222f14965950b2326353415482cf0db2455437b80590e3a50240434b5f8cb635643f68d4b025245748b186dd178a4b2c15482cf16bd35666a5865b1ab12d7e8b1916122ba452c708850b0dee2d7a6acc07125ce1bac80c92e506222f1402881fb1aee3564196950b230a43ec8be83ff1889356603881fb22c643c48ad915d22b207542ac83ff1879196e0388d4b0dd6)) (q (ReplayFast.packedGroup 6 0x24d403684ff2bea03b42a7875c80db016c37b80bd067a130c0368295110a222c41088cd062e51fc8a48377227e122c89d86e904de1efc3b8406d8dee1c5c3f682ed08121202035d0bf067a24643bc947f229100163cd805f00961b5c3a78005217e02fc076854f00d601b489a95cf126e247c3ae406d85ae05e2035c2a9057205e489a400580e203bc05e80570286001202fc6d70e9e04e40af815502ca3f8485f9143017a015c3cd8005800a45241ab857924ee017c08740059fc242fc2868041226a0b5c02b80bd1ef23df47bd844b06e61c14a4282a3081210cc2128431085601b489d913f06aa18fc2458641062e224444988ad263220d4423810f021a15dc117806b0d5a1bcc1f78915000a05f442f81dd010501ae02587170fda1ba430a84890452533427340418dee0ae438d9465257d00fe13d803f20924514020914080bf233442440419ef61d3c020822100ab012c9a39410808344e417781e7228601c409c8155217e02f402b80410f121eac8a483570af2043c42488cd0ed61be4114806a8083066c17782290ff61d1c292936a807f017c8b6943f209d0026160832d064e00c40048041007e015402f904f033245c202fc2e1178a09fc82c405580661b743a791392092451417781e72286154c0a388e5128a01541ec8155217e05fc0e8819a80ab1e243ae403f80820024160832d064e00c402a9139209237ec8a2803f21da075402f913505b623f485f817f2286079e3d7816507b105fe02b80330dba14240a3814318ed017e87681d5065a4124193913900661b7425f8059056e017c8a185091efe051a02fd0ed1ef61ebc0b2805f22761efc26f819c80bf0adc0be83ff04ca016420683d5067a0a3444292eb125e0c241f4403f80620154160832d007d015600482c1065a015413c905880ab0b041968199178a34d2020c00905820cb4193804100aa3f9c7e5922f1fdd015617593ef22e1010601882c1064e0cb4004827b0dba1d3c89c90491fc245140af804105e20154297805f058a543411486ef2a29017e0188009228a0b043a786dd064e44e4196904900aa14b48a1855309fe0bc4020815f097e099485f80bd02fe017c05581e7038606f48769487007a44d4269805b11ba206c0be9337227505fe0188009228a0b041939139065a4124178817f02be0f620bfc00900624514160874f0dba0c9c89c832d209201542978f7b0a3e18fc37e90bf0a5a450c178804102be1e243d591490af20d5c11490ed256205fc01e913504e21be446e89190ed50156178804102be3dec25f8265016602bc3b0801900aa01840e090bf045244d445180bd06a243b49588747007a0d043c487ab228645242bc86f90ed62534412800b12620a540be87bb08120fdc89d427b851e3dec89c90491fc24514176804102be0c449d283d9079e0b1414880b3015e018413d896c85231cdc6dd82c2851f0a3c13f92d7008a3f2a147c2e105ce3f9a01fc2292091002601882c1065a353482480090a163f840208507064e44e401f91431ef6067201fc15f02ca3fb2004c2c1065a0c9c0188009007e44e413f904e82ff057c03092cf054a02bc0e19338807f353401f40678572109a01fc0090e161324160832d0062412401f913502f242fc147806702fe0d5c1aa9149290a0f3c215815f02ca37ec7f091430a6a0b34a35417f80ce1c2c26483cf02be05948a185350aa6386a033c0670dba1d3c19e836f06e645243c5817f0aa6450c0b2822922921bc416c82e3052224d2171cfe122921bc438b871b0fda0b3489e8489099e203a16ccf7b00825042148c9190ed105fe36e817f09a50a3e01882c1065a412401f91350dba153c147833d06e645240bf806709a505fe3a7817f11b90a3e2a782c10062002419690490dba1d3c074822907a643b43c4803d2bfd05fe48c82fe82f305541b883ce807f0b04196874f064e099401886f7052200fc7f082b9051e109c95f830506a60d3c0bf403f85221bdc01882c1065a4124004870b02be0f3c16290bf067a01047bd86dd0e9e08a4876803f0a9e504201fc05b017a0a1c25f82650506134c3dd88dd050a206c95f829502f205f401f840907ed0b16020815f017e1d841bc82c50b2603b2148c03105820cb48248067807a14a2004c2c1065a00c40048033007a150c033832d05c60f9a033c32709c63f9a004c2c1065a0c9c018842900121bdc160832d05b200c416083270e9e0cb400480670dee0a4402b86f105521b74824913522920b5c1b98dfb0982051c8a187ad09d305941ea44c191ce20e404381d50a51019e37886f70dba10a414884c1209242fc89a914902aa019c1b8942d0b16450c3cd960089831bdc16c400985820cb41938031001210a689c8279209d0026214800905820cb416c80310852002415486dd05820cb43a79049217e44d40aa806705ae0dc46fd942d0982134c472893b0fe21c72260c575217e1b742a9875b22861c6c2c58935229224643b3442985520a3c36e84bf05820cb41328031017a4afc2148935126e24ec46f883709aa134c2a784c10522015c043881b031a13a41678543a09214a611490ec89d3412c11490ee89830aa41608327006244e48a68d4b05a604e4a398fe688530aa436e87990e350b66167827920950a461488fe3059e3f82148c2d905c644d2147c6dd110a3a5444540098552) (q (ReplayFast.packedGroup 6 0x79e0f38041090109ee3458bb683cf010424481e70006205440b80410896530c6f287e909f64e2c9d88db1101605d46a38cb31bb21254105901c84e313b449585831ba214f498f422f945212f20f3c041086a112c00181e7184e530c6f387e9103220246da938b101637a43bb8cb7092a12b46ee820b274636220f3c04103a212220cdc0fd0bb654c20bdc07900db082cab2404180da0104190406d80da530c02088ed090505e632488b6817b0f74999406d80820aa400188ed00da379c40a880b0fd2368c6f28d3102ea12745218a47288250dc47687e3101a365c36a8da3039236c4a2a83dd23f6490c93c93b70dd2250c8dd923f146a0982036c041101a1d8c40587e90fa223b400182a91032205c6f48a4f14a6369c69894370eee51046c486d50e5e37746f1849d0c86120c0e48db528ba5154920924323f649e44a19285263232dc38f81b90cea0282020c17900da0104a618482808305e4001806d008211dc216842f0336205405e89a3134a309499193b1095e202460d8c1f182e2f943b193c909da082c0858c212556307481882591af616ac59a40bd817a195c95394db092a12bc404817b196a273c9e4417ba69e1624275859d035e05ec2ee93230bd6374c6ed9537170105ee381876309fa006c9e48db31b9a47046ed40bd8006125405e8de1095e202499193b11b5e32c43b18dc91bae082c0d789931752167433e817a817b000c24a80bd0b3a079c0c9883d095e202465a87630eee4c8c2f18caf1956105c65641e7892a3664257880926464ec46c68ca30ec636446ca820b035e264a05ec003092a1a8434d865f03ce36646c884af10124ec46c68ca30ec6365410581af175202f20f3c495032620f419e84af101232ac65a8777195e09645a7813301fe16ac11290bc8337000c6cd8c270336378c32484af1b6a22dc65b419ba69e4a9c275859d095e20246da8cb70b12082c47d8ddc82f3000c036849502f211dc9c59417030e293c5298d9b1bce309c6da8cb71032193c45b8de92792378a0c3c815102e37946cb8c23148e290c65993c9107a377a0bcc06d0006010419e84950896120c0bc8817149e294c259819b030e378c6ee81e717060e940ddc5af036b12f4443926282f301b42418003008212546f38a47148620546f281791b62066c6ef8de71b2e191c24181bf1b46290c52380031e32061c107824b0376372c0f38dd901de2904522833d0552112c5bf81b503e6024c54a41bb849606fc39d808b031213d44aa84c9116a236c30941b58d1e191c2fe83dd0faa13b42d5822f10121d8c2c088ff120222c4463891d10ae2554202848d1b5206d40dd8195061a1c3492b422f8c6a133c34281890a7a25542be89051169079e125820f037e3c64051895d23ee380a0cdc65d041e092c2728d8282f30cf4259406d88fa11e4020806d02f226944d180031846206425a8c2480db112c020847908fa01b40bcc33d254a093c259406d80da000c24a81791032368c05f81b112ae1d8c0cd8dd90f92198c6ef8db107ba255445788b5265e23146a188db24e2106c24686110c460d4433685828337255c5218a472b5505e60bc8a23144212d46d2417f8326105a0bcc1b102fe37943e481791bc105fe0d8810f028e05e634393c2828f1f249ba410f948e4b1a086c6890d2d01b60018a1f143a362c0d8806d1b2e206425a8d9880db255c3ee8a1d143e4a9496084b51b3201b4ad58d9480db01b405ec25916e101b62ce80ff00da364c2ee8d9103424d8c9ac406d81fe14fc9f5824f19450106020847908fa01b43498175021a043c05e89a3134a2642087ca1f143a2642086ca231442264205ec003092a043425889570ef2043c05e820b116e0d9c3e48de101b60ef40bd410d8362187c258810d24e222fc20880a1021f273c4e88990821b255c05eca27144a078a036c041000611f423c8495089601b405e8d971b46308c0d880bf096232cc6d8820b291a186c437861f124d02fe0c987c91bbd02f6001881912ae1de46128db31b3200c432788b70f923782036ca1b143205d440c84b51b0d010602095bf02e90106020806d0006205440b84ad096237946cb8da3196636c41e48779271e4ef407787b306020b741c740839b4632cca008db080db366c001806b9bce206425684b11bd2369c65b8db50a1e06e402fc7d100af20a49e792708083530c2568482806312c465a40098ad21482002c03105820cb402090490012450402580051bf60c9c89c8f7b00ae450c0b2819c80af0cb4824822904420c9c89c8f7b00da3f8402b90bf02aa015202bd0ed005e07541969049064e44e47bd80bd00ae050c03582cd00be45148a486e506ae15e40878685108a159c41a92f509fe020a036c2211ef6057c02a406ba1da01c402b814303aa00bc0fd80811062210c05e832d20920c9c89c8f7b01821a1402a856700d60c0c08785750af2153494d914880d7300c62c83cd0eb6318202fc2b700be0dcc89a405f85520b341e887ab2289010600482c1065a4fc413c9054807f1434020400580120b0419683270062001401f9055251a4b5201fcdbf04fe1bb49474005807e3dec89c90492282012c02f8005228615a4a08400580be012c7bd80051fc20bb4188806b226a018496780af03f2146431f84332a3501ae17683cf058a42fc1ec804b0f361b5c3a7806b127e) (ReplayFast.packedGroup 6 0x205c6c487771bba1a1c3218db5028e1fa49c58cb7021656e430b85a70b4221b46e78dd50e4203a430684c91a71051e3bc9455102e294c52787731032051caa28187114a205c6d38041049a366ca2e844d0f7e45d20c3cda71b12010435c86d5022e366c1fa945d0dd21bac153844d247647e48ef91b9246a49e414492d304c1051e40b8da70ef236246da84990eee37745298a4f0ec618bc31e86390fa2201ca1a8d45196e190c10580a1037219d41198dcf0b3a1684396853109b23752035c007102e020c02089571012505c4068da7092a01ac0a38d89030e16743da83cd086a0a3422a828922a209342594187902e369c24a814724c624846d387e3008236d425981870362309c1288d9b07ea51742269174830f4cbc3e892711b35051e95695751b6a257c65b8dd51bba01d610581b90b4208ca035c007102e255c406808300ea01ac6cd4075902e255c5c180750b3a17043da87b11b9e1cec1e7407592ae205c5c18a531012293c3f186390d0e190c93189230e4201d46ee888f1baa051c9988dce828f1edc2e983cf0f621dbc3954075a4c624b442a8957102e36241d28809282e369c31c863d0c5e010407f814f00e2051c6e7926312461c843438dc3288a062426492970a6e309c39d80750869051e4ab88171b1203fc4908d43140646f2087c45122e9020e0038083021e25ac6f1410f800e000c40b8819149e294c6cd8de9288201ac00188171b36294c3e288191bd21f3452788a5282e369c2268d892882010499a84b328ba0b2c8fc828f06ae438c11e91748107001c0a387c905b1001e0038de712ae020c9c58da3000636c452180411b2e11341ee820f030e3ecc94d810f0566379437d923b0f3248e20c3c08327164cd2003c08300064e2c6d184590082001c6118da31b62365c1ee824b266a45d2003c0832716368c6d88d9707ba000c40a8de5255a05d43ea8459092e291c5218041036249c445c88bf265e231c00388cf091a4c0c25e81930686377c9e4828e8107000c0418271056e379c6598db10936061a041cd97056e379ca0b808284e30adc6f38d9704e2020a147c8091c7648f2138c2b71bce365c6598a47148601043f494170006202c3b1881508ca12b46f2817527621db43b9828f1bb20b6c6e884411bbe191c1618907122609c416e867f1ece4c7c09942718b0609c4336853d1b96183426494e085870b0c6d8427184e223042c042db8fd20adc6f38003102a37949d88dd91966202c2568175051e505c3b18db10a7e0b6c30382dd059a160a16ec4eb09da1c1c3338dca85b71fa415b8de7000620546f293b11bb214fc659880b095a05d414794170eda1d8c6d88a47148622943e68ddf2556372c3928667059a501c2c1859d0b4a13ac29c80a516fd0b3648382c390ea185a15bccb30f92377c6cb8db1056e308c33188b700050b060198d6c856f291c52184b512ae078c0ba8cb30f8e1f0c6db8dd9021623b43ee8041083a1bec00184b3082a54a40f882550436073e1ea81331eca4a6a013c01d004e073ca6d41e780f613b407f85ab029e4df42c0416988ae056651581a0817f3f540508c148083079c3ee8041086a23b44ab80bf08f619a40018159298605a415b83d112820b0c40c8da3058205d2161c0031282361c6d282c185123e4c2598587041e3c6431f929b0e0616443c342b783ce02fc001804102b2530c15889570f061dfc159c7c70f86105410e8a4a8563292440c8a4282d30e24a42415991da255c3ee850f059a1dcc3b693b108f610d496587fb0f8e0c543ee850f000623b42598587294a3c6425a8a191442517c6c2839f051247548cc8159203502fe0f387fb0082079c0b488ed05ba4e2c21682c10562079c16e800327160adc020816911da125422582b30586365c05f8dcb1b6232cc32982c58416186a161c041086a112c40c8dcd196a374c03f81af0d1216cc9e942b3a752308a158c04103ce0adc16d843511da255c16182cd25960acc059811905ba10b43e387fd0f860b14a5a82b11b6e1c0c5b742dd808211fa16dc95711da0ddc1e8816908fe4e2c21682c192ae1dcc3b6844b0f8e1f0c0878147296a1b4c4d18a1d086e273a15bc04103ce05a44ab88ed0f92198c15b82c3059a0b041e8800308fe1db43b9814726124e2c20a8a25139e268c45b8a1c859b10aca4242c3895a11fa160c041086a079c3e38281056601c415b816905820b3461182c318490b360f387c9008205a41668ddf05b30b0c6f042cd83ce01040b482cd1b2e0b0c6cc42cd82d223b424a82cd000611fc41e93a0859b064c2258709278d0b160f3804102d2292452182c39032000a160c7dd0f92043c9d88147261250e425a8013004a09b450c89a3143a28dc51c81ab03261684885911f067e444a15bc7dd0f8e0a043e18957086a0adc287876d0ee617b43d693c10566476c25a801b002602aa15bc7c7050223b4332843508fe12b421583d105661474158c7dd095a10b40018941056105a647687dd086a1984960800302d24c8c2f583d9129e1fec3e3828108fe10b421582b30a3a0ac631f8fad1f1a0ac47c941698ff64a94960816911da255c3e3828108fe12b421582b707a20aca15bc5ef0f5a02cc15942a190a612f214ac19329c50a460df824b0a76083c65081fc851f03bc07d810b16fe37643bb9386851b0a84a4287e71011)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26343ee88ed12ae0fbc0138aeb095a4c8ca1d43e98c9222dc960859d0cc23f7c105849b035e07441b287dd11da255c013876312fa12b41188bcd287614fc1f441e3898e181434281e304364a920f1c9d908c61f244f788ed092a1f7436486cd0da21b0c35d821d13e627dc2878af5036a078c1cc89d4873f0e7c32483f7916e2a321f7c1af01fa2a9a1f4c2bb141e0f9e33092f687a717b4984439f8f922c521c7c4af11d90de6476823b25490dce1ee849724650dc63f0835486cb0d944e08ad506e22c2432788171622529447687c9157227ac54084950bae2c121b8c36513822b541b78b11102a2c34a52871326462ae44f5898b04ee2ba21b7d2a5051f131c302828e86d7178ca53436586ca2b5440b881916222c343ee94a5218a55121b2d4c316110d5633094da86a7072ca6d434f8d9a1b4435d86c90d8608721a2c3d5052e0f621a1d06521060cac854434188d64f0a020c1af00810c5e1b8919a85cf0b9c96b413d827a3f2a18ac4ed099614fc48893850af90c4613991b885ff518489642f7837e3142171c4ab0b8d0b7629c853509b64cf214ac07b05290aee3f0847905750b6e25893fa85b306c41ee88948597132c4a342c3823e57b215dc6612b650ade05480b4856706fc78c42b180f619440d785d10fe2035214ac46305290a76231819326d905d632992ec81af2454485955081ab03f42d584ed035e40440d040bf8b56174204dd43d25c90106329807b0ba1001e001800703c6010405f8fdf29821c4c12c862f2ae64f6c40488a901aa0ddc3c18389008249cc06b82fd01360bda06bc041086a4b2c15d40d589663f7c317863129a649d4389943b04b24f6c31595d129860354906868501ae50843c340d78d821c1495a844481ab096400b800f268902fe00394c3017e1abc454862d041e093c31586310cae1a14350853b26ba15942a2878f045502fe00394c303c60a746138b83196e0ac46ee80fd01aa373c3298175056602fc6f440d583c60ac46ee80fd000e530c61381af149a294438893231baa37a429f85a5077a4fac3e887e91b4e36f46da84572aee4e34a9b820b10de217c30e84f12a5a549411888bb08b6035c06a8421083e51bc1f294e88563001c0f1952b1bd205d49458dce82eb078c00394c3184e06bc34985c31b6a3f54437887124b621440d085c908ae05d4a6f8da6853b001ca618815053a0ac415b8c25170232d403d838b1b650ade40a829d0562001ca61952b16f6307c657807b071636b2158c00705624c8ca958dc68563001c6e6928b1bb50a7640a8007053a0adc15882c31b9a1c445c088151ba614fc00394c3184a06bc2d293eb0fd20c4c6d9938f1b310b0e00394c3264628cc5188c1b0caa36446d588b7271e37246d093c9282d0ac62ba80fd05610ade65a932319550a762ba8815000e530c349829d056203fc07e8175196a2f94a6f850f00f632943e88ca71946088c0d8930124e10ac65a7877516e22dd4a6f940116e50a762768651102a001ca61829d17022cd45a78b7116ea22dc7ea898d10e2195c99082b0853b194440a82b3056e0c4c65a87d5053a55da15bc2b30b56194434780072986010405f8be5194a11c403d87d5036255146538ca311d21f8c1ee83f51f6102fe2d584ed000e530c05f88712642363c2be867b1af618bc3e892f7285e06bc60e40bfaaee02fc6ce42b38b5613b400394c30d26537ca0b81750ec61604483887510aa539c03d8be50c2e305a158c0070d364bdc2ce93e116f10a760dc942e83c7001c96080410cc21f7440089570f5223b424a87c90006530c35781e3196a30946f0883d1b31078e00394c311da125402087c30f92255c33087dd10021b8c00181e305620acc6db829c8567268c51e883d14390ac651f8a1f107a269214ec1e3000e19843578fdf258201043ee880112ae1ea435f92a500061a4c4c8841502ea0f5409987750ea60e9c7b2828f84361a120f1c0070cc21abc7ef94c3258201043ee880112ae1ea43e186e300061a4c5f289cf13a22d3c65181e31b6e0ef4231817507aa04cc65780ff21bd0a3697e95ae81131914265859f09da0222138c36b2bad09862dd8232830f4a0439b87e10386110c14e935704aa1a9a0a3d3570889023607e80f72b7a2bc2041d32f24e101ae7f5947b22a100c636087eb07f2110a003c003000e206403588171bd223b40418cb5095e00c440c8db31b4a010499a8d9907ba11341269174810701ac003881901060ac40a38d870062205c6f488ed092a255c3ee8a4b0c8601043e387c31b3236dc41e8ddb184a56e420e859d0b421bec6e982b30ea615bc113808c828f205c40c8de914962642018c007102e20640358de912ae1d8c47687dd1702051c01887852b82376a0a3c007103201ac5c088171bd2255c3b188ed0562020c6c383d5127a051c6ed87810efa0aca0a3cb81092a1f7402085af01fe57049318cb5124224b425788991a86215418983650b02053c1a2828709da01c421a8dcd0e7a0bf2035c007102e020c03587630eee1de40c38ddd1b12051c5c185af01fe0e949318921125a350c42a8581280e15fc0a684ed1baa14f406895bb1b9d061e00380830c8601ac3bb8779030e1f7402084b7096a286450e8a391462169c3ee86431b8656dcadc8189134633a44e741878fba286ca528af5147656e44e841478ef2) (ReplayFast.packedGroup 6 0x25cc4d089bd0b560ec424d80fd01b254b21aec023003a093c357862f0c6234f41cf4357931203544f3434d89da2c044ce89fb0b3e05fa166c17b059a1c4c4c342cd82f602c41b2836b11522b9c4f18007054b1694129c49b041603f406c83b12a59067624c94ec82f7529405880b706ca06740bd8365016e02c40ce8817132e2bb44f994b309da2bec29f859f04a6042c53584fb154a5004546425393e60d94166857c833b067440b8aed13e6194427685ab0936082c07e82351af61f443f494b1285d067659589fb15e616bc24d808c82f72cac4fd899d15e6192c10585a729662c0429f8689021a3ffc4908a71257613ec9328aac8163529405840f78cbe1aba055c0ab0a6502c64f0820b0162261405b8ae506ca005430280f715ba1934814819c81ef02dc57280f7141a02c44c2836501fa109432a847302f502c607b8a0d016e2b941b280150d861aec00e82a515ba094c4f0825b136e11cc0d794c1159a1d14058871500fe407c243871315c2116ca6f8a5e84a7094c5068ae50986005436186bb003a096c26b93db02b626dc56687450162165438a807f204d0a9605b8ae50d2603dc1b2848b15ca0a944f0834d159a13b432694b315a2043449092bb1a8602848c7958b15390d3615289e1141a2b94a5b85ed136e0bec23994b315a21a242d09181111a121c27d8a5e854b283457286c3003a0d3456694b70bda26dc23994b327164ab45688a9d054a121c52f85a127890d3635d86c309fe1d145068ae50e2a00749c592ad153a0a9452f828908ba12048f240f7816e2b941b284c301ee261422189b704b62b7432684c11fb62b342d394b315a21a2469994b315a2130c7ed8acd09da0f3495d8d43231e52fc3b19417153a0d3495680a113c10d3636480230d86007452f831d054e0d741a683572399130605b8ae501ee261422189b704b6122ea4d8ae0888703dc4c280b706ca110c570848b0e262b72245c4c315c23f6c5668ae50caa169cac78ad10d1252944f0888d0d2e297c49092bb09f65682221c0f7130a02dc26186c90d9a1b4436186bb0f12110c10e91b52a322b3412c95d127b616548c5445b841655a2221c78901ee261405b8ae50e1e2b348da949a81ef02dc572836501ee2b8422194c3136e131c30286850b62005400e8c0b05622b3410d84cc888703dc57080b729362b92212d4c3136d08c626184c5084903de07b823115b9109632f85e925c505fe105817e84630d9400a84c70c0a0074991836b0d0a2b34568820709da16aca618c0b136e05fe0d794e481ef0d940bf926b159a13b42d784c70c0a529434289e1040e03f407b8d7b2ba61fa454e417f827208c41b285af098613144db92b702fe2484038807b1a862b3439d85370a6a18bc2ef8ad10a7e143c4048a5f0ec603fc2bf4231802a1814344819d95a2529c0ce944882ff26dc1b285af016e2b9495b8921124a496c1118a9d0fd20d94089938b13c102de11880b715ba05fc05b836512ae1d8c3ee95c1293e4b2220fc20b2a110d5627685a70d2905fe11880b70d921b3436886c30d76261421280b706aa2b3420f89b706ca2b443e4895715b229ec3b1817e86ab02dc11886c90d9a1b4436186bb06a910de26184c723390d561e9835488672484086442f843e1a1220fc42f083e19a411880b706ca1b2436686d100461b0c35d801d130a10cc4f081bf29b63c64125928502620dd41c6821d15c21ecc3348015003a1fe439c8737015e080a219cadd0b5e130c10581b9094a08cc7f98ad8885f19a405b8605098a1c1c54e441f846202dc20f83648857100c8ba4427a372485c19191f8883f1b2436686d10d861aec20f8add0f922b6436486cd0da21b0c35d821d2b1e2b442ca842712165112213cd43086224aa212c21d2b1d107e56682b506ab08745704231a98602dc11887ff13c108c605b836506aa4b042ce89b70462036c4c24231835e14fc105843104610d5610580b706ca107c07e8ad107ce26dc57081af0b6236e4438932110a21c441aa441f95a21984215898486ab2b34276807b0b021e5c0a740b786ca02dc1aa84250936082c20f8661085e109c4d792c10fc20dc42ce81ad1fbe25cc07e8435086626f221ac53f27d510ce38889b9175210c63b18956885f0d5420f94c3081219843ee80268857179434d4427a986107e1aa841f016e271c36686c90da21b0c35d8427043a2c9a1aac41f016e0fa41aa89c685ef094417b4425883e27cc05b94c31341107ea52841f084a10aa213c6690c0a1314213442b8cd21814262881913ee109e3ee87072a891096a52841f0936082c40c8427084a08cc214c1ad2979109e1b2859d0b4e16bc57a8aef29422662212c4c50c0a19a438387dd2a8a0de220fc0b7294a2684105849b06ca107c3e489c30c8608cc3ee88ed037256e44d784ad1351107e1b285ad15ea272a1f4c1bf297902dea5280b6873f04c429d43798f922c6a1aac7dd06f20d520f1c5e9261102de0f18fd525762484105849b035e0d9436486cd0da21b0c35d83e9043a1f24a5d839f021a1f2405b8afd083e2be205bc4c30f92131c05b8425296603a458d91030ad910963e48999131a107e57a8232816f0d94011801d027216bc07e808d016e04bc93190cb15d6177c58d410d8b4204321f4d2c10b3a19847ef81e31faa21c4428886f24b60d940e887c907d2)) (q (ReplayFast.packedGroup 6 0x3e2c33f92d51f3a15c47d08559180d0e4e30186090c6e18ac02682e58356089410140819f22016401680871f2e051416381d5010220c42948f9907fe0e4a149c52f03323e2a043c52f1f164b2c2a88f490a5e3e2c9738f6d005e0aa416782e105ca3e447cd8f9f00b21bdc2af8f9d0a16021c41882850526102420692c31f31157e29793f11f15154629793ef1f15153630386030dc61fec3e745438ab23e82297c52f1eaa14d61138f808a5f3e8419a80068a53181c30483f88a4b0c9c92c903e8a43559c9b7832524111476ab392288a1314241978333064a46b2284c4ff20de0c8c84644ff864e0cc482f44f5865e0ccc7c744f18ab23f12275c46d1aa5138e2ab8fc6825b180c3424023803a008c09644df8c8a4cc226bc23d06ea12ac404815d06ea2dac3bb83d489ab118c2328c9685430a84a7344d3aabe17ea260d417096512ae3f484b2891f123c1d283bd1c5d123e5c683a717bd122e6db895684334b2426182192989121e28584d488e739fc1398d7088bb2f7440f4443849635f221bc24d2ba90006019800081131a2c04440ab8ca602aa046c5ab011910d63f48bce88670fbc25a443184aa2db2118c0fd12a10246118809086e318241b8442b9e365372214c42307e90b9e02282e6884b4d9c01343f7a926009a1f7d4a9004d0f4e1d2839b0005077e32981de87871d54a9142f3876a157a029c2f300a50e7e32e8d3e87171fa4a6c43718c6e52e21b5c68b11f10d96abc958886bb1a0caac435ba186575c8ab43578fbe1c0420e408783aa021a0c2c185201d0d4e198833320910b368e1833320c90aee8c885592311027e333809f03f9078e200842a83b71e14408417b89621e1440640d78216128411a40b78c8e17f434784ed01ad02ae2d581da804f02dc01380ab06ca2ac40f18ac1102a2b14991871302f5078e0558ab1102e009a0bdd4c3156626042d582b1136502dea5280b681ef1f540d88914816f02ac4ee402782f602ac4ee802701562ac2013c0f7016e02ac1b2802706e243140d689b3059a2b141f381e309f60aec55a8ab314b62824276859f0ca6042c236807f114d0b3686289b30cc20b347ef8980859b1f8407e85b1077a044c425814f00f201ec50485231565009e07b817b016e19843ee94c3004d0926002917282f702dc3ff80f781562b0405b817b04920b3405583650d261b2436686d10d861aec13a8ab307a603da13ac5a1086209d2166c0ab15690ad6325892b1a8610ca124c17b016e529415a801d004604bc124869301560d9426184c5059a17cc33287370a6e01c41a980fd13b90d4e4ee87c90b5e2af49318921125a176c42a8763029e0e543d942cd89861f242d7930913ba03f48748ab5157a132c55942b58d2602ac36486cd0da21b0c35d80f6849302ac4c0417b816e1a4c05586c90d9a1b4436186bb01ee05ec055898106ca09245584291800a3fc2124ca27059a2acc26183b1049206241a9912b13662af4334868706ae2774377847d0521092615a87c9157a1a1c12489b306ae0fa44ee4357885225a2124c9211a864aec27685af281a092410789dc856b16bc93182b48493192c2d781db13ba2494496925b10aa05d43a487db035a2a6407780ff049212ac52d4353898606248958abd032629da166c5df26110ad63e48abc82f702ac36686d10d761a4c36486c3296603de10e8ac481db458c8aa8351067e43340aa9172816f02ac56440b186064302055c2cd015605ec07680b106ca0d5c05b813901ee08b415a95a306a50ad607e84c3098a197c2668257102a272c3f4838b035e01c4299859d0bba10d457e40b7859a02ac0bd80ed016202dc15a4357815605ec05880f7102a0c4ca008a9081ef0b3405580ed06ae27dc07b8b2686af02c440a817a856b20544cc91b5164d08c60748436815702c40bd8817046205ec07680b1016e0ad405589c706ae130c32a900313e6126c105955d03120f0ca9e435781da0ad4055823127160d4e07683530cb22c5405889c702f619541fb89f286a702c44e3899702f611c41b28023003a1fa41a994db13e60974097849b01fa431c21690c8856b08c4ad180ec846305ec07680b106ca0b341ab919724d60ad45528a13132e0edc118812713e508c6011801d037e4a141188f1886af02ac55289c7091e0d5c4cb85ed09861314a5289f32a8a0e2c31793d886af125ca5289f3148e082c07e83b1045d02aea6080aa846312c409840ab89860054262801d0cbe08c42f480aa859b05ec40b80b082f702c405b80ed06ca54f40bd8b2b059a273432c86c90d9a1b0c35d9323236a2cbc933899d08c60ef435789fb069f126c1a6c20b01fa08ba0bdc17b059b130c7f9417b8d26130c26389cd0c9e0a3ca708b01021a529449089fb25763f52076c17b016e03b4058828f869e2cbc40b8b2682f703b405880b702f62bcc40a8aee82f702c4076817b016e5744a9e417b804600740bd828f0c5a04c2147c24f06b614ea0bdd4c3016e0d940bd89cd102a272a0bdc17b1faa21bc438925b10a20a3c4ce881513310a3e2d583ee82f727ec40a89f681db02c405b8365002a131c3028023003a05ec1668713298602b41ae836b01da001c3428207073e0d342388357084a25dc03d80d9051e3f2a212c59f08e2194c26386050d0a081c27684c3093605fcaae8189298a2634912897c873f) (ReplayFast.packedGroup 6 0x17562ea900a8283092c8fb40418b56010209ecfd91976050409e47b788ca11c45f44769a6421da23d4c7851db51c66258932487730ee438c83ab1bd11e6e07d822e8b2316441ba90a48f2f578c7524793a806138a1aac64b06a91da629f87688f1f1d8c2c144e3837e094410b84e28f07131426386728eff0c0c6f34031806251f21b3c49f06cd0a6624d876e839b073414c84448ef7029c9a94775a72e24aa3b8c1e50cd252ac25a476fa756118c439476b88c638e23b4c59f26150c56322859f06291d9e66e846317f51d8631784488e03118438047598146551a22ac3fb08a9101e2038d5708c238e23a9c7e1168d1d3639a84448e8f360466944d98ae615bc26c94128e8b172c98947358c7e0d2443b472d87aa10d418190d68e570c0c1cc83ec8e4b14fc2d08ffe8e3f1ddc5b24719877235d238bc4cb1a2111561d584548e0b1c1440640e189da167c07041db83b63a2c24e8e0a8e1b1c341d283b11b111c365c883991705091e08584ed0b5235ea0e9c5a903a5076e24c84971c0104ae25881db025618f41234709a17644341a89108837b00640de8d9e882f3b1c76c84171da11c1e620844d189d0d56085835501ad0fde26383f68e0b1ddc0134701875612f2372c6c10dc91be63c280271295115622a84bc8de751b473a46f1847a3e0a310c40d22cd101e22a844d1a9d020e1ee8955080e22bc310861f01051bb6aec8e388dcb1b1c3c345cf823e173a36ac53f021635ec31293ea829f01ec2d5814e8d7f21a447946b98a8e1d620e0c1c104051ab62d285b71e2d04962e1865300f603f409280408a2703f427685ab1af504963c985c309da049448089071106215428987a5029d1aae00380cb0d470c0c30a4699828a45a233ec67d1c251a5640c8ee083a7042c0e9467d903238aa33ac6790b0519ce2cd8026887b10f477c45e9849e1a82158c5ab056110f621e8d150bd222a479445e995f22bdc40b88191e5a12d4795443d887a3ca433e843d1e522be457b8817096a3cb221ec43d1e5619cc79686610cea1f7438992c1131a2df44fe85e88ceb19cc43d8f2c8ce710f47958673298631fa21ec43d102a3cb221ec0db131a19d474f94c3087a31fa33ac67518fe1a547968673102a3caa2f4cc7f2a563c9c06a8f130bd24b0234ac409045a2be457b8fa28ceb530c79488171e5a19d433ec8191e5519d624f895705921d8c1188f268ce711c40d7822d1d9e3f54437925b102e3ca4991843d1e2655140d0862f1fbe263221ec1af0642537c24a8e1f282e3b3c3b1820b087a3caca9593231e4e3c4c5d48713131910f67ea92bb119e0e9c7348463097910ee1c3919a851b10ec21e828c8acf159c2754663865a408232dc65b08c61134600465b9aaa1144602456786ca118c2308c108687159c90483430652470a275c365188a13ac72c41f983f22e7a1f1d063235e0ccc8df40e781ce029433383e32a7e534232cc0590dee506a087c3dd021d137e34584de8be717cc88045ff8af2001a1cbc273072d17262ff85c88c5b030ca4c4629800a46122e4c5c92361187632e809a83031f9422381812561185e002861522e60c8c8a34615800a458a1a9c61506a6451c197905a8c2b44e4ac0904e8af314242bc40cb8632575c06582408c030ccc8f445218a420c9419691228a43410419390468a3b148428e45798af2180419a8bd88c034184195907e8bff52bc8d28327238517ce2ca8327220d17be198946105ff44a417f45eb8662427c1fe90a88bcb17942f591190802485a2f5c40307fa445a2f2d1b1224e44022efc3331f4d171e29485c6859b0b348d845dd8f861f1c39c94968bb723c418d83192842032c09645d785aa4bba00fc3f5266e1b1c00f831e8ba30cac89145c9a95a47aa2e3c1850d09165688a910d066243fa2c8c77b2629162629f836a8b034d4434f457f88a64cb204cc09903f515f610793be8af314248db91f5065242621b9c44d06e515de48695028adb34dc69a44a98e6a49b222ecbdd08ba15b425184a919d915b67428ce08ad315a42b691a7065a419a2b6c335065642122b4d0ad238a0ca4905456786860cb419a91a488531efc21445118ca6220c92d86990a21057631f815d000e3e24002855f870a20222a8c3291f1d14362868e151c5e20547184543800a416c6bb91628a1b143470b88171c65143640988191c310aee15d905686fb484c8588329239100be02c89330a1a00bc1be45058c0214143218649192914e60f28aa287ef131401383f700461ddc2cd44f18c6213c2008c011015d14d699d8e35199914beaab8b85077a37d2278c6e31001138e9a081fc8727206418942d3891a23144674129825213c47e442c78702575a149c6070c0a3fea094c55509c5021e169947c800314bc7c5800105d614bc7c580010c0e180c31a862b0dd60b9c40087ce800300047cd854d1f3e14d42978f8b1e9218cc31593f11f3a14dc2858f9d1eaa021c7cb867f1f4215c41998dc48103370438d40018a5e3e2c00082791ea900060408f9f1e9214bc7c5844b07263db40ea862b0c6e08040438f970c0618cc0a2800102524bcc29c85df0bc23e843ce8b4a8003021c7cb8f49028a02047cf852f1f16112c1c98f6d03aa0b1c7ce8543000102067a4852f1f16112c1c98f6d03aa18ac31b8201010e3e5c16382931eaa020416a8f550a5e))) (q (q (ReplayFast.packedGroup 6 0x1f243b1849505c6075c7618e5d02f23c5a0ebc1af11da12544ab87630fba0ef407e811303364fac467890b0cf619b425e876f03aa075c3088e5e85c734246688d0b08c619240c984bd119e23444698d430e42496c0ee8625123a15ea0b4c131008205a440a8627029e0b8c0928f371dba05e473b42e3877a348c67c87f3123e3324a6f8cea82d304c40208711102a34447658e65029e05e478f414fa69e056c32b821b044a04b42b1861882631abc318820f049e090c120800d00820ef43c4813100f612147f341318d5e18c4107824f0486125412080ef0cc2195c2f485cb0b3a00341de87110ed612f446a8851029a03441158c8d12b604c4171848311e50106388882b029e05a47798d030c4e3c1406a82b10082112c788870b0cc24bea0b4c14f10561c440b492c10cc21f742e5892f035e24c43208e7508c6068442f92bb1faa3b6a498c7c903b124be388892f1a1d190606a89ff008105a60a7882b0e22001c1d88641125e06bc0b48313064212540ac846308e23a0a497c007076233dc48f831329be505c66383d528aa1d8c18181e722ae0004690821b26b919067318d0f1d920a66105829882d306bc24f816883b324bc687414f90561c441f385e320624bdca95934f044a18bc32081d9068201ec498850f029e1adc47e806d1d6d24c667f8d01199e16ac0c9850f02661adc85e434199f63bd47768eef1c9a06bc1a0846b032619c49b6927d2a11053e158814f0a1e0f4c70c41d9a5ee18bca9583e703b206bc498880b000e12541d8814f02b2118c2388e769263076438883e725ee18bc3b5880b0a1e001c24a83b1097a233c95d8fd52b4e03ec70241d98e2220ac1f385e320624bdc3178225044e4d3ca958767126201ec4058007092a15cc1d884bd0992234c92d851103b216ac68e819319a924c66858cd11a12064c404850f19de001ca2a8133198203fc18190b8829f03f42d58113029d24be7318f1d02f23b22496c19308c62a12493ca2b0539053e425814e905717a4357824f041e18c41208243096218bc2f180070abe0f549bd85650ad91fce1d4876503cd189e2e593df0d41077e0ef882b0c4e1fca491d4df0d6d247e22b81b1092e0562150c0ff0541247633686108d3b1924983400d849e1a7400641c7a9a651c40e3491984160d9a48ac2290d4d2256a14871c890b0dd41ea41ff838611dc0ff405d890645fa006c20f001a0074242400d841e121444a800d0036017443c45d18ba2346a484ce4f08d63bfa47ecf0708d63942474c8e9167d1a6634c8c6e91d754cc92f48e9972e11ac5e548e79a0a11ac66746999e2211ac72b4123849e1a64475839507aa09c4474812311ce4a0a47dc193208d23e67d784f51ec523a609c88e907aa1a62479c69906ea23ae7f590530276431a474d16906d218a2473c20f04560d0c134804d253d1a667f5869920a523961fd95a691c71f549d945d19a4617449ee48e184d215e246ec65529f1236e3ea81b124dd23367378e651b1e39da331c6631fa5230611485428cc7198c80448b796c6348c2d58d10916b2f2c77a85b71dfd22be7e68fd706563f3a456c5b91781229e3f4937e890f00cc24343c38c0e0f0a43ec785004e09b443e421184221a12448c891114e204cae448a7978e20545f0418383064cda452c3691019225600b9360815f1ce439b80ae851f08741478ae0912718dc1004025802600940d5489197922f8c40b8bde910f221c4488815103235ca448cd71102e35d2446c63d0839021602c8084910f35946b188131acd220e4ab837711d916462c893130c7234ba339c6cd098e1be4339488183e6107243fc3650ace119c638487d87064c923dbc0b902761eda1bcc379158a2b8454889cb02f227da43dcefd17923af46818f050416549a43cd29f0a7521deaad87b890eb191c2ae4869a8ca24ca0e3c1c70889014602480510ae10196097806525fd0e0612c93da817b06e405e4085805a0212063c381018d0196032812e8ce7131433945558f5a0f521b6c36d2089141e28385550db24b723dbc6d70ab2304a3b3c7b70ecd1dae61d89628e0f1c1c22b876a90bb192414e473b814e3f6c39d942a90b72cfc632807d180921565f885b717dd1dfe59b810b16891c5e94a8b308d6f1adca4080fb02162f0a35bcb5719fe03fc65f45f38bda039ca0f45d19a361c5c693459599fe4a2c67d452b8326192429542ab85561a122b7cee70efe38c22b5cbf117ea132c5f7404b91e215ac2b7804b09ce1adc1a343238be6165419185d090a7522467e48499aca0c4c9af8e16908f001487d417580f6194c441925b02e921161999052908700ec96b804d03f50d2e1ab834a90730ff484748358a7a32a233ac67516d201fc5df467580f601e46b041759f7e05d2249c675092520ce0b1815f03f90e9e6f983a71cfd20c607d80fd1c4520961d2879a900b0e641d88b66861f2014187849290430c0c1f6451b8a361cfa40fcc490996312a408c81517f1201e40a8c608ffb2054724476981ae042c3b488708ff3205462147f7902a2d2a0f8c1e503e113fe19984fe890f1b64243457d849a15f2278c63d09e1002602580088fcb1dcc3b68777004e1b4a3edc9570eda1dcc16480270829061e23d8186894b00b47a140bd894a02f23e9c649244919ae3ee866a8f7710949f940f78caa03da0bfc5a502fd) (ReplayFast.packedGroup 6 0x4964ab876311da12540138007076210f4092883d1cce29f472180fd1322082c7468dee824b009c09c88a91a26334c4f28193132204cc66183d501fe42ea036c65f0d3616742668227044a4a2c9918007076204e400188a929860fec06c806d075220542538463053204940c98ee2894f39dc1298e4a8753001c06c83b102720ea426a8299024a064c77043a99c92126c1d4406d800e000ca6188a907624c8c1fd80d9099a089c11281390ece01b420f81250326121640a8d26824b4104821812507a9107e40a8cdc80db34b46928cdb2b36064c0d8904100da0c4a1fdc43d02d20fec20f8299102a3b5220fc8151cdd0fee40a8d1a87cf343c692829519b50ea673a81d71b310e061768800854301eca958d1d08c613ec6798381198a126415040b78fde02da1c0c295074a33121a6ce5b19a62e6c61e82b11ccd090e1218b9680830104279434189362eb20acc4cb0d16056218ac2eb0af10b1e3ba8fd4858b5154406429da8aa15e2146c1231695093e5ac81791765091e72b8f09032631ba121cc39199e39340bf8e5083bf213439084de83af03f49c6884b039f0364acb419b8ca61afc48841518ca605420bfc07b09da03f40bf83151d7105d65da8b5b02f22e6a0b4ce6d1a3205e4769415989da23d20a8c68b0326132c9b2829c829f197c99186af1e12395cace8d02826b18940d0412f82ea213c089c07b02a1012e24a84bc8007530c001404187f607aa006c69103721f5409a80a080070e043888003001a260c59f8bbf00824b0433083e70b961abc5e48bc316ae06bc5d8845b02b22e22020c003001a2cfc388862717622e5c4748bc3029e26340c980411792560c3888bbf17961c3c4748b97167e012c5ab81af2802116c5d394df1711012e127938b0906460a020c711177e194c2f192f70bd218bc5ab82c5092a129c6978b88801b000c388800d258219841f385cb0d5e01044b88b4116962d145988b3d16722cd410583b306ce2cec3f08159048e2cda020c00d0cc21abc1f380030f92001c4c6864902460ecc4768495008206bc0258463124d012e96085cb0e222e645ce897b172a056422d8b84808323b4330869f044a1f244c686af2582172c1f3871112ea2d4c0ac8193026612cc21a83d516a23dbc1468708801b000c388800d169a189c0038b3d00822cc4105849b029e20545a585e320624bdc113862f0ae6012c287880925e62cdc3bf87630a123a32020c5e90bc61fda006c0030082053c4c6800d029e263423888150226048e5dd8ba302f22d82089c14f131a192400387110bc640c497b82270c5e15cc025880b09924bcc24a8509097a233c46892bb0e421834309867103264eac5a9406da9be0f52020c5e90d5e093c107938b0bc618ac31882430a76001cab68483058e121434285650a3900365de8b6302f22e92001c711008200346328003258219842ce85cb0d5e31a45f680fd09da1f7462a820b1af5000e3888041001a3194638806d0f121c3c0898bed0c4e31a407e958318aa30e4001938f188e537c6148133086a0c0c86e41138e2201040068c6518e201b438787890d5e093c107938b0c62090c29d84b118520ea4ac188eb09061214913406d8e2201040068c6518de178c97b85e90c5e2fb43138c6900da3152006c0410e22048c3c483bd0c4e001caaa800d0ffe23b44ab84950ec6066c0898c5b137e082c0ac81691859044e4ab876311da12543ee87ff0cc2001c31383bd0f1203f408988cf1096254c25e814d08964bec38587a7065a0cd40e7801b004209a4136812f219d073e4ab866125f61bec952821b0ffe189c0138159039e10520cdc8ed0ffe001c313899f17d6056409984b30e2e1cb45f341598c4e009c4c8400d82461c440208627077a003440a8c7b18c6322c5fd820b093603f4289822f0fd255b2092d4df0905048e02087110c4e048c00383b10c4e0104006812519122fe46308c4301fa082c24d84d5045d049600680070762053c31380410e22178c81892f7044e18bc025880b1012143c24a876302660494098815918b630b41058169a53a3a320acc5ab01fa43ac81b832d21b504c663a8c570ed60d32092c13317d62fbc5f9871717ce16ac802412387ce1ffc3ee8c79191231845fc806d8416144a006c627004e001c2f486af041e00349c585e326f655b4241856502450106020813102b2000c1da8627029e0d0403d85c300da23b44ab84950ec605a40cd81af03ad01b62e1807b0ca6077c0928f071d6e394447e940100da248c74841df8ca6341467f88e7199e3404387819303bd0d063888cfb1d6639347768eef035e107c07e85b10c92064c43683410e421f7448e93ea85c712b499241d79ca23adc78094fd0d3905a60138cff13be1fcc4c88cbe82b304c402087890bd21abc127820f001a18ac31786310cc20904121815900f6000c1638485076a401c80a832b0f321e347fb9013202e1b9c37d851a82b31abc318824f0c5e04c438894c91d661aac706413180820ef40988169258219842ce85cb0d3e009c11381d700f623b43e4849505c606bc09281590896118c97d8a7f13221c2c1af8df085c723b424a807b077a0b8c66a892d1a390b8e476849512ae1d8c03d83bd09da1fcc1718463097a233c4698d430a2220d42bd42e3999a32e448f94df1995075e96085cb0b3a0ef4388895711da)) (q (ReplayFast.packedGroup 6 0x16042ce84950ec6046c7808eef1d72116c4958e131202537c45d88db1d25046e2358655035e1a440c988dd1216243c6a192af0236132c38793d10a01046e3458eb31dda49a408d413188d62efc4c685b50e1e1a2c0c994050c464d0a044c46b29862f2478482471de649d42808f050fde0222097cb971c9a394c72b825924ea16d43ad85811ca21d8c0ac4125a9822e5c4c6959b1795044e5ab8d031a0a3404a60927519f633fc387808881ab22a47278efd178233f477f843d12123ad4a6092750d2206bc0c98eeb1dee140422d87d51c1e537c74740b7915204e405b80d901aa04940898e591e163bd445a8f110326132c1da812e822706bc06c8131076a1d6c0a7846b2b3e06849b18112829f16f472685611ca504c6784959b1cad049632f928b0d3616740928f0702463c42092c65f0d36167494581af029e048c728959b1e01048e1da80d901fa14fc0a682f3109619c451740d581b2333c6818d051a0216f43ad8655032621942b0853f0b2902de7278cfd1dfe10f44848eb50caa064c10594010c364f5474740ab801a001c00188a929861c4ca959323004e02ac05b8c67167e31c46328c6918d6036432385b7284d02de06a8bbf17822f0c5ab898d179606bc05b808881ab048c12180d9024a0354783817f1de903560d7846b2b3e566c06a8f00824b048c67f8cfb1a02214c2d286530ab9048e67e8eff1dd60ac477b400d800e530c006934f02b6195cae8809b0436089c3e4812d11e215e4025806da9be1554a0b404b890655b41a1400d800e530c001800d009601b409180db12ae25cc5a58b4312e22cf44c88b3707aa5154a4e4123a98604c40918259298249d435085810b3a1d8c092875b102a324463d81591915049664b8c79191e4aac6444123969620545a6406d9152530c389952b264626345a08973168625c45a284b5169a4aac04487630e161c5440684c10f660f24599404b801a001ca61800302720ec4036804b25824a9447689570f8e167410d8227092a4b243e1812301b204940eb81510b0a1e1434283d51ead054609c8007137e0ea464441258272001c4548bf9133e0ea2091c9570ec623b424a88a917e226ec62c848b1322082c63e8c2b01fa3a32025c0070762000c45494c3009604c406c8123024a082c0a8836702d216f440a8b8718a6537c619416998f20c4c2db94df170e30c20a8c7f9188904c664188151901012e00383b1000622a4a61865f25161a6c025859d0246049424d81d7191620546444125900e318a091c81117f501b60068007000622a4a61952b2646009c05583b1009603640368123024a16dc0988c8504a63172098c5b701b20ec432284cb0262126c10581d703be54b41b38b87075a03bc6268c2d07223022098c55d18b5049662b849b0261048e61f82a5186d01b65fd8bf317ea21542b588748097320c61e8bf118fa3164232834e801b001c00188a90096079c006816900da4b0406d92a512ae263409185f5043608941d9875b0efa1e049648295082a05d44bd406d8006001c0068169115201b4092817504b249d42c0876302a2073c1d9881505323b8a0e7c1d91dc20b1c79a4151835e566c0bc81511d9505d6127898c824b05a445481251faa21c4990817504b249d42c08763039e2054732892b1ced073e0ec892b1ce905d65d183b3039d01b60068003115201b469388151a4901b600188a9000e00340b4817503261924a61876700da09647ef92750d4255cc2c0862b0b3a12543b19459000a0a74468886111fe12f40ee83b30c4a4eb4690429d8d1623dc39088dd0ba101b60368b6082eb337440a8cda82d322a421e816902ea0ecc06d83fa801b000c45487132a5626340138175001a02ae96092a5044e02aa006c6490bfa0a74006824f82a2093a006cba5173a2e645ca84ed041600343b48b9329be2e1214ec5fd16c62d745ac8b5311ba1a3c27692ab121603dc3b1941716a9079e0258007000622a4a60865f099a4c8c945898d0d36089401381230b3a0ecc0e787dd11da12540f3875b052a20f45ce897b172a264410586d517090a564548b5312ea064c4c883d52245079e5cd8b5b05322ed20e7c98d024601b440a8ba505322ef2036c81516c5012e0038003027201b402592c1254a255c3e3821b044e4b243e180ab0bea1df43c2848b06360f5447040ab92ae001cada84b50f5a09a414e404b876222a4a6180ab07f6036402581af039e04940f38ee1102a3b8a0e7c49b1faa21c495d8851119e044c3b584bc824b1ff4725404b8ece0f9c20f804b090902ae1d8952b0156036409281af039e118c14c81e71d8a035476b41e7852a566c76541cf839e126c7ea887125764c8446788cd08e212f20e7ce4b1c8a0ac47204125aa5602ac3b3812500961ab46858cf30542247c673404b852a3444acd88dd0362244c67188d900960c82092ccdd19ae335466887470caa1a2c03d875e815704e421e8125039e0a640c98ec101563b320e7c34d1cdd04966898cf11a0e247c67294df282e330c3b181e680db001c1d880030cbe1334991928b0d360894113859d00da23b424a8125039e075c2538299107a3b5a253c0270272001c73a8a7f0751073e4768495004e001c1d888a9094e118c25e88d111aa1c8442881cf0a5634744f680ff13223312253c139000e22a466d89d707531d6ca87899107a9) (q (ReplayFast.packedGroup 6 0x29a41cc830323d10a3e66f940113e109de5948277079220545914277872a2afc24b83dd08120864136826f14d20c0c9a591f9091a120c25982ed1192232c12582b31166240c07783630ec62554ac288088377000c55f8a89047e0864136826f04ee271429c83dd000e0a7c508847d03760a3c8fc429f84da09a413783ab04e646bc8d1828f91060c0c5344277847e000c5448277157e09b41378007051e27c40ab838f14d22a8c18183dd22b10a3e1478abe84ef074455f8277051e09344f8428f82f21f24589427791da12544ca825d02ae0e3c55f8a6915460e941ee81eb119e231424682718606001a12dcac30532272211fc00315b5086622682191545087613682690b92001a10cc46508c62ca40f289c48377000c136826904de001c55f83dd084d056e07080031cfd04d612a80c681c3005472b8a8f102e3a0c4ab95ab1cae205c74187c91cf6255c0708e750dca395c40b8e83026a0e3c1fa804f18860c4c22b81b10d0e056c0c4874a82b7005409a820f151e500c0ad824d159608aa0adce57026a013c62188171d060e3c189845711da12540708ba30a5e06ea09ac0151cae205c74188ed092a255c0708a8f19b612cc09a8c430f9207c43e387c31cf609546db86f3174504d600a8cdb1cae39240708df529f621c4481886d118e082c40b8e8311da12cc4ab8763092a1f74547800712ca04941cc848d1aa24fd41b083db08f2042c14387c3088a13c418d40e1802a395c547881713223a0a052c25b04aa0294544804f018f00540f880ad802a3e8a052c25b1d0202b473f8e55009e33644af80071c8e39cc105849b014a398427680c70cd65514404850f2a821d8c6f994571a8e042c1b1889b113e231c4828492818f096c730895f1ce6013c0c481a5034608a473c80c71cd64aac07087630e161c540b487b3078e353a063c5e7282a15ca052c25b015a39fc02780071512199c05285ed01ce507c0b7956b079609c49b5821f28ae05a40cf80010f5603241e282dc815b096c74088151ca9009e7bd913d053e44d200ec2fd2b620bd200ac01d002a08640ad401d86de0a3c00a80270986131c36486cd0c0a1b4426286bb07de145c3f287050f06031c11f83f706ea3fcc00e800680471254190845c802b529400a80070da21aec36687e5101a009c30284c70d0a257c1f786c907ee0bcc2bb83750436352a00ec25d1a9500561b78015003a2bf41478ac50986009c812899906de2cbc2e58711298617a457789cb15c209dc4fb401d8d861b4436686bb0d92087401384c524ea00743a285cb254617a43c28022803b0dbc580881515a1005636486cd0da21b0c35d80150006087200ac379004e2c9c58d928b15de132c35d86c306de1cfc5978647004e130c00a801d24ea530c4cc80ad139616dc03d90270fe255344878913255e20bc09a82ca86f30dbc349828e86df102c1f4836f294a0de21b7c6c30da21b341b786bb0d920872205c2c9004d0fa61f4802708164314416445b8732001a00cc66900310a3e36486cd0da21b0c35d828e88ab0954628443f84c6099c20d442583624c3220fc8690e35022628c85270c7d012e025808886971fac360951308890a6e67e82fb1dfd060614d93f88063070c01881c3030210fa0a3c7e103860d2c0a34419990e042c61743fb9da23b1c26f8ede87cf52341d4823683831ca46b5409381260702171c66505c50ed62238fa90e690ea67038bb901f633d21c8c0fb17c10d3e9ab900f002208021a6d13b07fe44f200cc88d0401004600c80108637122c73a42f38d7619ca11fc027084a08fc3c1411f84a2047c27142418b8a22b210ac5af1e09047e0df8215280609041fa811f0d821f040de42e38fbe4fb207cd45501f1075e2d281d6858f0aa443f42b1879a1cea073c0e901cd090e199824282b3167c0ac42a588be238a150cc352a650a76ab688ea84231824108429587562012130c47b0ea5094ea2484d8849f1a2439241bd8c1206f2123c2b90cb1039ea5080e68487149427f402f857200ba082c1052551079e20c836083bf1ddc38f823d1019077631e85871015076621a84b30589073e0dc826082ff00148c3417595be204c5714169898220320a8c20f049a04742be822b01c621e20a7caa901f6558a098c6710cde0672097c49b08aa408a092c49b075611b45d64123844e15e208dc30322b5036ea2a895681ab0b8ca0c8026816f0b0c31d85ce8157042c1b1406da8aa032c31e8808801b1de42e685908007530c003800d00064d3c0ad86572ba2026c10d82270f9204b4478857900da022624188eb0685000e00680072986000c055808901b64a943e3821b044a089c96487c30226046c05b80d52a2231ba08dd2c10b3a1f743e380db1152260c5e08b5717622644245820b17121b545e140d5800e022406d811312ae1f1c3e192c90ec64b042ce88a9016e036406a81af2a222b7c245887a8227220c1ea40d5999e340c680875b11f502de4ab876311da12544548efd159e33f475a83b51322122c10586b71d1a383a044c8a9298602246338bed18e231bc63580b7167e0964a6092750b0231945858c68816f1d6ca6180d90b7a1584632928b024631a2044c8a9016e035408981af024a04bc0448bcb1e163bd47889275032616d43ad85891e0d02260d78125025e1a4423580890262096493a86a12ae6) (ReplayFast.packedGroup 6 0x54109408f802a023a0d4c01503510bde00a893885e7005427241c5802a071216ec01512b90b4e00a8990859700546db42bd802a4f2215bc0150d510ad600a8414856300546a042ab802a4a4a147c0150da500a600a802885170dec1514277889e11a474b426f8cb6113c2308467188d09aeac68ef11e0616a478641e384d6078c1a6426ba1ea43dc1fe90ec84bf0d942b38d6684b754ec58f8bc6848714a4155423f819a230c18c421d908a45a210cc219043a0ffc121910c843b180484042198a420c9c19683ff211d07f628e81f907fe07920fcd21f213e0c948ff41e58a4244520ddc3e3243e0cbc84f4175880245f20a9d41d29a9035606a8434826f43fc883832d2075046608c84010806518419591f882330bfc195911107fa443a082c1050452046409b83351072424209bd21f07fa48a208cc32f0bd504162f785e481c33e3427a8f52816b0cc484740b191e24cfa045d1cd066641c202ad1ef210d009607583c10ae5008600291908037005408b82170351004e009801b15c629e40dd869300422a6c557805513be009415980ef250a125412581bf0cd20f74365826904d61b141378cdf12ae29743b1808b0162282c581847d016a0bdc15b8adf0f0e4bec4c18b1f0b160bc490d40b187ba113c834828903e6466420d9001057a227445e408b94ba092c0df826d04d233a493d82b7000e282c1e78396804b004c0458ad700aa277c0108a9b14f22abc1ee801b15c609b413789b5004a064c887815704e22972045c01300361f2457140558026008400d8ae314f22abc54d83dd045a09b4134826f11da12cc441944b000d00860098aaf0026008414789de8043004c00d8ae304164dcc009801b15c607943e48013136a06ec53c94c715ad006e00981bb04da008400d87ed02ea01544ef82fb011613ec3f48aaf14ba4ec45698137021602c4003408b802601544ef8a79153650045574055802606ec3f6817514f201544da846b04da09bc1478aaf255a2a6c2418a5d07ba09c48fc405581161fb436786bd00aa1f3a045c01303761fb40ba89df0d9e09b413486bd05f6001c3e781a50cba022c9c982210a85022e32e81a50c0619ac045930f2a89022e362895f04aa19acaa281f90eb24daa02ac24b0566083c0df86030cba3fcc0d2822b03fa054c02a4027837e06941ae808b073d004e0dd8819102e009c1ca84bb0026056c5968ac3000e08741cc83ab14da28540ab847d13ea27240bc87c9162d004e0dd8817004e001c1cc83b101c20eac25d84b9072a06ec009826b12be04145638a6f142e2c3c10e92ad09f655d4158848313f22aac57f883b041606e42d08233163904160dd826b12ae56d43b18a0114ca1ce4158811914c20ad453140e1933656d44bc40278376205c40c802701c22b0cada8ac681c3009c0dd88171032041407095b51525041640b8819020a2cb495684fb13f2246455541059032055c0f695b513ea246418940278376205c40c826904de009c5378a5514da23b424a8a59000e04141478a5707ba08644d3824b1606511c50042198c9e07ac469925b084a1f24533410594b21f744e99545053207944d34027820a009c0dd8219000e0c0c24c8817103208fc4fa89f902d20b243ee876313d255140f2899f08c6193c25e88cf11a2235c44c88c50e4224a41b18131021a03fc95b89e512ea167407485730f921324a2289ec847f126414c820b047e2cb40b487770ec60fb4587423f91da255c259876303ca4fd412d810b059226fa10cc1050932009c0dd8817103203844eb8a9302d2082c16480070ec6208453f4105804e06ec53a88171032276c5618ac7020a128416481e5156e26c4085846311ca12f2082c4b311da2b1a013c1bb102e20640828a75158608fc563844d093a1f7400382cb14ea09a4334824b11de281c1448273004d0416147820f0376205c40c826d04be126410c896f01c2013c4d58a9314e6193c0d889570592115c003876314fe0c0c25e8001119e234c34288991a86496c3e4853d06c20d8c2c7874903c22a0c145828901fe041210cc28f043206ec40b881904da0f7455583130fba0b240038a9f06061f245508277160626b4adb86150b5e09344bf427784da0004003826904d61b14502846104e646948d0919508fe1fec1e781f923560ae47fa4219843206ec40b881904ee29d4561823f158e12741448a0716060b2e4d8864f03d6234c92d84250f922aea13bc1bb04ee12641478819000e0c0c24688c711a20b2c0f58312859706ec003826d04d209bc8d1827323d20a3c40b81eb155628144ab82c9079a1eb454f897f0b5e47f213bc499051e013c4d58a7308ae001c18182d309790866136826b04de473c10c827114e90866136826f04d6473c10c8271047f0a3c54b4219889a127420d932f273906ee0018a89047e09ac1378abf03762ca413b8aa30fd20a3c4f88321095a29a410c8445053e271423b8a11157e0c842568a69051e27c413682690042006c40a94171646001c3bb830304e62c1c09b810b219d0a7e22d8298843308fc0018a89157e09dc5518321051e27c410c81c3085a271414c839504390a3e3f4826b04de12bc0e5844884ef001c0018a89157e0f7420481bb047e0864134826f051e09dc508848106210a3e0018a89157e0f7420481bb165208fc10c826d04d209bc2138483051e))))) (q (q (q (ReplayFast.packedGroup 6 0x93480182db053a120c6fb8e4b000e10dc08d40cd819a006c0a340cd902e1f245d280cd02f61fa440c8d3d02b505ee40b87c9174a03340bd8e770b5e004c25881c5044a000c725804f1c7a0a742418497249634c4a1940cd902e013c3e48df7019a085c9aa829d0906456c1388e4a842f1f2440b8df7019a085c0a340cd841e03340964217844e0e9440b804f0f923114009800727160bfc72583031c7a0a74241823d21b2247c841813f01fe399490285d31ced084e0e384a1093614d427d8dea83f3255c0098781056907be3f481c300262c0c334847b12ae13ec97d876d096e0a4c1a7874c838f000c66c8013199e206440b815b0fb633720d4c39d076637b20aac6d70dee0ae438d41518eaa0c7a0a3c81902b50486a1e87ce822f09341154109a3d207e4196908e81c71b6428582468037093400d8229002615f407183c102aa0544003831901f309e430b401b849a083c1158013049a006c31e82bd1011032e107824d022e004c9f180cb0352151498f40cb849a03a42f380cb10ee05da065c007079a0f2c98f80cd049a083c9f1957b01d2150a051c0030e0e3952041c007000600f40518bf918de272463080cb186253ac18184990106093480184370626056c22683dd091a232446588bb1206106c1448817181e325c4ab876306c603bcaf693e5030600548f491f905c25132041c0a317f231bc630803d019630c424c830329d6083c5a583d501f2040c07780ff1912020c8ab8001044e4d7483f80d91901020e47894550106165a081c35b0206575c7b28960820747b49a690d681f312bc07c91ec8197028c5fc8c6f02ae205c64b40a398de028c001803c8147028c1168817192e23b425989c905a5028e0ad80a3192e31bc00188170079028e0518c6f1392255c95288ed007a12b46308c310416032c47684ad045a001c1cc81d90606456c8ab847907a1028e63787e9045a3184105849b0146325c4ab88ed0f9212b46478c31000600f4081800704360e640ec8303036a10941178001035a042c3428c890a821634640863f0b66199463c410398de31840518c97000600f447684ad1862255c10589c901971184607852318f20d5464480bd8f021df415a40a398de318424d820b05f6119401e825929be2d2c27b879b1861020e9ae94430de23ea2023c2250452150c1b48352803b028c8ec82970039005e00387e1250211ec0e186a7040a011c0d1819f26ae08a49738261038e111400b8357068a0b7c1458578808f19a40e1847b0d4e533c023403d807a001a023d349028d00f601e94df019500f601e8d290196337c78683131dca125c0ad803d1a52032c0ab84b11e8a120c99a857e807b0c4c01e8c9302b63c34772940102f2105201ec03d1e720c4c0dc80cb067a3c34591815b008e3cbc0418bdf04aa085c7a287d52ade388c7728f21101249c431e866b1172069c0c48721272a3cfa041cf0d02b611340dc83b10105011e786815b089a06e40238083884a3b92023c0cb1e1a0e541d8957117be028c12a81212afd00f618981b91e1a127c01e8bdf076203f411b92bb119e07ac0ad403d8626011c7868f2f02b6113459182131e7e17f40dc86911642085c7a287d50c8e3b9493883dd277a02f445c88bf061619bc40188b10e42208c3068083080a13bc276803d0dc20a0a023c575062606e43488f0d16462c84592854f042e3d1422c87d51dca056c15f9271277a02f40778103021222e445f932f061619bc33b88030e4225640238f3f0c8e184430688231b52063c0ca84d10de9011e12a82f3034e54fc023822103de17c40b7421784aa2c8c11680c68083127402040cb82b6085c69482b30195085e786815b1dca54a47178499042e3d1423280cb0882324c105941705b20954117883117bd0b6611681d91e1a54a47728441192638bc18182d90816109c1e844418532056a213cf0d1dca38bc18180a302b6085c0658f4508ee4ddcaa0930f08ca4024ac18f210346481c28594152405102e11681d91e1a3b9471783032a52455a16ccf0d2a52109a159cf0d08164d52065c2171e8a3c34a948e2f06261f5424e8ee506060f749de848d1a52232420588bb26220b640d68c93019605041ea933523d1085e10b882d1e1a38bc10b8d2909420aca10bc8ed071e125410b42b38fc23c34a948e2f1dca0c0c22082991926070c23d814f17be115412a8d7107a211cc42184612361053e105814e842f3c34a948e2f0626085c64982b301de3b943ee830307ba1234465890327d20d8a10bcf0d03a2085c3e48f3e88830e3c69444318272109e1ea9156884b126c43988288817102c77244159e7e1f247a2440b8496324c231824d091e38bc24c84bd119e23140038303091a0f749c58312842f38bc24e8c9303263b941ee80070606123446488b312a9050600981bf0496083c08b82170586050416e84311bfe00a2201c005228d0fde3148005228e100c42343ef82320ffc09b40b5880206ec19a80b4851f1d541474015802a2b2a1f6c0150f25047e00a811e82a300540a841c7802a071a1f4c0150be50f1600a93ae877700541dd43c1802a21e21cfc0150e310de600a8d3a86eb00542ee436f802a50da1b2c01526490d7600a848a828300540a0434d802a37e20f8c01503e10c8600a94f686370054aca4311802a11020d3c015034d0bfe00a94408427) (ReplayFast.packedGroup 6 0x23b40ab8385047a515c218401ba71600240018e391caa391c24b804f014600540098007255a37ccaeb94570fb61a8c241934d24010056004804f002a4e2c05140158012000c00a80cd1c71005600380090006006c107806b0a7618dc9568961002901ae0018009001a2e8472a804f1882391c1d8891f1cc2102400d8013255a077c3ed8df328ae39cc24180ff21b23d9c11f401b8012000c027815b019a38e4051801b00e2391c00480031caa013c62081b1001a2e841de806a803700240018e55009e31040ad80cd1c7206c4051800d17420ef400d8e4700d7125c25e88d324b601aa00dc009000639540278c41001a2e8403c8d4f00f6398403b801b044e08940ad83bd1c8e033471c8497036212f403f807311a608ec92d93030e923a0432480b71cf2032ca1840738006002406680731c7103360e584af2bd501ce00480031caa013c620800d174201e46a7807b1cc201dc00d822702b60ef42048497097a233c44c807f047601cc03680b78012000c0278c41001a2e8403c8d4f00f639840ad86650e7a033405b40738012000c72a8497009e31040068ba100f639840398077003608940ad83bd15162a1c09d80cb1cd64a241df8e731cf206342588df30eca0d8c181830d01bd032e06c8006816f00240018e55009e31040068ba100f2353c03d8e610e7a1fb40ad83bd092e12f446a8851029a02dc06590a6819b0024001859d0b62219c73940cb8012000c72a804f188200345d080791a9e01ec730873d0cca1fb403b815b077a083c05b8f61212e0b8c17082d720da41ec06592c5216a0ddc9ff87dd2771032e36f90b2816f00240018e55001a2e841de8497097a234444b88cf118a4cbc05b86db0dae0cec00340b78012000c72a84970196013c620800d174201e4039807b00ee2a2c543871d126a02dc210841b0fae0f9425886b3103637cc106830e81971f6437b8420816f1bdc49a893b050a24cc95f80f3091a0f94413407f80fe120c3f6873d019604ec855909305c20b5c83380b720f1032e87090e705c20b5c86890d5016f1b6c9b886f7112901fe872813b2141006e0018009001a2e8472a815b077a013c62082450a7612540d6863b039638e405184bd11a6496c0d08e61003601ac03880791a9e3064036c8151d0101ae0018009009e31040f082230c923a04012c7c91cf1006e00480031caa013c620800d1742091424a815b077a14ec0e580a3097a234c92d820f004a006c03885d8804b004c01280eb01ca0f02012c0030a76003431b820f0bee4a641a380071a9604ac1ea401b8012000c0068ba1027a003412284b107a9003600180091caa0934006815b102a3a040038157086e005672386a31be500360018009009e0034af681cb0146004c12693e5002a06b462080cb00364e247358e791ce600942f68e610996066c038807f02da0f346a740258012028c001817302de0f2c1e680711be611fc376806a801b047400480031c8e37cc1268007086e1a8a004c009001a071c0128e3f000e013c72c881302b64e2c9568e370542120c6f684a3060602dc5cb806d044e176c9568ded2402420c11e80d921b2393c98e812280db01b48ad40b7849a10dc8ad408d841e23c434286370c6a157caf5400d801238fc0128e59045a0bec003800d1bda0764351400d8012009472c881302b638fc287862f09f638dc69880070c9a028495d8921001a2e5c4af95751ca20434727400d892a00243e58e4f001a3944a36808d1ca6393404d8047077d00c6334847b0d4e0814a67819f0061009600480cd004a082c00987db02b61f2472980b70d0e190c4768495002608cc34b81b9124238dc95d81ed046a37b43e387c302160d7472840b7801216b47288009002616742df85b90b8a39347278b970cca15042ea81150422508c26d8028804b001c08181c7019a0024009820f009e093408d815b004a393c2dc875b12ae055c03687c91bda1f1c3e183030596527400092130d0a0594906895b0455009600481471c9a199408d81c7009e001c081824d041e033400987c901d202dc9f185e112b61f744ab815700da1b946f682530606009438180010775051e08d815b0012071c0278c390c9e001c081824d041e033434681471c9e02dc72884ed11da255c0ab838f00da1f2424a87631bda38dc7298303036217f400086850a7a163c47f8901120e231c42b88a10352079c2464147841e09d472882c30c6e4a640fc4103800e071c004820f172e0334476895702ae0e3c24a94551bda0c0c1cd80010d0a046c0ad81130b8a47c40818585024703fc728411b80261f6a066c0091c7d01d609186168013051c03a87cd00260bfc40b80cd038e1f247258007057a05a4404952f069a18bc71e809b025e011c6a9861907921eec3d980090af20d4c3ab821b025901d60668213038e205c03a895f05924ec45d28e7d1c9618e43f4820b111e38f40e78e6e80eb03341098007038e205c0098075086639f47258e77041651b45d2957502d237dcad4876307323a3203ac0cd0426071c40b801300ea13ec3ed8e4b1cee39bc6fb820b049d01d6aa287dd1cfa392c73b8e6f00ea38f2066c013019a20643ed815a819b013c066938b0539033602780cd102e046c5d2881902b6311473e800727164ab472581db076238f448f81b51cca16ec2d78e6f0ab639da08dc817009e)) (q (ReplayFast.packedGroup 6 0x69c32884ed0906317c6d48fa501ee2562027c9190011010e006801305a5006e3c29442801b003400d849f045a004c4768227008607641b786eb0ad1010e004844d0372000c01e9529006f109400fc8151dcd006e204822d0965005640a803c801b102411684b30012113424f8409001a23b402e400d893e1024001800d002a23b471883990ade513c8f6801f2431005600494010fda0034004844d093e10240018e07101a07741cc804110161d8c9118bb90cd620540f98967031208a401e951f02ee3b7ca0f85e7082d0036004844d093e1024476800d090245fa006c8ed072a10241168009000607640e481dd101618bc6bf8229001a00547038041177220541e6803c802b127c00483dd277a0dcc84e832905c244ea006c409000638c4773944f269500260018009002a013c62086690036112c00692fa804b08141128200801b000c0048015004a1c2c001800900e62e8472a800d0036112c00a804f188219a466c860b00860624031815b0e721cdc6a784071cc20edc0e186a700da01f43228201044e0bac8f0803700d602fc7398007074639ac2db84cb01b214549c083ac80d7000c0048073174200340278cd915162a1c0db81b3032e2164078881b041208d443888510292034c003406380860624001800900e6003400d844b002a013c620866919b2004c3c48063035a06e445182011c72089c17587c7000e044c06a857880c7001c001800900e62e8472a800d002a33640098e47105221c43ee880912061d8c16995cb1be5010e001800900e62e8472a801b089600540278c410cd2010c20387390e7a056c1de806300d6086c03782010c6e01c40018009009e310400a888303b901c60ad8003001201cc5d08e610b8639541de911f0bf24d742fd406f8006002472a804f1882006c225800d00e6010c2038ba1002a1ce40ad83bd00c601ac10d873d1cc2191466c8e3903721c2c03882f122f602fc7b78e6b26ba39ca035cd7921e5018e0018009002a006c72a84070e7a3984322807317421ce40ad83bd0e661ca40068cd91c72127c30585fd0896013c6208669044a068c114809309ce018c101818300d60a9c037916b070e04f2035c1b908961a447f4806b2096454c8a7813b0a06103c95c406b83721a44206841322ee4144281813b2571018e00180091caa08940398ba1002a006c203873902b60ef471c948705e245341f986208087002400180730036112c00a804f188219a40e187e100861ce439b806b044a068c51680af29e2018c22285290c7d01ae001800900e62e8400a80430e72353c39b8e6100fa1c8c03687e1009e31040e1860b0e16006c22586691146080411382eb23c201ac3d7857304f639aa035c01b08960024001804f1882005433482011caa01cc5d08d4f076e39847b79101223a446c4b6863f055a132c27e91091cd60a8c21d838925c1010e0048003009e31040e1860b0e1601cc00d844b002a19a40ad804311460804113807123c201e403b801b08960024001804f1882070c00a8669040201cc5d08e5502b60ef4aa1851f0e4e01ac7b7874080d70024001804f1882070c039801b08960e2c1eb4043800600240398ba102b6182c00d844b002a013c6208669002608941148a2d00e2478403c8043012a14b415b827d1cd616f415d40438012000c0278c41002a19a400d844b1caa089451682eb00e201cc5d0815b077a1024385800d0fda3364730804305520bc416f806b08ea453489c835f0d49010e0048003009e310400a86690036112c1128a2d038601cc3a18043069501e60ad870b00e6005400480030e6201de730955f22f639aa039c0090006013c0528c408037006c039815a80370024001804f188200540068cd91caa006c05288ed1c8e2e8424a820b084a08bc0dc80fb1c7207b46f9404f8012000c0068cd91caa074402780a300ee056c00d83411c8d01de0048003001a336472a804f03a2028c00a80071c8e0d041cc95b51be5013e027807382360052027c0090006003466c8e55009e37cc25080150fc2004c1d38e471faa0d04105800712ae21b4438844b28ae1d8c4638903091a0d849fa83db050e042c3e184451ce613c4165404f83da005200dc003001239541d98006802b00240018e551d02005400480031d02006c71c804f188213ec6f98e470012000c72a8471001a336422d834080db0024001800d19b2395424d8e46809f013c46792bb0012000c00d8e390012000c27d8df30012000c0068cd9014a391c2cc8ba0809f0024001801b1c72070c740800d19b23954027844b08de01ac00380a51c8e2e841d884fb0fd2552ca2b814e80d70024001800d19b23954250954a809f003400180091caa001c052821317162e8200dc00900063a040068cd91caa127c22c801b1882013c25e8007014a0ec45d0404f8012000c72a800d19b206e4027401b8012000c72a800d19b206e400d804f919e4aec027401b8012000c740800d19b2395424f806b054a0a1c22c84bd000e391c1d58fd51a9e21bc92d801a80d700240018e55001a33640dc88bf0822013e4148e46803700240018e81044601c420481d10906006c1ca800d05ea0bf439795452afa18bc3f18120803700240018e55001a33640938e46802b20540ad400d8012000c72a801b02b601b400180091caa001c0068ba10036056c1de801512ae) (q (ReplayFast.packedGroup 6 0x34757806d00d6550423b806f1c62007c181801d0416126c009887111960674246867907b601cc79d81cd0a9101de1818009000647ac23b8d7325960e5a038c00300de38c400f8303003a01b40068eaf0416126c03888711196067433c941712be1d8c79d8073821608e41b18625113e24142c14071800638c4116890302d2257c3b180ab1e7501be001800d29be3aba00ec003003a116c718401d80060034757806d00d6001c1ca8003075635cc23b801c80db000c5f0806d0762001a036c003003e126c105805f17c22094718800d1d5e01bc117406b800e017c001800d1d5e007c105849b00d638c4036803d07660d041178c9504aa2f84037c0fd28323cea036c00300d638c400684fb1d5d01ae00f805f0006082c24d8009053e0e6464a822f04aa0e42034d5030af1017e25d8003001211846b98463192a0034757939b1c621fa40e1844b003e082c24d822d002620242b781d90ec6053c9fa8be101de042c12a95411e7608a40cf81a3019e023a020d35d00363cec0e9803c8073089c48a401f801a00e400f8041102e3a2a020c00d003e00e400987db0725007e01c801f045a010402b92810dc6004c476849512ae1d8c40c81ef17761f0c1ae82311db5010601c80410fd208b440b8819177a3ba440484fb27621d8c01182311db9010600f82550fd2007c0e180390026205c40c8ee91012001c0d384fb276251547718e0b1dba190c085932b0b42169c76a8ecb01d253cc97385428073000c0208227044a007c12a8007001a3a1c0e1822d00723b9c3b8866908f607b494081130402076418a4039800600242328015001a000c74387e9000e007c020825517720ec411684fb2762505ca8e83a91db21d8c25e822f119e19ec95d8d4300710106001801f001a3a1c116800900822ee43f481f129be505c77381d90ec6119440a803d27623b6402f800725ce010a02fc0031dce004c0e181a71dbe53cc76392ab249e3b42021c21f04520d0c2bc81f50f5a00da020c003000e0ec409c800d1d0e007c11680090fd207c4a6f94171dce54741d4876308ca205411784bd007a19ec46793b12576350c76c8039a9fe08da00fc009000600e462f8463035e0034743822d000e537ca8e8e07073212f446788d32576496c1f3959910ba3b6476f895f0f92007c01e40399032205c006800900723184774831308c6001c47687c929be12547708e0910ba0e645154039902e003401c95b509f63a2a01cc22d02d2008c3bb811b102e00246318e0b1dba06bc2318007073221ccacc400d800e010c020800d001211340dc849f081208b43ee88ed12ae551425987630f0a1f2402b805f07ba082c21280a1025e0ecc436886f10e2020c463925b11764c84327902b02f24ba40c5848d092210fc938841b03223cd458c8059061219e431187d9104e160c444803880bf08b4020804300ae10243ee95450f9223b425989570f0a1d8c0068009089a127c34a86430d0e20640418edb10ba1f4c0c9885f10c2496c33d8d430e42234c492858f0c1e1c049318ec90992357c2ce877a80af004c09a4043808200242268409045a010c02b805d87961de400995450c5e18f431a87e3266a1ecc37187cf0136069c241805c80af010c24f8409045a004c259836f058a013e0bf86eb044e15a2021c04f0086003440b8009089a06e440c8e331dd20e64212404f801a205c004849f0ce219bc1b39265076621b446387511dd1010e027800d102e00240dc849f00ae010c02f80ef2aee21b443788712576231c45d9321119e07ac1d995c71dd20f74105849124e219e43e886230f1e202202fc00d103201040068817001211340dc8f3d1dd210940508395077221bc95d80a7117624840b892711e66187c0864057902e192c40c95c70b4e4974774404f801a205c00481b90f0a206440487d100ae3ba2021c00d102e20647924041801a205c004844d0372127c204822d008610940f58367119e235c33892bb125255dc077804f10320104ade894900be1f7447689572a8a1ea4259405f9dd2382c76592871db9013e0068009008606e42268425102e004c40c8bbd0fb62eea021c00d102e08b41d883b30086013c5f187c9051a2632027c00304ba0ec41cc84090012013c02f8483177a4cd4087405f8fba5512027cb4d2b6a2cda021c3b307620e6400688170026010c5f182d3171d010e1d8800d102e06e400480430e1a143c02f8bbc808756d45818294806f095400981e903e605bc0ae863300d21a140648545056d006e2f3956a801b010c027800d093e0024001803700d62ee41d881eb06ce233c10392bb2aee03bc07e801b1db101ae004844d0372000c212940107622f8201bc043009e0034004844d0372000caba803d076600da031c0e92af64fc49ad93e2809f0034001804f076600f4ada822d0006013c1d9803d07620e540068009089a10243bc95452a6a1ecc317863d0fc61b8c1fa87cf013601742418967177250045f0405d8012172408280b10599013e004844d037210940278043001a0cf424f8409045a002400980031dce3b445dc881503ae00f40f583671c463b64aa288cf11a2081ca9a87e725761c8434295770a8e03bc188928707f5013e021800d001211342048691045a004c001804f1dce205401e87792a8a257c1e587b30f6a18f43f18ed90e161b8c2f687cf1d8e) (ReplayFast.packedGroup 6 0x884004804b0086078c02494dc809714a4a81404385da0db4a82880f099e120a01bc03123560cd4845403186560cb48364025a40e494419690a6803f09742b64015801a000c00a938b0021005600a8007006e007c241824b19be05041ea80f90ad9007e01b80310496337c0a083d5004a007c2e44031806e55b400f8030806f023425885da806355b402582270c51007e107801304f24b9437592e7022e003c1cf83d50632147200ac00d000600460088819102a34aa008c00d000600f440b8d2c801b0024001801f0936082c0088015001a1fa440c8007101210d43b18031276200dc286830307324fd414c80fb0106224412a86a2806f00343f48809006e00c600980310fb600c400687e910121d8c0088819002a007c24d822d00121f240218e250cfa08c40bc8b8f00ae020a021c031001a1fa44048763000e004440c801f0416126c116800906060e649fa829901f6042c041805717a900c600687e910121d8c0038011102e005400f820b0936000c018850d0e56571a018c00d0fd220243b18015000e10d40088819102e007c105849b0012004c00187730eda00c41ca82990622010c6198c8b0a0a3244181805f01ad010e1ca80070416010c181804f0d45010e00380091c4e08c45c88255079a00146a492cb04e6451a018c00d0fd220243b18015000e10d40088817003e126c021805d09760eac1cc870d1a92095423b803080bb001c02e8e2704622e4412a824880bb082c1819157009f4fd412a80fb02162f5a021c00d0fd220243b180070022205c00a801f0416126c0048043053230cc4108c8a808700343f48809000e004440b8015003e00240098399186605e415e8e2c801b00440068393045a007c00a849b0966004c003816928aa013c1b74015a9be004400683932b6a537c008801f093600341168009102e206418995450ef21f8c0218eab0f9e1b8c3d987b1072a0f242ce80151ab5010ea6f8013001a004440b881906264cd411695450fce18bc69880070012026c18880470086112c23084bb0bca0f246ad4043a9be08b40068011102e007c40c83132a8a18e43bc80070416126c02e8baf076208bc07780fd0f2d00c67c3801c804b12ec124401d8c524614058821c802b11840da4011803a537c0038003006200f41d980250022005400f820b093630bc18189570ec601046438419008501064ab8037802602f2018c025000e0054008801f000600c401b82c9185e0c0c105849b045a321c20c804100870d8c44d889f118e10440ce867900e501063b18168806f13ec00e40318026000c1ca83ab073230341ba8c2e804b001c00a801f0012004c001829902f20a7c09283950f920ecc7148d6f06ea00f2008c011003b005411680130159005e16984b28023005c2568015003611ec0e187e10cd200442228061003a51e497d401d8036070c3f0847b003a1112008d00f0026005c00a801b0fc219a42948c990872004404e82ab038602a423d83f1083a1bf417b929909f90046807819f0d4e095400d847b0cd2004428f92fa803b0b7c20e401b88f6070c3348024802f070c00a847b0fc2111c1308017030e006a00bc007003e00541308529038611ec3f08447007219a424d8003007a0ecc00e8297002e089410d825504020d1401d8068803b098429481c308f61f842238669003a0d141da834900624d5c3534031800e098429481c308f61f842238039044a086c0a5808700d1007612a803080371f8494088ef131e51e200ac00700120074232801f0416126c00680030036010c0208015006e0a7c1cc8825045a2eac5a487e903b24ec45e981330216435c86c8477079d005600e80030029010600e8003002a010c020405f803e082c24d800910da21c444b88c70e425584481848d061e04c40c7819506c6099c200860d0202041c19b8339097e1b74005855912861d72021c01f0012007400680130006017c0218179053e205401e80631c5237f415e941680c708b4001801d0012205401e846500b9017e004801d00361194116800304aa205401e805d03b21852021c01f00120074232820b093600340018c4f008630bc1cc822f0832257c00a4043800613ec021803c80370074001801b0029010e40a801c8037007c181801d003600dc020c01f00120074232820b09360034009800309f6143c3bc8bab0c721f9c1d884bd045e234407780fd0e423a8c85292872bc6010474d831109be3a9a01bc789003e0024232820b093608b40018b8d076208bc41881688037007c1818009045a004c001801b04aa017c617816902f201aa00dc01f06060c04004801d08ca0034116806d068201743c48013000637f461787e902d2070c3b18e23034e38a400d8e21255638749bb86670bda0fa407380f52692087c01b401b81d2006c03185e7008646cc9f1406d803e0c0c1808003072a0c9c02f8d4700da03a42b6406d8006388403692b31c3901b63c48003045a05a4711876300260564035c2bd1c51017e00e800908ca08b402ed4df00b9010600194df1d41007600f800d00063abc02f801d192a0d04003839929be38c200ec007000601c401e801f00de38c4181801d0026003475781c300da069c7a0806b00be08b43f4880903b21d8c000807707a211dc1d095411e46560c0c4821f045210bc03c92070a7a4c843d1879900820dac79840798006)))) (q (q (ReplayFast.packedGroup 6 0xcb483540258686009428e802d27de198a016c02d00fe14741a1803300b20cb48e882cf05021ad418b87b721b101661ac9076806700b403f8033097e1b5c1a182630dee0164033807d055e102403990830e9e0c1400492c300f2426a039c02d00fe0ae428580730f32055203fc34300fe0cb49f8920280ff0d0c9f890a280fb222c48d888511be142c160875b02a900b628e8343241242a413280bb00124fbc9f88663249a142c01684bf0db24b2c97382a9059e44b48f3805900fa221425288df031e121a03ec0590dee0994157893308120c1c961923b00f30f7c1f093fc80e7142c49b893b11be20dc16080d90109014e13486eb06c90136178838080930bac029404584f2000c31b862b0c6618d4024860325e6011433f8571087a013403985fb02ba17c42cd80490c064bcc026867f0ae217c413486070dd60b2a039c6030cfe15c421e804d0c6a1eb4404404d82523d747b185531ebd011629492db009a3f0c00492e7008901361ac92db0c06182431b862b00e601349f782e480e74fbc13c867f0c060124979857125b6007c31a8637088a180c02492f300122f140398fbd1eb63d347b88fc10ab2142c0c98c7280e701cc228807d00f23d6203ec3ff081a3daa03cc60300924bcc7da8f4b1f7215642858c7280e7180c02492f300e601e40c983ff103e3ed203cc60300924bcc7b98f751e8e15642858e9880e7180c02492f31eba3d440c9881e80d7089c0214049a7e20314024405385ce2002024c62b0c6614dc373853300e601ac0248637000e4be497785d700a61cf494b807f06e20a72039c6070c0618cc315804d00e614dcaf086e70e7a1f3a039c6090c0601340d580a92af501ae319862b27de2f1429b40498c6618ac024922f27de14da024c6330c5601240cc853680930124319862b05d614c40b080072a0201ca024c2690c1218ac03c804904fe36fc373809700d501e633f857080e7089c6a5406b81ca00a2030c2b70cd2024a02ac26d00f9014619082dd0dde06fc128926107da108c08f402b8cea216a00ec07309d500660158019003a112c972800f04f2002497388ab03fa05444ab40459f760ffc7bb402b8032007422592e5001e09e400492e7115607f402a8050803301e404092e5001e10ac00e844b25960aa4022800925ce09a4030808700560b541bf801900d6020c2288463205a2122015c01d0896020497292cb008a00aa043c081003a112c9728045001e4b2c18c837b005700ac17e4081803a0154972800f00a30a7430e805080ab4b94007842b08964b2c02a935f09f20c7404d942080ab4b94007831906f6015203cc01d04f2002497386eb1156086202ad2e5001e10ac225831f2842187404d93f9053900ae37582690f861fd403e8808803b0074972800f115600ac18f815111e21b1c9bd809b12ae4eda015d2cb011e0ba416882a925ca011401593f104f2015403c810923de021c196808b0dba15648f990070dee0b043cc850b0101021e9f8827900f247bc25f82672596023c17482d105524b94022802b00124b9c0f291f5202a4774918817d0176142c02c86f70db2023441384a507c224cc183891680ab01541998325010e05148064055812a1e8402a4095a11a3f5c857907d21660cfc28586d90dee1e9420f4055864e022c02a908b1f9e019c1e980e2811f09e403f801d0d0a09e4478851c80ff3d6c2ef8fc280c30dd439c8ff90f650146a10831e803f18ac449401d803a01fc0c286812596083c00f890d28b250843d9809b0bae0ba431793f92a89007e13c808e803b01fc972868300a201149f882792596000c97386eb041e007430e94210f9e24343de851d05a20ba423b801f04362244404880b027a0e34259401f841e000c10d801f284a027a00fc0611015007603f8681003a061496582d10906025404d86310ec24b94973809509ba1a0c028848325960ba4168820f008a09e400186eb04d2086c03080d5003d01860b682f90be201842c584c0812b09e4a10890d011f086c2b64087864a47bc90a91d3010e4032046d2cb05524b9402293f104f201e480a922d23ba48c402c92d10db2142c252407fa59609a403f8479041e02b2043c7a501c501fe340801d8436007203ec6fb051d01ee03c85791eae51644ab4079a7e2425484c86dd25ca01147e892e7208200ac96582a9001201e417482d1212e41cc285879900b2055449b893b11be20dc9d34079a5ce4104004909107fe22ac84740778b0a4832039c2c704bd01c64748465169901beabd803b040101b694d895680d701ac0369229243e0ffc891406d80da01bc1ff91250f164482037d2270f1648aa036d2210f164872035c06b0f221e74898924707fe494a035d25500d60ffc8978795226501ae9228795249101a6107811680c3545c2fd403d807a018412d403d80d22f1c2de803c80d316ec2dc8bc880c301a4030859304823bf2030c061042a2f22034c03d1df6164c0304063800632740068d6280c3018478185b1178d01862e285ad17850176001806100c6015c2d1805c80c753d42d68ef680c300f4a7a8efc80bf000c135800d00be00f468785a71a41017e001805f00ba16a4686405f8b7e16b4684405d8006347c0068f0280af000c68b800d1df5013e0038005008609fc025c009016214a47bd8f6908023e12021c007000a0db44ab92d90186) (ReplayFast.packedGroup 6 0x11dc04f404b891201e409c94f30a0e13848e340018072002400080a3065a012a024c22704422f6c31586370a9a1ee4020938b00921224030936a809300e40ff80a0808301546bf8482807b2024405801b00721eb42ff82210852512c02480c10d0a32f403b40338006337c02e8785279600f2013c04f002e006c01c801300061f34028862f0c7a1fa415880550906018c6bf8067006605ac03780a70056009c25540338036014400b87e90906018c02f80390f9a004c158806700aa0bb41778003005a00cc1e6801500d900ce028801b0fd2015403182ef05da00cc01c804f0c5e18f400b848300be00b43e680130562019c6bf8003014e009c0208011095501be0b5943280db1674019826a80cf1df435c40638036005c02887e9090600e42ff805f80260884113809680a300e403a80130f9a1f1440487e50df20b2c00d880b08520f54404860300a2088406080e9241a04b2028c039009e005c00a83d500d20144016816b003d0146009805f01220172027c225009e006c0cf8051003d013e11280170036120c3f4880b0846007a00bc039002e01d400340178236001c44183d1002e0f52023d1150652411a00bc01b11da10a40098479002e093400fc0390012001420185430452029200dc0070036007601c80748037006c9c5806f00720d0c00e93352899007601c808b0011006e01c806f0686007400f80390056006c004800301261fa40b493b10f5a00b42a1822504aa01e4aa18041001a119445b4041808e018a00fc01d003600e40098015003e0104a6f87e9282e0f541e88029299e4764000821f26ae10bc0e681810a924ffa020c01d0036007c01c806f06860024027933500ce01b200fc01d007201bc1a18009044a09541ea94df266a01fa00ec03900de0d0c001809f0a8605ac1128167005a007400f83c70126010404280290d3201cc3cf8c71222a075480640418a46010402f4073801211ac4098086803f002400f826e803b000c0378039013e0d0c00983cd0fb60072037c227045200e41fb800880db00e400495070232010c09b834307fe5132014c0030a1a0c0c0148ebf10263aea030c15f00f1015623f801b090100e601c800680a35144af3880a80973d447a984011eb100ee819902f080240d201cc03928b6229401c945b12ae176a01cc04b003200e4478842f0c6a00eca9a880b0706176a025c01900720024025805101c223c4342821b06a5014605a81528097403c4788210807308a41138019009500ce3178b7680533af41818e16803f537c1e8401b8036007c3348051038611ec0378029007214a401985fe8037007c02880290f7e00e400d807902ce3562028d335005300a4375801f0501013681e905d080241d2014c007009a089c026801f005201e42ff803b0436540a026c01f005201e41a9801f005201e4009861705a6525201dc0e111f20cd4198807a805300ec23d8669002623b41698028809317fc004800104520c8c20080948077004c01d866904aa0144063403b823600ec00988ed003601241258016809319a400980548077007c01d800900f20ebc2f28229003e004c03e80db0bfd00a602884b2803f00a4024847d03f6086c00f8073002601b415a40298cd200a43ee804c8053001c06280490222004c04e82ab015201cc23e8009056a1f0c03085e529ae541c0408029064e18b400080c080c319a41fa83f90b8e1f842a381bc809311f43348013044a012402ac01b10d602b2024c0610cd21f7444080490e6608a402a85fe80c3004c23e822500c2087c33480af009a1f1c05540af802611f4112806100e619a415a854b063502ae31a801307d60de2053c36506de0f52052c17521f5021e0018086814700042a88f62814309e40048003079a010c04c8175108d027e12e854281330974201408b87fa0ffc045406384aa018a04bc1a50cba0bcc9c940278496083c013812c812b3e3c1938f8c812712cc22e8568811f349c0068f0a806723c4019407f87de513202ac80900fe0f0c02a408d84aa068c04c408b826e08942a1408798da00345fb4085801a1d9a038c00911d2118c03840818bca0204a8382cd07c60ccc1ff94d481030cbc19890a907fa06ea016c37d01020cd401640118a86000c2ff83c7001a00ac12e847d0021020683590b10656422203fc87d101101f600392e70452002400185ff11e201f413982d3110d01f611480e1085d01e61e7802b07b101ae114806a80e719a423e81c080cf230400340639796092c12b8b5705f62f1a02cc29b1df5013e027846108ca11346ad404f84ee359c2298d5480430084002829102864332018d1ab0062472a023d5f70b825642019c2430aed00ae027800907960f243bc80332b6a54bc023805904ee4ab4033862f0c7a18e40318bc525aa00ecabd827f0a6e08040158fd280c7002402780072b6a1de4a97805904ee09cc02383c9006601cc83240598ef254bcada804f00120f246b38d55255a326ca008d5c808f03443bc80072a5e0f2401980090a1e20343f1836907ea4b2c1a1944d07fa0ffc0238136809f013c031800900b2118400383c90ef200cc4068369068501ce113913c80cf1de4a979544809f018c003800900b209cc1148227009e451a031c3c9259501661e48059255a018a02ccd31096200341e495b5102e327a019c7792a5e56d4240402da352)) (q (ReplayFast.packedGroup 4 0x400a801d1e9e0ddc1ea850d07a210a40028029001613a403592128017006c00e80011012202c1bb83d10072013c21480170006005401383d51e9e1434002802d02d6150a002c01b05de00e4004800b289a00147848543001a04dc0c982550105003601c80090802011c19a832b00b9001601c80090f461e7c0028030801700e40b1804301d90016200912e8003202c00d84290002089c00f4001800a153c405801b085200f43c48809009e005c01c80090bfe00b42b9944d000201448d987ab114e10b411584d7001a002c457804d2a92017401d80370dae00fa005c03900160ca402f400b84ce04dc018817d006a002c196919f21a63ff409f8351005d0036176816703ee0224059400ba35a465486786d7027e016c05c80dd107e2104005881d0d621d72002c80b003610a401e88090eda4ec402780170072000c024802d289a01449c5804b00ba017c8d6855700ae001402c800d102e346a02fc0390012100419a911480bb00e4004905f080240fa025c01b002e013c9d888090eda00f44058429009201449c580390bfe1eaca26802d0012000c02595490656017424483cd0131017601c85ff003611dc03c8255003d012e01c80bb06520cb4025803080a3120caa2820f049608aa025c0390bfe009c02780170036000c9c5804b079a) (q (ReplayFast.packedGroup 3 0xf545e2804527de00e4009800325ce1bac97282791156029c007802500220a7403887e910c6505c9fc93b100ca09743d68020802307740fd8201049600369fc84b28017001408d83d4800b000413c8001000e220ca6f800505c22f1401c8013004a0a7430e86eb2842014c1bb83c4800b4b2c000c007007201d4002859d0036005c02780010fd218f43178041090601543f18639004e00e422182270f9e024c374802b002215cc01940058036005c02780010fd218f43178041090601543f180270072000c0028443044e1f3c01686e90952134c0158092800b20cc0b5802c8003009c0278017003600e4001880b1012) (ReplayFast.packedGroup 2 0x3800300320002001c00b000a00040038bc500724b2c16782e1079a4b9c97282791156023401280690046000c476800d25f5000e00080090006005414e869927f201cc04d8c711e1e341475f86ff011d002e0058001000e01e417082cf000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34258 : (runProg 6 (evenMask 217) (s34258,get4 s34258 0) p34258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  intro h16 h64 h78 h90 h118 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u122 := (R (R u126 (R (R (R Z3205 u110 110) u118 118) u125 125) 126) u128 128)
  have u94 := (R (R u126 (R (R (R Z3208 u110 110) u118 118) u125 125) 126) u128 128)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u126 (R u94 (R u78 Z1555 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1561 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1565 78) 94) 126)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s34258 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3103 u128 128),Z6795,(R u1 Z3 1)⟩,⟨Z615,Z4258,Z7589,Z615⟩,⟨Z1315,Z4940,Z1315,Z1315⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5529,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩⟩,⟨⟨Z162,Z3496,Z6960,Z162⟩,⟨(R (R Z931 u86 86) u90 90),(R Z4444 u90 90),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R (R Z1461 u90 90) u96 96),Z5032,(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u109 Z2324 109),(R Z5644 u90 90),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z314,Z3683,Z7190,Z314⟩,⟨Z1042,Z4640,Z1042,Z1042⟩,⟨Z1840,(R Z5271 u96 96),Z1840,Z1840⟩,⟨(R u113 Z2605 113),(R Z5768 u96 96),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4008 u93 93),(R Z7356 u16 16),(R u65 Z440 65)⟩,⟨Z1188,(R Z4809 u86 86),Z1188,Z1188⟩,⟨Z2021,(R Z5424 u86 86),Z2021,Z2021⟩,⟨(R u127 Z2830 127),(R Z6242 u16 16),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3320,(R Z6844 u118 118),(R u65 Z29 65)⟩,⟨(R u94 (R u78 Z705 78) 94),(R Z4322 u86 86),Z7640,(R u94 (R u78 Z705 78) 94)⟩,⟨Z1385,(R Z4960 u86 86),Z1385,Z1385⟩,⟨(R u43 Z2214 43),Z5561,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z183,Z3543,Z6993,Z183⟩,⟨Z984,Z4490,Z984,Z984⟩,⟨Z1580,(R Z5208 u86 86),Z1580,Z1580⟩,⟨(R (R (R Z2485 u110 110) u111 111) u128 128),Z5682,(R (R (R Z2485 u110 110) u111 111) u128 128),(R (R (R Z2485 u110 110) u111 111) u128 128)⟩⟩,⟨⟨Z336,Z3758,Z7233,Z336⟩,⟨(R Z1094 u93 93),Z4693,(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1875,Z5294,Z1875,Z1875⟩,⟨Z2654,Z5807,Z2654,Z2654⟩⟩,⟨⟨(R u78 Z492 78),Z4056,Z7411,(R u78 Z492 78)⟩,⟨Z1207,(R Z4833 u90 90),Z1207,Z1207⟩,⟨Z2051,(R Z5445 u86 86),Z2051,Z2051⟩,⟨(R u64 Z2855 64),(R Z6434 u118 118),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3380,Z6905,(R u65 Z62 65)⟩,⟨(R Z772 u111 111),(R Z4349 u86 86),Z7707,(R Z772 u111 111)⟩,⟨Z1408,(R Z4986 u90 90),Z1408,Z1408⟩,⟨Z2242,(R (R Z5599 u90 90) u93 93),Z2242,Z2242⟩⟩,⟨⟨(R u65 Z225 65),Z3581,(R Z7055 u16 16),(R u65 Z225 65)⟩,⟨Z1003,(R Z4536 u93 93),Z1003,Z1003⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5226,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2512 113),(R Z5717 u93 93),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z359,Z3811,(R Z7300 u16 16),Z359⟩,⟨Z1150,Z4742,Z1150,Z1150⟩,⟨(R u109 Z1918 109),(R Z5323 u86 86),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2676,Z5854,Z2676,Z2676⟩⟩,⟨⟨(R u107 Z547 107),Z4096,Z7447,(R u107 Z547 107)⟩,⟨Z1223,(R Z4860 u96 96),Z1223,Z1223⟩,⟨Z2067,(R (R Z5469 u86 86) u96 96),Z2067,Z2067⟩,⟨(R u113 Z2934 113),Z6550,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3433,Z6934,(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4386,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1424,(R Z5008 u93 93),Z1424,Z1424⟩,⟨(R u107 Z2274 107),(R Z5620 u90 90),(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨(R Z273 u14 14),Z3635,Z7110,(R Z273 u14 14)⟩,⟨Z1026,(R Z4576 u96 96),Z1026,Z1026⟩,⟨Z1778,(R Z5248 u96 96),Z1778,Z1778⟩,⟨(R u49 Z2532 49),(R Z5739 u93 93),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z392,Z3862,(R Z7327 u16 16),Z392⟩,⟨Z1170,Z4780,Z1170,Z1170⟩,⟨Z1969,(R Z5373 u96 96),Z1969,Z1969⟩,⟨Z2757,Z6082,Z2757,Z2757⟩⟩,⟨⟨(R Z590 u16 16),(R Z4216 u96 96),Z7517,(R Z590 u16 16)⟩,⟨Z1258,Z4895,Z1258,Z1258⟩,⟨Z2088,(R Z5495 u86 86),Z2088,Z2088⟩,⟨(R u107 Z3035 107),(R Z6764 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z6808,(R u1 Z9 1)⟩,⟨(R u45 Z633 45),(R Z4272 u93 93),(R Z7593 u118 118),(R u45 Z633 45)⟩,⟨Z1360,Z4945,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5538 u93 93),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z166,Z3505,Z6965,Z166⟩,⟨Z941,(R Z4450 u90 90),Z941,Z941⟩,⟨(R (R Z1465 u90 90) u96 96),Z5038,(R (R Z1465 u90 90) u96 96),(R (R Z1465 u90 90) u96 96)⟩,⟨(R u45 Z2331 45),(R Z5659 u93 93),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z318,Z3691,Z7203,Z318⟩,⟨Z1050,Z4656,Z1050,Z1050⟩,⟨Z1850,Z5278,Z1850,Z1850⟩,⟨(R u113 Z2617 113),(R Z5775 u96 96),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z459,Z4020,(R Z7377 u16 16),Z459⟩,⟨Z1192,(R Z4816 u96 96),Z1192,Z1192⟩,⟨Z2028,(R Z5428 u86 86),Z2028,Z2028⟩,⟨Z2840,(R (R Z6278 u16 16) u118 118),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3328,Z6869,(R u65 Z34 65)⟩,⟨(R u94 (R u78 Z714 78) 94),(R (R Z4329 u86 86) u96 96),(R Z7648 u118 118),(R u94 (R u78 Z714 78) 94)⟩,⟨Z1390,(R Z4969 u96 96),Z1390,Z1390⟩,⟨(R u43 Z2225 43),Z5572,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z187,Z3553,(R Z6997 u118 118),Z187⟩,⟨Z989,Z4500,Z989,Z989⟩,⟨Z1589,(R (R Z5212 u86 86) u96 96),Z1589,Z1589⟩,⟨(R u49 Z2493 49),Z5694,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z344,Z3762,(R Z7244 u118 118),Z344⟩,⟨Z1101,Z4698,Z1101,Z1101⟩,⟨Z1879,Z5303,Z1879,Z1879⟩,⟨Z2663,Z5823,Z2663,Z2663⟩⟩,⟨⟨(R u78 Z503 78),Z4068,Z7417,(R u78 Z503 78)⟩,⟨Z1211,Z4843,Z1211,Z1211⟩,⟨Z2055,(R (R (R Z5454 u86 86) u93 93) u96 96),Z2055,Z2055⟩,⟨Z2872,Z6462,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3390,(R Z6917 u16 16),(R u65 Z67 65)⟩,⟨(R Z776 u111 111),(R Z4354 u86 86),(R Z7727 u118 118),(R Z776 u111 111)⟩,⟨Z1412,Z4993,Z1412,Z1412⟩,⟨(R u43 Z2246 43),(R (R Z5604 u90 90) u93 93),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u65 Z233 65),Z3593,(R Z7060 u16 16),(R u65 Z233 65)⟩,⟨Z1007,(R Z4544 u93 93),Z1007,Z1007⟩,⟨Z1731,Z5232,Z1731,Z1731⟩,⟨(R u113 Z2516 113),(R Z5721 u93 93),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3818,(R Z7304 u16 16),(R Z374 u16 16)⟩,⟨Z1156,Z4746,Z1156,Z1156⟩,⟨(R u109 Z1931 109),Z5337,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2680,Z5978,Z2680,Z2680⟩⟩,⟨⟨(R u107 Z556 107),Z4106,(R Z7475 u118 118),(R u107 Z556 107)⟩,⟨Z1234,(R Z4864 u96 96),Z1234,Z1234⟩,⟨Z2076,(R Z5475 u86 86),Z2076,Z2076⟩,⟨(R u126 (R u122 Z2984 122) 126),(R Z6658 u118 118),(R u126 (R u122 Z2984 122) 126),(R u126 (R u122 Z2984 122) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3439,Z6939,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4402,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1428,(R Z5014 u96 96),Z1428,Z1428⟩,⟨(R u107 Z2278 107),(R Z5626 u90 90),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨(R u78 Z288 78),Z3649,Z7152,(R u78 Z288 78)⟩,⟨Z1030,Z4596,Z1030,Z1030⟩,⟨Z1782,Z5254,Z1782,Z1782⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z5747 u93 93),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z397,Z3868,(R Z7333 u16 16),Z397⟩,⟨Z1176,(R Z4789 u96 96),Z1176,Z1176⟩,⟨Z1982,Z5382,Z1982,Z1982⟩,⟨(R Z2809 u63 63),(R Z6170 u16 16),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z594,Z4226,Z7567,Z594⟩,⟨Z1275,(R Z4924 u90 90),Z1275,Z1275⟩,⟨Z2092,(R Z5503 u86 86),Z2092,Z2092⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z6768 u16 16),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R (R Z3263 u111 111) u125 125) 127),Z6823,(R u65 Z21 65)⟩,⟨(R u109 (R u78 Z651 78) 109),Z4294,Z7618,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1365,Z4949,Z1365,Z1365⟩,⟨(R Z2178 u58 58),(R Z5544 u96 96),(R Z2178 u58 58),(R Z2178 u58 58)⟩⟩,⟨⟨Z174,Z3521,Z6972,Z174⟩,⟨Z959,(R Z4456 u90 90),Z959,Z959⟩,⟨(R Z1489 u30 30),Z5044,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5665 u96 96),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z328,Z3713,Z7217,Z328⟩,⟨Z1063,Z4664,Z1063,Z1063⟩,⟨Z1859,Z5282,Z1859,Z1859⟩,⟨Z2646,(R Z5783 u96 96),Z2646,Z2646⟩⟩,⟨⟨Z473,Z4027,(R (R Z7384 u16 16) u118 118),Z473⟩,⟨Z1199,Z4823,Z1199,Z1199⟩,⟨Z2041,(R (R Z5434 u86 86) u90 90),Z2041,Z2041⟩,⟨Z2844,Z6350,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3351,(R Z6885 u16 16),(R u1 Z38 1)⟩,⟨(R Z746 u16 16),(R Z4334 u86 86),(R Z7678 u118 118),(R Z746 u16 16)⟩,⟨Z1394,Z4975,Z1394,Z1394⟩,⟨(R u107 Z2230 107),Z5578,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z191,Z3564,(R Z7023 u118 118),Z191⟩,⟨Z993,(R (R Z4516 u93 93) u96 96),Z993,Z993⟩,⟨(R u127 Z1618 127),(R Z5216 u86 86),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u49 Z2500 49),Z5702,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z349,Z3769,Z7284,Z349⟩,⟨Z1108,Z4734,Z1108,Z1108⟩,⟨Z1884,(R Z5315 u86 86),Z1884,Z1884⟩,⟨Z2668,Z5829,Z2668,Z2668⟩⟩,⟨⟨(R u43 Z522 43),(R Z4078 u93 93),Z7424,(R u43 Z522 43)⟩,⟨Z1215,(R (R Z4849 u93 93) u96 96),Z1215,Z1215⟩,⟨Z2059,(R (R Z5459 u86 86) u93 93),Z2059,Z2059⟩,⟨(R (R Z2887 u118 118) u128 128),Z6493,(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3395,(R Z6921 u16 16),(R u65 Z71 65)⟩,⟨Z808,(R Z4359 u86 86),(R Z7759 u118 118),Z808⟩,⟨Z1416,Z4998,Z1416,Z1416⟩,⟨(R u43 Z2250 43),(R (R Z5610 u90 90) u96 96),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z247,Z3615,Z7074,Z247⟩,⟨Z1017,(R Z4560 u96 96),Z1017,Z1017⟩,⟨Z1748,(R Z5238 u90 90),Z1748,Z1748⟩,⟨(R u113 Z2520 113),(R Z5727 u93 93),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3825,(R Z7310 u16 16),(R Z379 u16 16)⟩,⟨Z1160,Z4770,Z1160,Z1160⟩,⟨Z1949,(R Z5348 u90 90),Z1949,Z1949⟩,⟨(R u49 Z2694 49),Z6034,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z565,(R Z4196 u86 86),Z7491,Z565⟩,⟨(R (R Z1249 u86 86) u96 96),Z4883,(R (R Z1249 u86 86) u96 96),(R (R Z1249 u86 86) u96 96)⟩,⟨Z2080,(R Z5483 u86 86),Z2080,Z2080⟩,⟨Z2999,Z6719,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z141,Z3464,Z6946,Z141⟩,⟨Z883,Z4412,Z883,Z883⟩,⟨Z1432,(R Z5018 u96 96),Z1432,Z1432⟩,⟨(R u45 Z2301 45),(R Z5632 u90 90),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z302,Z3656,(R Z7175 u16 16),Z302⟩,⟨Z1034,Z4610,Z1034,Z1034⟩,⟨(R u43 Z1802 43),(R Z5260 u93 93),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2576 49),(R Z5756 u96 96),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z402,Z3974,(R Z7338 u16 16),Z402⟩,⟨Z1180,(R (R Z4800 u86 86) u90 90),Z1180,Z1180⟩,⟨(R (R Z1994 u110 110) u118 118),Z5408,(R (R Z1994 u110 110) u118 118),(R (R Z1994 u110 110) u118 118)⟩,⟨Z2817,Z6194,Z2817,Z2817⟩⟩,⟨⟨Z603,Z4234,Z7572,Z603⟩,⟨Z1296,Z4929,Z1296,Z1296⟩,⟨Z2096,(R Z5514 u90 90),Z2096,Z2096⟩,⟨(R u64 Z3070 64),(R (R Z6775 u16 16) u118 118),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3284 64),Z6833,(R u65 Z25 65)⟩,⟨(R u78 Z698 78),(R Z4314 u86 86),Z7635,(R u78 Z698 78)⟩,⟨Z1375,(R (R Z4956 u86 86) u96 96),Z1375,Z1375⟩,⟨(R Z2203 u110 110),(R Z5548 u96 96),(R Z2203 u110 110),(R Z2203 u110 110)⟩⟩,⟨⟨Z178,Z3536,(R Z6978 u118 118),Z178⟩,⟨Z970,(R Z4472 u93 93),Z970,Z970⟩,⟨Z1574,(R Z5193 u86 86),Z1574,Z1574⟩,⟨Z2479,Z5672,Z2479,Z2479⟩⟩,⟨⟨Z332,Z3721,Z7228,Z332⟩,⟨(R (R Z1089 u86 86) u93 93),Z4679,(R (R Z1089 u86 86) u93 93),(R (R Z1089 u86 86) u93 93)⟩,⟨Z1867,Z5288,Z1867,Z1867⟩,⟨Z2650,Z5798,Z2650,Z2650⟩⟩,⟨⟨(R Z481 u14 14),Z4036,Z7400,(R Z481 u14 14)⟩,⟨Z1203,(R Z4829 u90 90),Z1203,Z1203⟩,⟨(R Z2047 u111 111),(R (R Z5439 u86 86) u90 90),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u64 Z2851 64),Z6406,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,(R Z6901 u16 16),(R u1 Z42 1)⟩,⟨Z750,(R Z4342 u86 86),Z7692,Z750⟩,⟨Z1399,(R (R Z4981 u90 90) u96 96),Z1399,Z1399⟩,⟨(R u107 Z2238 107),(R Z5593 u90 90),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3574,Z7040,(R u1 Z195 1)⟩,⟨Z999,(R Z4528 u93 93),Z999,Z999⟩,⟨(R u64 Z1634 64),(R Z5222 u90 90),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2508 113),(R (R Z5711 u93 93) u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z353,Z3795,(R Z7295 u16 16),Z353⟩,⟨(R Z1117 u30 30),(R Z4738 u90 90),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z1888,(R Z5319 u86 86),Z1888,Z1888⟩,⟨Z2672,Z5843,Z2672,Z2672⟩⟩,⟨⟨(R u43 Z531 43),Z4088,Z7434,(R u43 Z531 43)⟩,⟨Z1219,(R Z4854 u93 93),Z1219,Z1219⟩,⟨Z2063,(R (R Z5465 u86 86) u96 96),Z2063,Z2063⟩,⟨(R (R Z2892 u118 118) u128 128),Z6514,(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3412,(R Z6927 u16 16),(R u1 Z91 1)⟩,⟨(R u78 Z818 78),(R Z4378 u93 93),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1420,(R Z5004 u93 93),Z1420,Z1420⟩,⟨(R u107 Z2270 107),(R (R Z5614 u90 90) u96 96),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z263,Z3619,Z7097,Z263⟩,⟨Z1021,(R Z4568 u96 96),Z1021,Z1021⟩,⟨Z1769,(R Z5242 u90 90),Z1769,Z1769⟩,⟨(R u49 Z2525 49),(R Z5733 u93 93),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z385,Z3858,(R Z7321 u16 16),Z385⟩,⟨Z1165,Z4775,Z1165,Z1165⟩,⟨Z1962,Z5359,Z1962,Z1962⟩,⟨(R (R Z2731 u118 118) u125 125),Z6058,(R (R Z2731 u118 118) u125 125),(R (R Z2731 u118 118) u125 125)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4204 u90 90),Z7506,(R Z586 u16 16)⟩,⟨(R (R Z1253 u86 86) u96 96),Z4889,(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨Z2084,(R Z5489 u86 86),Z2084,Z2084⟩,⟨(R u43 Z3019 43),(R Z6732 u16 16),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨Z158,Z3489,Z6951,Z158⟩,⟨Z907,(R (R Z4430 u90 90) u96 96),Z907,Z907⟩,⟨Z1448,Z5025,Z1448,Z1448⟩,⟨(R u45 Z2309 45),(R Z5638 u90 90),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z307,Z3675,(R Z7182 u16 16),Z307⟩,⟨Z1038,Z4628,Z1038,Z1038⟩,⟨(R u107 Z1819 107),(R Z5265 u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2588 49),(R Z5762 u96 96),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z406,Z3994,(R Z7347 u16 16),Z406⟩,⟨Z1184,(R Z4805 u86 86),Z1184,Z1184⟩,⟨Z2006,(R (R Z5420 u86 86) u93 93),Z2006,Z2006⟩,⟨(R u127 Z2822 127),(R Z6233 u16 16),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z611,Z4242,Z7578,Z611⟩,⟨(R (R Z1305 u90 90) u93 93),Z4933,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2100,(R Z5521 u93 93),Z2100,Z2100⟩,⟨Z3087,Z6787,Z3087,Z3087⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u45 Z3124 45),Z6800,(R u1 Z4 1)⟩,⟨Z616,(R Z4262 u90 90),Z7590,Z616⟩,⟨Z1321,(R Z4941 u93 93),Z1321,Z1321⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5532 u93 93) u96 96),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z163,Z3498,Z6961,Z163⟩,⟨(R Z932 u86 86),(R Z4446 u90 90),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R (R Z1462 u90 90) u96 96),Z5033,(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨(R u109 Z2326 109),(R Z5647 u90 90),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z315,Z3684,Z7195,Z315⟩,⟨Z1044,Z4650,Z1044,Z1044⟩,⟨Z1841,(R Z5273 u96 96),Z1841,Z1841⟩,⟨(R u113 Z2613 113),(R Z5769 u96 96),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4010 u96 96),(R Z7357 u16 16),(R u65 Z446 65)⟩,⟨Z1189,(R Z4810 u86 86),Z1189,Z1189⟩,⟨Z2022,(R Z5425 u86 86),Z2022,Z2022⟩,⟨(R u127 Z2831 127),(R Z6246 u16 16),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3321,Z6857,(R u65 Z30 65)⟩,⟨(R u78 Z708 78),(R Z4324 u86 86),Z7644,(R u78 Z708 78)⟩,⟨Z1387,(R Z4961 u86 86),Z1387,Z1387⟩,⟨(R u43 Z2222 43),Z5567,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z184,Z3546,Z6994,Z184⟩,⟨Z985,Z4494,Z985,Z985⟩,⟨Z1583,(R (R Z5209 u86 86) u90 90),Z1583,Z1583⟩,⟨(R (R Z2486 u111 111) u128 128),Z5688,(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨Z340,Z3759,(R Z7234 u118 118),Z340⟩,⟨Z1096,Z4694,Z1096,Z1096⟩,⟨Z1876,Z5295,Z1876,Z1876⟩,⟨Z2659,Z5808,Z2659,Z2659⟩⟩,⟨⟨(R u78 Z496 78),(R Z4062 u86 86),Z7412,(R u78 Z496 78)⟩,⟨Z1208,(R Z4834 u90 90),Z1208,Z1208⟩,⟨Z2052,(R Z5449 u86 86),Z2052,Z2052⟩,⟨(R u64 Z2857 64),Z6450,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3382,Z6907,(R u65 Z63 65)⟩,⟨(R Z773 u111 111),(R Z4350 u86 86),(R Z7708 u118 118),(R Z773 u111 111)⟩,⟨Z1409,(R Z4987 u90 90),Z1409,Z1409⟩,⟨(R u43 Z2243 43),(R (R Z5600 u90 90) u93 93),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u65 Z226 65),Z3585,(R Z7056 u16 16),(R u65 Z226 65)⟩,⟨Z1004,(R Z4538 u93 93),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5227,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),(R Z5718 u93 93),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z360,Z3813,(R Z7301 u16 16),Z360⟩,⟨Z1152,Z4743,Z1152,Z1152⟩,⟨(R u109 Z1924 109),(R Z5324 u86 86),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2677,Z5857,Z2677,Z2677⟩⟩,⟨⟨(R u107 Z548 107),Z4100,(R Z7449 u118 118),(R u107 Z548 107)⟩,⟨Z1225,(R Z4861 u96 96),Z1225,Z1225⟩,⟨Z2068,(R (R Z5470 u86 86) u96 96),Z2068,Z2068⟩,⟨(R u126 (R u122 Z2973 122) 126),(R Z6554 u118 118),(R u126 (R u122 Z2973 122) 126),(R u126 (R u122 Z2973 122) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3434,Z6935,(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4390,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1425,(R Z5009 u93 93),Z1425,Z1425⟩,⟨(R u107 Z2275 107),(R Z5621 u90 90),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u78 Z275 78),Z3637,Z7118,(R u78 Z275 78)⟩,⟨Z1027,(R Z4578 u96 96),Z1027,Z1027⟩,⟨Z1779,Z5249,Z1779,Z1779⟩,⟨(R u122 (R u113 Z2550 113) 122),(R Z5740 u93 93),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨Z393,Z3863,(R (R Z7328 u16 16) u118 118),Z393⟩,⟨Z1172,Z4781,Z1172,Z1172⟩,⟨Z1970,(R Z5377 u96 96),Z1970,Z1970⟩,⟨Z2787,(R Z6086 u118 118),Z2787,Z2787⟩⟩,⟨⟨(R Z591 u16 16),Z4220,Z7525,(R Z591 u16 16)⟩,⟨Z1260,Z4898,Z1260,Z1260⟩,⟨Z2089,(R Z5496 u86 86),Z2089,Z2089⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z6765 u16 16),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z6812,(R u1 Z18 1)⟩,⟨(R u45 Z634 45),(R Z4274 u96 96),(R Z7608 u118 118),(R u45 Z634 45)⟩,⟨Z1361,Z4946,Z1361,Z1361⟩,⟨Z2155,(R Z5539 u93 93),Z2155,Z2155⟩⟩,⟨⟨Z167,Z3506,Z6966,Z167⟩,⟨Z953,(R Z4451 u90 90),Z953,Z953⟩,⟨Z1477,Z5039,Z1477,Z1477⟩,⟨(R u45 Z2334 45),(R Z5660 u93 93),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z320,Z3707,Z7209,Z320⟩,⟨Z1051,Z4658,Z1051,Z1051⟩,⟨Z1853,Z5279,Z1853,Z1853⟩,⟨Z2628,(R Z5776 u96 96),Z2628,Z2628⟩⟩,⟨⟨Z462,Z4024,(R Z7378 u16 16),Z462⟩,⟨Z1193,Z4820,Z1193,Z1193⟩,⟨Z2032,(R (R Z5431 u86 86) u90 90),Z2032,Z2032⟩,⟨Z2841,Z6298,Z2841,Z2841⟩⟩⟩,⟨⟨⟨Z35,Z3335,(R Z6870 u118 118),Z35⟩,⟨(R (R u78 Z719 78) u110 110),(R (R Z4330 u86 86) u96 96),Z7649,(R (R u78 Z719 78) u110 110)⟩,⟨Z1391,Z4971,Z1391,Z1391⟩,⟨(R u107 Z2226 107),Z5573,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z188,Z3555,Z7011,Z188⟩,⟨Z990,Z4502,Z990,Z990⟩,⟨Z1615,(R Z5213 u86 86),Z1615,Z1615⟩,⟨(R u49 Z2495 49),Z5695,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z346,Z3763,Z7251,Z346⟩,⟨Z1102,Z4700,Z1102,Z1102⟩,⟨Z1880,Z5304,Z1880,Z1880⟩,⟨Z2664,Z5824,Z2664,Z2664⟩⟩,⟨⟨(R Z509 u90 90),(R Z4070 u90 90),Z7418,(R Z509 u90 90)⟩,⟨Z1212,Z4844,Z1212,Z1212⟩,⟨Z2056,(R (R Z5455 u86 86) u93 93),Z2056,Z2056⟩,⟨Z2873,Z6470,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3392,(R Z6918 u16 16),(R u65 Z68 65)⟩,⟨(R u78 Z804 78),(R Z4356 u86 86),Z7742,(R u78 Z804 78)⟩,⟨Z1413,Z4994,Z1413,Z1413⟩,⟨(R u43 Z2247 43),(R (R Z5605 u90 90) u93 93),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u65 Z237 65),Z3594,(R Z7062 u16 16),(R u65 Z237 65)⟩,⟨Z1008,(R Z4554 u96 96),Z1008,Z1008⟩,⟨Z1742,(R Z5235 u90 90),Z1742,Z1742⟩,⟨(R u113 Z2517 113),(R Z5722 u93 93),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3820,(R Z7307 u16 16),(R Z375 u16 16)⟩,⟨Z1157,Z4747,Z1157,Z1157⟩,⟨(R u109 Z1936 109),(R (R Z5342 u90 90) u96 96),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2681,Z5986,Z2681,Z2681⟩⟩,⟨⟨(R u107 Z557 107),Z4108,(R Z7479 u118 118),(R u107 Z557 107)⟩,⟨Z1237,(R Z4865 u96 96),Z1237,Z1237⟩,⟨Z2077,(R Z5476 u86 86),Z2077,Z2077⟩,⟨(R u122 Z2986 122),(R Z6715 u16 16),(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3460,Z6940,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4404,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1429,(R Z5015 u96 96),Z1429,Z1429⟩,⟨(R u45 Z2297 45),(R Z5627 u90 90),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u78 Z291 78),Z3652,(R Z7159 u118 118),(R u78 Z291 78)⟩,⟨Z1031,Z4600,Z1031,Z1031⟩,⟨Z1784,Z5255,Z1784,Z1784⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z5753 u96 96),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z399,Z3875,(R Z7335 u16 16),Z399⟩,⟨Z1177,Z4793,Z1177,Z1177⟩,⟨(R (R Z1990 u110 110) u118 118),Z5384,(R (R Z1990 u110 110) u118 118),(R (R Z1990 u110 110) u118 118)⟩,⟨Z2810,Z6178,Z2810,Z2810⟩⟩,⟨⟨Z596,Z4228,Z7568,Z596⟩,⟨Z1276,(R Z4926 u93 93),Z1276,Z1276⟩,⟨Z2093,(R (R Z5510 u90 90) u93 93),Z2093,Z2093⟩,⟨(R u107 Z3045 107),(R Z6769 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3281 64),Z6824,(R u65 Z22 65)⟩,⟨(R u109 (R u78 Z653 78) 109),Z4296,(R Z7619 u118 118),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1369,(R Z4952 u86 86),Z1369,Z1369⟩,⟨(R Z2179 u58 58),(R Z5545 u96 96),(R Z2179 u58 58),(R Z2179 u58 58)⟩⟩,⟨⟨Z175,Z3524,Z6974,Z175⟩,⟨Z960,(R Z4458 u90 90),Z960,Z960⟩,⟨(R Z1490 u30 30),Z5047,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2435,(R Z5666 u96 96),Z2435,Z2435⟩⟩,⟨⟨Z329,Z3715,Z7221,Z329⟩,⟨Z1064,Z4674,Z1064,Z1064⟩,⟨Z1862,Z5285,Z1862,Z1862⟩,⟨Z2647,Z5790,Z2647,Z2647⟩⟩,⟨⟨Z475,Z4028,(R (R Z7388 u16 16) u118 118),Z475⟩,⟨Z1200,(R Z4826 u90 90),Z1200,Z1200⟩,⟨(R Z2043 u111 111),(R (R Z5435 u86 86) u90 90),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u64 Z2845 64),Z6354,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3352,Z6886,(R u1 Z39 1)⟩,⟨(R Z747 u16 16),(R Z4336 u86 86),Z7689,(R Z747 u16 16)⟩,⟨Z1395,Z4976,Z1395,Z1395⟩,⟨(R u107 Z2232 107),Z5581,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z192,Z3566,(R Z7027 u118 118),Z192⟩,⟨Z995,(R Z4520 u93 93),Z995,Z995⟩,⟨(R (R Z1619 u93 93) u96 96),(R Z5217 u86 86),(R (R Z1619 u93 93) u96 96),(R (R Z1619 u93 93) u96 96)⟩,⟨(R u49 Z2505 49),(R (R Z5708 u93 93) u96 96),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z350,Z3773,(R Z7287 u118 118),Z350⟩,⟨Z1111,Z4735,Z1111,Z1111⟩,⟨Z1885,(R (R Z5316 u86 86) u93 93),Z1885,Z1885⟩,⟨Z2669,Z5832,Z2669,Z2669⟩⟩,⟨⟨(R u43 Z525 43),(R Z4080 u93 93),Z7428,(R u43 Z525 43)⟩,⟨Z1216,(R Z4850 u93 93),Z1216,Z1216⟩,⟨Z2060,(R (R Z5460 u86 86) u93 93),Z2060,Z2060⟩,⟨(R (R Z2888 u118 118) u128 128),Z6494,(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3397,(R Z6922 u16 16),Z87⟩,⟨Z812,(R Z4360 u86 86),Z7760,Z812⟩,⟨Z1417,Z4999,Z1417,Z1417⟩,⟨(R u43 Z2251 43),(R (R Z5611 u90 90) u96 96),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z250,Z3616,(R Z7078 u118 118),Z250⟩,⟨Z1018,(R Z4562 u96 96),Z1018,Z1018⟩,⟨Z1754,(R Z5239 u90 90),Z1754,Z1754⟩,⟨(R u113 Z2521 113),(R Z5728 u93 93),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z380,Z3826,(R Z7313 u16 16),Z380⟩,⟨Z1161,(R Z4771 u90 90),Z1161,Z1161⟩,⟨Z1955,(R Z5349 u90 90),Z1955,Z1955⟩,⟨(R u113 Z2719 113),Z6042,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z567,Z4198,(R Z7497 u118 118),Z567⟩,⟨(R Z1250 u86 86),Z4884,(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨Z2081,(R Z5484 u86 86),Z2081,Z2081⟩,⟨(R u43 Z3002 43),Z6721,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨Z146,Z3465,Z6947,Z146⟩,⟨Z894,(R Z4422 u90 90),Z894,Z894⟩,⟨Z1433,Z5021,Z1433,Z1433⟩,⟨(R u45 Z2305 45),(R Z5633 u90 90),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z303,Z3660,(R Z7176 u16 16),Z303⟩,⟨Z1035,Z4612,Z1035,Z1035⟩,⟨Z1807,(R Z5262 u93 93),Z1807,Z1807⟩,⟨(R u49 Z2577 49),(R Z5757 u96 96),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z403,Z3976,(R (R Z7339 u16 16) u118 118),Z403⟩,⟨Z1181,(R Z4801 u86 86),Z1181,Z1181⟩,⟨(R (R Z1995 u110 110) u118 118),Z5409,(R (R Z1995 u110 110) u118 118),(R (R Z1995 u110 110) u118 118)⟩,⟨(R u127 Z2818 127),Z6206,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z605,Z4236,Z7573,Z605⟩,⟨(R (R Z1301 u90 90) u93 93),Z4930,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2097,(R Z5516 u90 90),Z2097,Z2097⟩,⟨(R Z3076 u58 58),Z6779,(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3317,Z6834,(R u65 Z26 65)⟩,⟨(R u94 (R u78 Z700 78) 94),(R Z4316 u86 86),Z7637,(R u94 (R u78 Z700 78) 94)⟩,⟨Z1381,(R Z4957 u86 86),Z1381,Z1381⟩,⟨(R u43 Z2211 43),Z5551,(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨Z179,Z3538,Z6982,Z179⟩,⟨Z971,(R Z4474 u96 96),Z971,Z971⟩,⟨Z1575,(R Z5198 u96 96),Z1575,Z1575⟩,⟨(R (R (R Z2482 u110 110) u111 111) u128 128),Z5675,(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R (R Z2482 u110 110) u111 111) u128 128)⟩⟩,⟨⟨Z333,Z3722,Z7230,Z333⟩,⟨(R (R Z1090 u86 86) u93 93),Z4680,(R (R Z1090 u86 86) u93 93),(R (R Z1090 u86 86) u93 93)⟩,⟨Z1869,Z5289,Z1869,Z1869⟩,⟨Z2651,Z5799,Z2651,Z2651⟩⟩,⟨⟨Z483,Z4038,Z7405,Z483⟩,⟨Z1204,(R Z4830 u90 90),Z1204,Z1204⟩,⟨(R Z2048 u111 111),(R (R Z5440 u86 86) u90 90),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2852,Z6410,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3372,Z6902,(R u1 Z43 1)⟩,⟨Z756,(R Z4344 u86 86),(R Z7693 u118 118),Z756⟩,⟨Z1403,(R Z4982 u90 90),Z1403,Z1403⟩,⟨(R u107 Z2239 107),(R Z5594 u90 90),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3575,Z7041,(R u1 Z200 1)⟩,⟨Z1000,(R Z4530 u93 93),Z1000,Z1000⟩,⟨(R u64 Z1643 64),Z5223,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2509 113),(R (R Z5712 u93 93) u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z354,Z3799,(R Z7296 u16 16),Z354⟩,⟨(R Z1121 u30 30),Z4739,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1889,(R Z5320 u86 86),Z1889,Z1889⟩,⟨Z2673,Z5844,Z2673,Z2673⟩⟩,⟨⟨(R u43 Z532 43),Z4090,Z7436,(R u43 Z532 43)⟩,⟨Z1220,(R Z4855 u93 93),Z1220,Z1220⟩,⟨Z2064,(R (R Z5466 u86 86) u96 96),Z2064,Z2064⟩,⟨Z2893,(R Z6518 u118 118),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3413,(R (R Z6928 u16 16) u118 118),(R u1 Z100 1)⟩,⟨Z821,(R Z4380 u93 93),Z821,Z821⟩,⟨Z1421,(R Z5005 u93 93),Z1421,Z1421⟩,⟨(R u107 Z2271 107),(R Z5617 u90 90),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨(R Z268 u14 14),Z3620,Z7101,(R Z268 u14 14)⟩,⟨Z1022,(R Z4570 u96 96),Z1022,Z1022⟩,⟨Z1770,(R Z5243 u90 90),Z1770,Z1770⟩,⟨(R u49 Z2526 49),(R Z5734 u93 93),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z386,Z3859,(R Z7322 u16 16),Z386⟩,⟨Z1166,Z4776,Z1166,Z1166⟩,⟨Z1964,Z5360,Z1964,Z1964⟩,⟨Z2750,Z6062,Z2750,Z2750⟩⟩,⟨⟨(R Z587 u16 16),(R Z4210 u93 93),Z7507,(R Z587 u16 16)⟩,⟨Z1254,Z4890,Z1254,Z1254⟩,⟨Z2085,(R Z5490 u86 86),Z2085,Z2085⟩,⟨(R u107 Z3028 107),Z6742,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨Z159,Z3491,Z6954,Z159⟩,⟨Z908,(R (R Z4432 u90 90) u96 96),Z908,Z908⟩,⟨Z1449,Z5026,Z1449,Z1449⟩,⟨(R u45 Z2310 45),(R Z5639 u90 90),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z308,Z3679,(R (R Z7184 u16 16) u118 118),Z308⟩,⟨Z1039,Z4632,Z1039,Z1039⟩,⟨(R u107 Z1828 107),(R Z5268 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2602 113),(R Z5763 u96 96),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3998 u90 90),(R Z7348 u16 16),(R u1 Z408 1)⟩,⟨Z1185,(R Z4806 u86 86),Z1185,Z1185⟩,⟨Z2017,(R (R Z5421 u86 86) u96 96),Z2017,Z2017⟩,⟨Z2823,(R Z6234 u16 16),Z2823,Z2823⟩⟩,⟨⟨Z612,Z4244,Z7580,Z612⟩,⟨(R Z1306 u93 93),Z4934,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2101,(R Z5522 u96 96),Z2101,Z2101⟩,⟨(R u122 Z3093 122),Z6788,(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u45 Z3125 45),Z6801,(R u1 Z5 1)⟩,⟨Z617,Z4266,Z7591,Z617⟩,⟨(R (R Z1329 u30 30) u58 58),(R Z4942 u96 96),(R (R Z1329 u30 30) u58 58),(R (R Z1329 u30 30) u58 58)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5533 u93 93),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z164,Z3500,Z6963,Z164⟩,⟨(R (R Z934 u86 86) u90 90),(R Z4448 u90 90),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨(R Z1463 u90 90),Z5036,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R Z5653 u93 93) u96 96),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125)⟩⟩,⟨⟨Z316,Z3686,Z7196,Z316⟩,⟨Z1045,Z4652,Z1045,Z1045⟩,⟨Z1847,(R Z5274 u96 96),Z1847,Z1847⟩,⟨(R u113 Z2614 113),(R Z5770 u96 96),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4012 u96 96),(R (R Z7358 u16 16) u118 118),(R u65 Z449 65)⟩,⟨Z1190,(R Z4813 u90 90),Z1190,Z1190⟩,⟨Z2025,(R Z5426 u86 86),Z2025,Z2025⟩,⟨(R u127 Z2833 127),(R Z6250 u16 16),(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3322,Z6863,(R u65 Z31 65)⟩,⟨(R u94 (R u78 Z709 78) 94),(R (R Z4326 u86 86) u93 93),Z7646,(R u94 (R u78 Z709 78) 94)⟩,⟨Z1388,(R Z4962 u86 86),Z1388,Z1388⟩,⟨(R u43 Z2223 43),Z5568,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z185,Z3547,Z6995,Z185⟩,⟨Z986,Z4496,Z986,Z986⟩,⟨Z1584,(R Z5210 u86 86),Z1584,Z1584⟩,⟨(R u49 Z2490 49),Z5690,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z341,Z3760,Z7235,Z341⟩,⟨Z1098,Z4695,Z1098,Z1098⟩,⟨Z1877,Z5299,Z1877,Z1877⟩,⟨Z2660,Z5811,Z2660,Z2660⟩⟩,⟨⟨(R u78 Z498 78),(R Z4064 u86 86),Z7413,(R u78 Z498 78)⟩,⟨Z1209,(R Z4835 u90 90),Z1209,Z1209⟩,⟨Z2053,(R Z5450 u86 86),Z2053,Z2053⟩,⟨(R u64 Z2858 64),Z6453,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3385,Z6910,(R u65 Z64 65)⟩,⟨(R Z774 u111 111),(R Z4351 u86 86),(R Z7723 u118 118),(R Z774 u111 111)⟩,⟨Z1410,(R Z4988 u90 90),Z1410,Z1410⟩,⟨(R u43 Z2244 43),(R (R Z5601 u90 90) u93 93),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u65 Z227 65),Z3589,(R Z7057 u16 16),(R u65 Z227 65)⟩,⟨Z1005,(R Z4540 u93 93),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5229,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2514 113),(R Z5719 u93 93),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z365,Z3816,(R Z7302 u16 16),Z365⟩,⟨Z1154,Z4744,Z1154,Z1154⟩,⟨(R u109 Z1925 109),(R Z5327 u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2678,Z5863,Z2678,Z2678⟩⟩,⟨⟨(R u107 Z551 107),Z4102,(R Z7464 u118 118),(R u107 Z551 107)⟩,⟨Z1227,(R Z4862 u96 96),Z1227,Z1227⟩,⟨Z2069,(R Z5473 u86 86),Z2069,Z2069⟩,⟨(R u126 (R u122 Z2978 122) 126),Z6630,(R u126 (R u122 Z2978 122) 126),(R u126 (R u122 Z2978 122) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3436,Z6936,(R u65 Z125 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4394,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1426,(R Z5012 u96 96),Z1426,Z1426⟩,⟨(R u107 Z2276 107),(R Z5622 u90 90),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨(R u78 Z282 78),Z3639,Z7129,(R u78 Z282 78)⟩,⟨Z1028,(R Z4580 u96 96),Z1028,Z1028⟩,⟨Z1780,Z5250,Z1780,Z1780⟩,⟨(R u113 Z2551 113),(R Z5743 u93 93),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z395,Z3864,(R Z7329 u16 16),Z395⟩,⟨Z1173,(R Z4784 u86 86),Z1173,Z1173⟩,⟨Z1973,(R Z5378 u96 96),Z1973,Z1973⟩,⟨Z2797,Z6122,Z2797,Z2797⟩⟩,⟨⟨Z592,Z4222,Z7526,Z592⟩,⟨Z1266,(R Z4922 u86 86),Z1266,Z1266⟩,⟨Z2090,(R Z5499 u86 86),Z2090,Z2090⟩,⟨(R u107 Z3041 107),(R Z6766 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R Z6814 u118 118),(R u65 Z19 65)⟩,⟨(R u45 Z638 45),(R Z4276 u96 96),Z7612,(R u45 Z638 45)⟩,⟨Z1362,Z4947,Z1362,Z1362⟩,⟨(R Z2176 u58 58),(R Z5542 u96 96),(R Z2176 u58 58),(R Z2176 u58 58)⟩⟩,⟨⟨Z172,Z3517,(R Z6967 u118 118),Z172⟩,⟨Z957,(R Z4452 u90 90),Z957,Z957⟩,⟨(R Z1487 u30 30),Z5042,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5663 u96 96),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z321,Z3708,Z7215,Z321⟩,⟨Z1056,Z4660,Z1056,Z1056⟩,⟨Z1856,Z5280,Z1856,Z1856⟩,⟨Z2642,(R Z5779 u96 96),Z2642,Z2642⟩⟩,⟨⟨Z463,Z4025,(R (R Z7379 u16 16) u118 118),Z463⟩,⟨Z1194,Z4821,Z1194,Z1194⟩,⟨Z2034,(R (R (R Z5432 u86 86) u90 90) u93 93),Z2034,Z2034⟩,⟨(R u64 Z2842 64),Z6302,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3337,Z6871,(R u1 Z36 1)⟩,⟨Z724,(R (R Z4331 u86 86) u96 96),(R Z7669 u118 118),Z724⟩,⟨Z1392,Z4972,Z1392,Z1392⟩,⟨(R u107 Z2228 107),Z5574,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z189,Z3557,(R Z7012 u118 118),Z189⟩,⟨Z991,Z4504,Z991,Z991⟩,⟨(R u127 Z1616 127),(R Z5214 u86 86),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R u49 Z2496 49),Z5698,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z347,Z3764,(R Z7253 u118 118),Z347⟩,⟨Z1105,Z4710,Z1105,Z1105⟩,⟨Z1882,Z5307,Z1882,Z1882⟩,⟨Z2666,Z5825,Z2666,Z2666⟩⟩,⟨⟨Z512,Z4074,(R Z7419 u118 118),Z512⟩,⟨Z1213,Z4845,Z1213,Z1213⟩,⟨Z2057,(R (R Z5457 u86 86) u93 93),Z2057,Z2057⟩,⟨Z2876,Z6474,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3393,(R Z6919 u16 16),(R u65 Z69 65)⟩,⟨(R u78 Z805 78),(R Z4357 u86 86),(R Z7750 u118 118),(R u78 Z805 78)⟩,⟨Z1414,Z4995,Z1414,Z1414⟩,⟨(R u43 Z2248 43),(R (R Z5608 u90 90) u96 96),(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨(R u65 Z239 65),Z3613,(R (R Z7064 u16 16) u118 118),(R u65 Z239 65)⟩,⟨Z1009,(R Z4556 u96 96),Z1009,Z1009⟩,⟨Z1743,(R (R Z5236 u90 90) u93 93),Z1743,Z1743⟩,⟨(R u113 Z2518 113),(R Z5725 u93 93),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3821,(R Z7308 u16 16),(R Z377 u16 16)⟩,⟨Z1158,Z4748,Z1158,Z1158⟩,⟨Z1939,(R Z5345 u90 90),Z1939,Z1939⟩,⟨(R u49 Z2682 49),Z5990,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z558 107),Z4112,Z7489,(R u107 Z558 107)⟩,⟨Z1246,Z4870,Z1246,Z1246⟩,⟨Z2078,(R Z5477 u86 86),Z2078,Z2078⟩,⟨(R u126 (R u122 Z2989 122) 126),Z6716,(R u126 (R u122 Z2989 122) 126),(R u126 (R u122 Z2989 122) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3462,Z6941,(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4406,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1430,(R Z5016 u96 96),Z1430,Z1430⟩,⟨(R u45 Z2299 45),(R Z5628 u90 90),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z296 u86 86),Z3653,(R Z7173 u16 16),(R Z296 u86 86)⟩,⟨Z1032,Z4604,Z1032,Z1032⟩,⟨(R u43 Z1789 43),(R (R Z5258 u93 93) u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2558 113),(R Z5754 u96 96),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z400,Z3881,(R Z7336 u16 16),Z400⟩,⟨Z1178,Z4795,Z1178,Z1178⟩,⟨(R Z1991 u110 110),Z5399,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u127 Z2815 127),Z6182,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z597,Z4230,Z7570,Z597⟩,⟨Z1278,(R Z4927 u96 96),Z1278,Z1278⟩,⟨Z2094,(R (R Z5511 u90 90) u96 96),Z2094,Z2094⟩,⟨Z3052,(R Z6773 u16 16),Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3282 64),(R Z6825 u118 118),(R u65 Z23 65)⟩,⟨(R u109 Z657 109),Z4298,(R Z7623 u118 118),(R u109 Z657 109)⟩,⟨Z1371,(R Z4954 u86 86),Z1371,Z1371⟩,⟨(R u122 Z2195 122),(R Z5546 u96 96),(R u122 Z2195 122),(R u122 Z2195 122)⟩⟩,⟨⟨Z176,Z3525,Z6975,Z176⟩,⟨Z962,(R Z4460 u90 90),Z962,Z962⟩,⟨Z1572,Z5048,Z1572,Z1572⟩,⟨(R u64 Z2449 64),(R Z5668 u96 96),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z330,Z3716,(R Z7223 u118 118),Z330⟩,⟨Z1065,Z4676,Z1065,Z1065⟩,⟨Z1863,Z5286,Z1863,Z1863⟩,⟨Z2648,Z5792,Z2648,Z2648⟩⟩,⟨⟨Z479,Z4030,Z7398,Z479⟩,⟨Z1201,(R (R Z4827 u90 90) u93 93),Z1201,Z1201⟩,⟨(R Z2044 u111 111),(R (R Z5436 u86 86) u90 90),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2847,Z6378,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3353,Z6890,(R u1 Z40 1)⟩,⟨(R Z748 u16 16),(R Z4337 u86 86),Z7690,(R Z748 u16 16)⟩,⟨Z1397,(R Z4979 u90 90),Z1397,Z1397⟩,⟨(R u107 Z2233 107),(R (R Z5587 u90 90) u93 93),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z193,Z3569,Z7028,Z193⟩,⟨Z996,(R Z4524 u93 93),Z996,Z996⟩,⟨Z1630,(R Z5218 u86 86),Z1630,Z1630⟩,⟨(R u113 Z2506 113),(R (R Z5709 u93 93) u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z351,Z3793,(R Z7293 u16 16),Z351⟩,⟨Z1114,(R Z4736 u86 86),Z1114,Z1114⟩,⟨Z1886,(R (R Z5317 u86 86) u96 96),Z1886,Z1886⟩,⟨Z2670,Z5839,Z2670,Z2670⟩⟩,⟨⟨(R u43 Z528 43),(R Z4082 u96 96),Z7429,(R u43 Z528 43)⟩,⟨Z1217,(R Z4851 u93 93),Z1217,Z1217⟩,⟨Z2061,(R (R Z5461 u86 86) u93 93),Z2061,Z2061⟩,⟨(R (R Z2890 u118 118) u128 128),Z6506,(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3399,(R Z6925 u16 16),Z88⟩,⟨(R u78 Z814 78),(R Z4370 u90 90),(R Z7763 u118 118),(R u78 Z814 78)⟩,⟨Z1418,(R (R Z5002 u93 93) u96 96),Z1418,Z1418⟩,⟨(R u43 Z2252 43),(R (R Z5612 u90 90) u96 96),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z251,Z3617,Z7087,Z251⟩,⟨Z1019,(R Z4564 u96 96),Z1019,Z1019⟩,⟨Z1755,(R Z5240 u90 90),Z1755,Z1755⟩,⟨Z2522,(R Z5729 u93 93),Z2522,Z2522⟩⟩,⟨⟨Z382,Z3830,(R (R Z7316 u16 16) u118 118),Z382⟩,⟨Z1162,Z4772,Z1162,Z1162⟩,⟨Z1956,(R Z5353 u96 96),Z1956,Z1956⟩,⟨(R u113 Z2720 113),Z6050,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z579,Z4200,Z7501,Z579⟩,⟨(R (R Z1251 u86 86) u96 96),Z4885,(R (R Z1251 u86 86) u96 96),(R (R Z1251 u86 86) u96 96)⟩,⟨Z2082,(R Z5485 u86 86),Z2082,Z2082⟩,⟨(R u43 Z3009 43),Z6725,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨Z150,Z3467,Z6948,Z150⟩,⟨Z905,(R (R Z4426 u90 90) u93 93),Z905,Z905⟩,⟨Z1437,Z5022,Z1437,Z1437⟩,⟨(R u45 Z2306 45),(R Z5634 u90 90),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z304,Z3671,(R Z7177 u16 16),Z304⟩,⟨Z1036,Z4624,Z1036,Z1036⟩,⟨(R u107 Z1815 107),(R Z5263 u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2578 49),(R Z5758 u96 96),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z404,Z3982,(R Z7343 u16 16),Z404⟩,⟨Z1182,(R (R Z4802 u86 86) u93 93),Z1182,Z1182⟩,⟨Z1996,Z5412,Z1996,Z1996⟩,⟨Z2820,Z6214,Z2820,Z2820⟩⟩,⟨⟨Z607,Z4238,(R Z7574 u118 118),Z607⟩,⟨(R (R Z1302 u90 90) u93 93),Z4931,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2098,(R Z5517 u90 90),Z2098,Z2098⟩,⟨(R u122 Z3080 122),Z6780,(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3318,Z6842,(R u65 Z27 65)⟩,⟨(R u78 Z702 78),(R (R Z4318 u86 86) u90 90),Z7638,(R u78 Z702 78)⟩,⟨Z1382,(R Z4958 u86 86),Z1382,Z1382⟩,⟨(R u43 Z2212 43),Z5554,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z181,Z3540,Z6984,Z181⟩,⟨Z979,(R Z4476 u96 96),Z979,Z979⟩,⟨Z1577,Z5203,Z1577,Z1577⟩,⟨(R (R Z2483 u110 110) u111 111),Z5676,(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩⟩,⟨⟨Z334,Z3724,Z7231,Z334⟩,⟨(R Z1091 u86 86),Z4682,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1870,Z5292,Z1870,Z1870⟩,⟨Z2652,Z5803,Z2652,Z2652⟩⟩,⟨⟨(R Z485 u14 14),Z4040,Z7406,(R Z485 u14 14)⟩,⟨Z1205,(R Z4831 u90 90),Z1205,Z1205⟩,⟨Z2049,(R (R Z5443 u86 86) u93 93),Z2049,Z2049⟩,⟨Z2853,Z6422,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3373,Z6903,(R u1 Z44 1)⟩,⟨Z758,(R Z4346 u86 86),Z7694,Z758⟩,⟨Z1404,(R Z4983 u90 90),Z1404,Z1404⟩,⟨(R u107 Z2240 107),(R Z5595 u90 90),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3577,Z7047,(R u1 Z206 1)⟩,⟨Z1001,(R Z4532 u93 93),Z1001,Z1001⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5224 u93 93),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2510 113),(R (R Z5713 u93 93) u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z356,Z3800,(R Z7297 u16 16),Z356⟩,⟨Z1148,(R Z4740 u93 93),Z1148,Z1148⟩,⟨Z1890,(R Z5321 u86 86),Z1890,Z1890⟩,⟨Z2674,Z5847,Z2674,Z2674⟩⟩,⟨⟨(R u107 Z542 107),Z4092,Z7438,(R u107 Z542 107)⟩,⟨Z1221,(R Z4856 u93 93),Z1221,Z1221⟩,⟨Z2065,(R (R Z5467 u86 86) u96 96),Z2065,Z2065⟩,⟨(R u122 (R u113 Z2921 113) 122),Z6542,(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3417,Z6932,(R u65 Z115 65)⟩,⟨(R Z828 u96 96),(R Z4382 u96 96),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1422,(R Z5006 u93 93),Z1422,Z1422⟩,⟨(R u107 Z2272 107),(R Z5618 u90 90),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R Z269 u14 14),Z3632,Z7102,(R Z269 u14 14)⟩,⟨Z1024,(R Z4572 u96 96),Z1024,Z1024⟩,⟨Z1772,(R Z5244 u90 90),Z1772,Z1772⟩,⟨(R u49 Z2528 49),(R Z5735 u93 93),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z387,Z3860,(R Z7325 u16 16),Z387⟩,⟨Z1167,Z4777,Z1167,Z1167⟩,⟨Z1965,(R (R Z5363 u93 93) u96 96),Z1965,Z1965⟩,⟨(R Z2755 u62 62),Z6074,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4212 u93 93),(R Z7508 u118 118),(R Z588 u16 16)⟩,⟨Z1255,Z4891,Z1255,Z1255⟩,⟨Z2086,(R Z5491 u86 86),Z2086,Z2086⟩,⟨(R u127 (R u107 Z3031 107) 127),(R Z6748 u16 16),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩⟩,⟨⟨⟨Z160,Z3493,(R Z6955 u118 118),Z160⟩,⟨Z925,(R Z4438 u90 90),Z925,Z925⟩,⟨Z1459,Z5029,Z1459,Z1459⟩,⟨(R u45 Z2311 45),(R Z5640 u90 90),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z309,Z3680,(R Z7185 u16 16),Z309⟩,⟨Z1040,Z4636,Z1040,Z1040⟩,⟨Z1833,(R Z5269 u96 96),Z1833,Z1833⟩,⟨(R u113 Z2603 113),(R Z5764 u96 96),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4000 u90 90),(R (R Z7349 u16 16) u118 118),(R u1 Z414 1)⟩,⟨Z1186,(R Z4807 u86 86),Z1186,Z1186⟩,⟨Z2018,(R Z5422 u86 86),Z2018,Z2018⟩,⟨(R u127 Z2827 127),(R Z6235 u16 16),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z613,(R Z4254 u86 86),Z7582,Z613⟩,⟨Z1309,(R Z4937 u86 86),Z1309,Z1309⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5527,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u122 Z3094 122),(R Z6789 u118 118),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3255 127),Z6806,(R u1 Z8 1)⟩,⟨Z618,(R Z4270 u93 93),Z7592,Z618⟩,⟨(R (R Z1330 u30 30) u58 58),Z4944,(R (R Z1330 u30 30) u58 58),(R (R Z1330 u30 30) u58 58)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5537 u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z165,Z3501,Z6964,Z165⟩,⟨Z936,(R Z4449 u90 90),Z936,Z936⟩,⟨(R Z1464 u96 96),Z5037,(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨(R u45 Z2330 45),(R Z5658 u93 93),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z317,Z3688,(R Z7198 u118 118),Z317⟩,⟨Z1046,Z4654,Z1046,Z1046⟩,⟨Z1849,Z5277,Z1849,Z1849⟩,⟨(R u113 Z2616 113),(R Z5771 u96 96),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z455,Z4016,(R (R Z7373 u16 16) u118 118),Z455⟩,⟨Z1191,Z4814,Z1191,Z1191⟩,⟨Z2026,(R Z5427 u86 86),Z2026,Z2026⟩,⟨Z2836,(R Z6254 u16 16),Z2836,Z2836⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3325,Z6864,(R u65 Z32 65)⟩,⟨(R u94 (R u78 Z711 78) 94),(R (R Z4328 u86 86) u93 93),Z7647,(R u94 (R u78 Z711 78) 94)⟩,⟨Z1389,(R Z4963 u86 86),Z1389,Z1389⟩,⟨(R u43 Z2224 43),Z5569,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z186,Z3550,Z6996,Z186⟩,⟨Z988,Z4498,Z988,Z988⟩,⟨Z1586,(R (R Z5211 u86 86) u93 93),Z1586,Z1586⟩,⟨(R u49 Z2491 49),Z5693,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z343,Z3761,Z7242,Z343⟩,⟨Z1099,Z4696,Z1099,Z1099⟩,⟨Z1878,Z5300,Z1878,Z1878⟩,⟨Z2662,Z5817,Z2662,Z2662⟩⟩,⟨⟨Z500,Z4066,Z7415,Z500⟩,⟨Z1210,(R Z4839 u96 96),Z1210,Z1210⟩,⟨Z2054,(R Z5451 u86 86),Z2054,Z2054⟩,⟨Z2863,Z6454,Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3388,(R Z6913 u118 118),(R u65 Z65 65)⟩,⟨(R Z775 u111 111),(R Z4352 u86 86),Z7724,(R Z775 u111 111)⟩,⟨Z1411,(R Z4992 u96 96),Z1411,Z1411⟩,⟨(R u43 Z2245 43),(R (R Z5603 u90 90) u93 93),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R u65 Z232 65),Z3591,(R Z7058 u16 16),(R u65 Z232 65)⟩,⟨Z1006,(R Z4542 u93 93),Z1006,Z1006⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5231,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),(R Z5720 u93 93),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z366,Z3817,(R (R Z7303 u16 16) u118 118),Z366⟩,⟨Z1155,Z4745,Z1155,Z1155⟩,⟨(R u109 Z1930 109),Z5335,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2679,Z5962,Z2679,Z2679⟩⟩,⟨⟨(R u107 Z554 107),Z4104,(R Z7470 u118 118),(R u107 Z554 107)⟩,⟨Z1233,(R Z4863 u96 96),Z1233,Z1233⟩,⟨Z2072,(R Z5474 u86 86),Z2072,Z2072⟩,⟨(R u126 (R u122 Z2983 122) 126),(R Z6638 u118 118),(R u126 (R u122 Z2983 122) 126),(R u126 (R u122 Z2983 122) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3437,Z6938,(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4398,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1427,(R Z5013 u96 96),Z1427,Z1427⟩,⟨(R u107 Z2277 107),(R Z5625 u90 90),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u78 Z284 78),Z3641,Z7147,(R u78 Z284 78)⟩,⟨Z1029,Z4592,Z1029,Z1029⟩,⟨Z1781,Z5252,Z1781,Z1781⟩,⟨(R u113 Z2552 113),(R Z5744 u93 93),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z396,Z3866,(R Z7332 u16 16),Z396⟩,⟨Z1175,Z4785,Z1175,Z1175⟩,⟨Z1976,(R Z5379 u96 96),Z1976,Z1976⟩,⟨(R Z2808 u63 63),Z6130,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨Z593,Z4224,(R Z7527 u118 118),Z593⟩,⟨Z1270,Z4923,Z1270,Z1270⟩,⟨Z2091,(R Z5500 u86 86),Z2091,Z2091⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z6767 u16 16),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R u127 (R Z3262 u111 111) 127) u128 128),Z6819,(R u65 Z20 65)⟩,⟨(R u109 (R u78 Z648 78) 109),Z4284,(R Z7614 u118 118),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1364,Z4948,Z1364,Z1364⟩,⟨Z2177,(R Z5543 u96 96),Z2177,Z2177⟩⟩,⟨⟨Z173,Z3519,Z6971,Z173⟩,⟨Z958,(R Z4454 u90 90),Z958,Z958⟩,⟨(R Z1488 u30 30),Z5043,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5664 u96 96),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z323,Z3712,Z7216,Z323⟩,⟨Z1057,Z4662,Z1057,Z1057⟩,⟨Z1858,Z5281,Z1858,Z1858⟩,⟨Z2645,(R Z5780 u96 96),Z2645,Z2645⟩⟩,⟨⟨Z469,Z4026,(R Z7383 u16 16),Z469⟩,⟨Z1197,Z4822,Z1197,Z1197⟩,⟨Z2038,(R (R (R Z5433 u86 86) u90 90) u96 96),Z2038,Z2038⟩,⟨Z2843,(R Z6334 u118 118),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3339,Z6884,(R u1 Z37 1)⟩,⟨Z741,(R (R Z4332 u86 86) u96 96),Z7673,Z741⟩,⟨Z1393,Z4974,Z1393,Z1393⟩,⟨(R u107 Z2229 107),Z5577,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z190,Z3563,(R Z7018 u118 118),Z190⟩,⟨Z992,(R (R Z4514 u93 93) u96 96),Z992,Z992⟩,⟨(R u127 Z1617 127),(R Z5215 u86 86),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u49 Z2499 49),Z5699,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z348,Z3765,(R Z7283 u118 118),Z348⟩,⟨Z1107,Z4712,Z1107,Z1107⟩,⟨Z1883,(R (R Z5314 u86 86) u90 90),Z1883,Z1883⟩,⟨Z2667,Z5828,Z2667,Z2667⟩⟩,⟨⟨(R u43 Z519 43),Z4076,Z7423,(R u43 Z519 43)⟩,⟨Z1214,Z4846,Z1214,Z1214⟩,⟨Z2058,(R (R Z5458 u86 86) u93 93),Z2058,Z2058⟩,⟨Z2885,(R Z6478 u118 118),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3394,(R Z6920 u16 16),(R u65 Z70 65)⟩,⟨(R u78 Z807 78),(R Z4358 u86 86),(R Z7755 u118 118),(R u78 Z807 78)⟩,⟨Z1415,Z4997,Z1415,Z1415⟩,⟨(R u43 Z2249 43),(R (R Z5609 u90 90) u96 96),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z244,Z3614,Z7069,Z244⟩,⟨Z1016,(R Z4558 u96 96),Z1016,Z1016⟩,⟨Z1746,(R (R Z5237 u90 90) u96 96),Z1746,Z1746⟩,⟨(R u113 Z2519 113),(R Z5726 u93 93),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3823,(R Z7309 u16 16),(R Z378 u16 16)⟩,⟨Z1159,(R Z4769 u86 86),Z1159,Z1159⟩,⟨Z1943,(R Z5347 u90 90),Z1943,Z1943⟩,⟨(R u49 Z2688 49),Z6006,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z559,(R Z4194 u86 86),Z7490,Z559⟩,⟨(R (R Z1248 u86 86) u96 96),Z4877,(R (R Z1248 u86 86) u96 96),(R (R Z1248 u86 86) u96 96)⟩,⟨Z2079,(R Z5478 u86 86),Z2079,Z2079⟩,⟨(R u122 (R Z2996 u90 90) 122),Z6718,(R u122 (R Z2996 u90 90) 122),(R u122 (R Z2996 u90 90) 122)⟩⟩⟩,⟨⟨⟨Z139,Z3463,(R Z6942 u118 118),Z139⟩,⟨(R u113 (R u65 Z876 65) 113),Z4410,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1431,(R Z5017 u96 96),Z1431,Z1431⟩,⟨(R u45 Z2300 45),(R Z5629 u90 90),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z300,Z3654,(R Z7174 u16 16),Z300⟩,⟨Z1033,Z4608,Z1033,Z1033⟩,⟨(R u43 Z1801 43),(R Z5259 u93 93),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2575,(R Z5755 u96 96),Z2575,Z2575⟩⟩,⟨⟨Z401,(R Z3923 u90 90),(R Z7337 u16 16),Z401⟩,⟨Z1179,(R Z4799 u86 86),Z1179,Z1179⟩,⟨(R (R Z1993 u110 110) u118 118),Z5403,(R (R Z1993 u110 110) u118 118),(R (R Z1993 u110 110) u118 118)⟩,⟨Z2816,Z6186,Z2816,Z2816⟩⟩,⟨⟨Z599,Z4232,Z7571,Z599⟩,⟨Z1280,Z4928,Z1280,Z1280⟩,⟨Z2095,(R Z5513 u90 90),Z2095,Z2095⟩,⟨(R u64 Z3057 64),(R Z6774 u16 16),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3283 64),Z6826,(R u65 Z24 65)⟩,⟨(R u109 Z659 109),Z4302,Z7633,(R u109 Z659 109)⟩,⟨Z1374,(R (R Z4955 u86 86) u93 93),Z1374,Z1374⟩,⟨(R u122 Z2201 122),(R Z5547 u96 96),(R u122 Z2201 122),(R u122 Z2201 122)⟩⟩,⟨⟨Z177,Z3528,Z6977,Z177⟩,⟨Z967,(R Z4470 u93 93),Z967,Z967⟩,⟨Z1573,Z5051,Z1573,Z1573⟩,⟨(R Z2457 u16 16),(R Z5669 u96 96),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z331,Z3719,Z7227,Z331⟩,⟨Z1068,Z4678,Z1068,Z1068⟩,⟨Z1866,Z5287,Z1866,Z1866⟩,⟨Z2649,Z5796,Z2649,Z2649⟩⟩,⟨⟨(R Z480 u14 14),Z4032,Z7399,(R Z480 u14 14)⟩,⟨Z1202,(R (R Z4828 u90 90) u96 96),Z1202,Z1202⟩,⟨(R Z2046 u111 111),(R (R Z5438 u86 86) u90 90),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u64 Z2849 64),Z6402,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3357,Z6895,(R u1 Z41 1)⟩,⟨(R Z749 u16 16),(R Z4338 u86 86),Z7691,(R Z749 u16 16)⟩,⟨Z1398,(R (R Z4980 u90 90) u93 93),Z1398,Z1398⟩,⟨(R u107 Z2234 107),(R (R Z5588 u90 90) u96 96),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z194,Z3572,(R Z7037 u16 16),Z194⟩,⟨Z997,(R Z4526 u93 93),Z997,Z997⟩,⟨(R u64 Z1632 64),(R Z5219 u86 86),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2507 113),(R (R Z5710 u93 93) u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z352,Z3794,(R Z7294 u16 16),Z352⟩,⟨(R Z1116 u30 30),Z4737,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z1887,(R Z5318 u86 86),Z1887,Z1887⟩,⟨Z2671,Z5840,Z2671,Z2671⟩⟩,⟨⟨(R u43 Z530 43),(R Z4084 u96 96),(R Z7430 u118 118),(R u43 Z530 43)⟩,⟨Z1218,(R Z4853 u93 93),Z1218,Z1218⟩,⟨Z2062,(R (R Z5464 u86 86) u96 96),Z2062,Z2062⟩,⟨(R Z2891 u128 128),Z6510,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3401,(R Z6926 u16 16),(R u1 Z89 1)⟩,⟨(R u78 Z816 78),Z4374,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1419,(R Z5003 u93 93),Z1419,Z1419⟩,⟨(R u107 Z2269 107),(R (R Z5613 u90 90) u96 96),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z260,Z3618,Z7095,Z260⟩,⟨Z1020,(R Z4566 u96 96),Z1020,Z1020⟩,⟨Z1768,(R Z5241 u90 90),Z1768,Z1768⟩,⟨(R u49 Z2523 49),(R Z5732 u93 93),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z383,Z3854,(R Z7320 u16 16),Z383⟩,⟨Z1164,(R Z4774 u96 96),Z1164,Z1164⟩,⟨Z1959,Z5358,Z1959,Z1959⟩,⟨(R u113 Z2726 113),Z6054,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z585,(R Z4202 u90 90),Z7502,Z585⟩,⟨(R Z1252 u96 96),Z4886,(R Z1252 u96 96),(R Z1252 u96 96)⟩,⟨Z2083,(R Z5488 u86 86),Z2083,Z2083⟩,⟨(R u43 Z3015 43),(R Z6727 u118 118),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨Z152,Z3488,Z6949,Z152⟩,⟨Z906,(R (R Z4428 u90 90) u93 93),Z906,Z906⟩,⟨Z1447,Z5023,Z1447,Z1447⟩,⟨(R u45 Z2307 45),(R Z5635 u90 90),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z305,Z3672,(R Z7178 u16 16),Z305⟩,⟨Z1037,Z4626,Z1037,Z1037⟩,⟨(R u107 Z1818 107),(R Z5264 u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2579 49),(R Z5761 u96 96),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z405,Z3984,(R Z7346 u16 16),Z405⟩,⟨Z1183,(R (R Z4803 u86 86) u96 96),Z1183,Z1183⟩,⟨Z2003,(R (R Z5418 u86 86) u90 90),Z2003,Z2003⟩,⟨(R u127 Z2821 127),(R Z6218 u118 118),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨Z608,Z4240,Z7575,Z608⟩,⟨(R Z1304 u90 90),Z4932,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2099,(R Z5518 u90 90),Z2099,Z2099⟩,⟨(R u122 Z3082 122),Z6781,(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3319,Z6843,(R u65 Z28 65)⟩,⟨(R u94 (R u78 Z703 78) 94),(R (R Z4320 u86 86) u90 90),(R Z7639 u118 118),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1383,(R Z4959 u86 86),Z1383,Z1383⟩,⟨(R u43 Z2213 43),Z5560,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z182,Z3542,(R Z6988 u118 118),Z182⟩,⟨Z983,Z4486,Z983,Z983⟩,⟨Z1578,Z5205,Z1578,Z1578⟩,⟨(R (R (R Z2484 u110 110) u111 111) u128 128),Z5681,(R (R (R Z2484 u110 110) u111 111) u128 128),(R (R (R Z2484 u110 110) u111 111) u128 128)⟩⟩,⟨⟨Z335,Z3756,Z7232,Z335⟩,⟨(R (R Z1093 u86 86) u93 93),Z4684,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z1873,Z5293,Z1873,Z1873⟩,⟨Z2653,Z5804,Z2653,Z2653⟩⟩,⟨⟨(R u78 Z486 78),Z4054,(R Z7407 u118 118),(R u78 Z486 78)⟩,⟨Z1206,(R Z4832 u90 90),Z1206,Z1206⟩,⟨Z2050,(R (R Z5444 u86 86) u96 96),Z2050,Z2050⟩,⟨(R u64 Z2854 64),Z6430,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3375,Z6904,(R u1 Z45 1)⟩,⟨Z764,(R Z4348 u86 86),Z7705,Z764⟩,⟨Z1407,(R Z4984 u90 90),Z1407,Z1407⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R (R Z5598 u90 90) u93 93) u96 96),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨(R u65 Z221 65),Z3578,(R Z7053 u16 16),(R u65 Z221 65)⟩,⟨Z1002,(R Z4534 u93 93),Z1002,Z1002⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5225 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z5714 u93 93) u96 96),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z357,Z3810,(R Z7299 u16 16),Z357⟩,⟨Z1149,(R Z4741 u96 96),Z1149,Z1149⟩,⟨(R u45 Z1892 45),(R Z5322 u86 86),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2675,Z5853,Z2675,Z2675⟩⟩,⟨⟨(R u107 Z545 107),Z4094,(R Z7440 u118 118),(R u107 Z545 107)⟩,⟨Z1222,(R Z4859 u96 96),Z1222,Z1222⟩,⟨Z2066,(R (R Z5468 u86 86) u96 96),Z2066,Z2066⟩,⟨(R u122 (R u113 Z2928 113) 122),Z6545,(R u122 (R u113 Z2928 113) 122),(R u122 (R u113 Z2928 113) 122)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3432,Z6933,(R u65 Z116 65)⟩,⟨Z830,(R Z4384 u96 96),Z830,Z830⟩,⟨Z1423,(R Z5007 u93 93),Z1423,Z1423⟩,⟨(R u107 Z2273 107),(R Z5619 u90 90),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R Z272 u14 14),Z3633,Z7108,(R Z272 u14 14)⟩,⟨Z1025,(R Z4574 u96 96),Z1025,Z1025⟩,⟨Z1775,(R Z5247 u93 93),Z1775,Z1775⟩,⟨(R u49 Z2529 49),(R Z5738 u93 93),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z391,Z3861,(R Z7326 u16 16),Z391⟩,⟨Z1169,Z4778,Z1169,Z1169⟩,⟨Z1967,(R Z5369 u93 93),Z1967,Z1967⟩,⟨(R Z2756 u62 62),Z6078,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z589,(R Z4214 u96 96),Z7512,Z589⟩,⟨Z1257,Z4894,Z1257,Z1257⟩,⟨Z2087,(R Z5494 u86 86),Z2087,Z2087⟩,⟨(R u107 Z3033 107),Z6758,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨Z161,Z3495,Z6959,Z161⟩,⟨(R (R Z930 u86 86) u90 90),(R Z4442 u90 90),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨(R (R Z1460 u90 90) u96 96),Z5030,(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u109 Z2322 109),(R Z5643 u90 90),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z310,Z3682,Z7189,Z310⟩,⟨Z1041,Z4638,Z1041,Z1041⟩,⟨Z1837,(R Z5270 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R Z5765 u96 96),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z429,Z4002,(R Z7354 u16 16),Z429⟩,⟨Z1187,(R Z4808 u86 86),Z1187,Z1187⟩,⟨Z2020,(R Z5423 u86 86),Z2020,Z2020⟩,⟨(R u127 Z2828 127),(R Z6238 u16 16),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z614,(R Z4256 u86 86),(R Z7584 u118 118),Z614⟩,⟨Z1310,(R Z4939 u90 90),Z1310,Z1310⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5528,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3098,Z6794,Z3098,Z3098⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34258 ok34258)
