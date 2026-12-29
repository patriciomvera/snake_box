import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s29643 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 34560669888) (lf 8599300335509524) (lf 3589)) (node (lf 8033879178167428) (lf 14038120544272) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 16793237021) (lf 25801293852) (lf 16793237021) (lf 16793237021)) (node (lf 6237280849675981850) (lf 8881055292500026) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 22720877191) (lf 209815) (lf 6908254392180778) (lf 22720877191)) (node (lf 6051088909) (lf 8950868644239376) (lf 6051088909) (lf 6051088909)) (node (lf 25683648159) (lf 8949633572697118) (lf 25683648159) (lf 25683648159)) (node (lf 26511909) (lf 14525079255052) (lf 26511909) (lf 26511909))) (node (node (lf 7259959083474570) (lf 215971) (lf 8601229849581628) (lf 7259959083474570)) (node (lf 32123997839) (lf 17340694551576) (lf 32123997839) (lf 32123997839)) (node (lf 31327621829) (lf 24472742956) (lf 31327621829) (lf 31327621829)) (node (lf 17349179185324) (lf 6909074462504968) (lf 17349179185324) (lf 17349179185324))) (node (node (lf 6564361) (lf 51204136) (lf 6564361) (lf 6564361)) (node (lf 32930883221) (lf 14039999593500) (lf 32930883221) (lf 32930883221)) (node (lf 54894281) (lf 7190830224801844) (lf 54894281) (lf 54894281)) (node (lf 33355323) (lf 6909212438330380) (lf 33355323) (lf 33355323)))) (node (node (node (lf 83603) (lf 215313) (lf 8174478674646052) (lf 83603)) (node (lf 6587436581) (lf 7048438636105744) (lf 6587436581) (lf 6587436581)) (node (lf 34006726317) (lf 17482429013020) (lf 34006726317) (lf 34006726317)) (node (lf 32815693) (lf 28504533056) (lf 32815693) (lf 32815693))) (node (node (lf 53287563) (lf 212301) (lf 9020141366966314) (lf 53287563)) (node (lf 23801976461) (lf 24979716120) (lf 23801976461) (lf 23801976461)) (node (lf 50691761) (lf 27690310686) (lf 50691761) (lf 50691761)) (node (lf 27577895) (lf 14527771484202) (lf 27577895) (lf 27577895))) (node (node (lf 4902734445166467080) (lf 217471) (lf 4902734445166467080) (lf 4902734445166467080)) (node (lf 10700453749739536) (lf 24459111448) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 61709003) (lf 14041890199596) (lf 61709003) (lf 61709003)) (node (lf 17486886575278) (lf 6624438924614668) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 8194894349) (lf 51213370) (lf 8194894349) (lf 8194894349)) (node (lf 10915272581735446) (lf 13766999693340) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 15725791765) (lf 14592719759412) (lf 15725791765) (lf 15725791765)) (node (lf 6849983639570143324) (lf 6625951021549582) (lf 6849983639570143324) (lf 6849983639570143324)))) (node (node (node (lf 39131781) (lf 218399) (lf 8319476771639332) (lf 39131781)) (node (lf 61166247) (lf 23391656976) (lf 61166247) (lf 61166247)) (node (lf 8740695599) (lf 7189178004557854) (lf 8740695599) (lf 8740695599)) (node (lf 67221720) (lf 34143796296) (lf 67221720) (lf 67221720))) (node (node (lf 23257750149) (lf 210263) (lf 9020142172272688) (lf 23257750149)) (node (lf 8316454338906252) (lf 14589757504536) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 5840189336935760900) (lf 8948810281147432) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 31332864681) (lf 6905775927597064) (lf 31332864681) (lf 31332864681))) (node (node (lf 39660179) (lf 17480957361168) (lf 39660179) (lf 39660179)) (node (lf 7933291059) (lf 50364440) (lf 7933291059) (lf 7933291059)) (node (lf 31864494733) (lf 12392891181102) (lf 31864494733) (lf 31864494733)) (node (lf 16807930421) (lf 6203738284902412) (lf 16807930421) (lf 16807930421))) (node (node (lf 17055257) (lf 55617603) (lf 17055257) (lf 17055257)) (node (lf 47802536) (lf 17478134029340) (lf 47802536) (lf 47802536)) (node (lf 36375) (lf 8950049110786102) (lf 36375) (lf 36375)) (node (lf 9024618900863164) (lf 6203739358644244) (lf 9024618900863164) (lf 9024618900863164)))) (node (node (node (lf 52240007) (lf 212277) (lf 6697285060158502) (lf 52240007)) (node (lf 25144679083) (lf 6768200607888400) (lf 25144679083) (lf 25144679083)) (node (lf 25954186935) (lf 7471477617092638) (lf 25954186935) (lf 25954186935)) (node (lf 124651) (lf 17344989556814) (lf 124651) (lf 124651))) (node (node (lf 10615537167) (lf 201065) (lf 8316592432643122) (lf 10615537167)) (node (lf 8468057615) (lf 12530044393496) (lf 8468057615) (lf 8468057615)) (node (lf 54365831) (lf 27424495656) (lf 54365831) (lf 54365831)) (node (lf 121453) (lf 8174062599686152) (lf 121453) (lf 121453))) (node (node (lf 24198325380) (lf 26216517660) (lf 24198325380) (lf 24198325380)) (node (lf 92725) (lf 28485658648) (lf 92725) (lf 92725)) (node (lf 32132931271) (lf 8881053681887278) (lf 32132931271) (lf 32132931271)) (node (lf 66973427) (lf 9018900389843980) (lf 66973427) (lf 66973427))) (node (node (lf 84517) (lf 12801165242384) (lf 84517) (lf 84517)) (node (lf 33738815147) (lf 47737884) (lf 33738815147) (lf 33738815147)) (node (lf 31765077) (lf 7190831030108218) (lf 31765077) (lf 31765077)) (node (lf 17626477227246) (lf 8597101312237588) (lf 17626477227246) (lf 17626477227246))))) (node (node (node (node (lf 69253) (lf 208131) (lf 8601361919826964) (lf 69253)) (node (lf 7394316839) (lf 17474107488272) (lf 7394316839) (lf 7394316839)) (node (lf 16794286621) (lf 52465692) (lf 16794286621) (lf 16794286621)) (node (lf 113307) (lf 17342305202234) (lf 113307) (lf 113307))) (node (node (lf 11564235426948) (lf 220481) (lf 9019316733239338) (lf 11564235426948)) (node (lf 14641550861) (lf 37810192) (lf 14641550861) (lf 14641550861)) (node (lf 8950050334534830) (lf 25811255326) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 61196965) (lf 14525081352212) (lf 61196965) (lf 61196965))) (node (node (lf 4464141) (lf 199555) (lf 8319480261300286) (lf 4464141)) (node (lf 8386960926002318) (lf 13218315528216) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 31327621769) (lf 7471891813004332) (lf 31327621769) (lf 31327621769)) (node (lf 17074804303) (lf 8597924335351816) (lf 17074804303) (lf 17074804303))) (node (node (lf 15481371) (lf 23128240172) (lf 15481371) (lf 15481371)) (node (lf 47532693) (lf 17475986537500) (lf 47532693) (lf 47532693)) (node (lf 54893201) (lf 8879680097648692) (lf 54893201) (lf 54893201)) (node (lf 66451131) (lf 8316999649232908) (lf 66451131) (lf 66451131)))) (node (node (node (lf 3412485) (lf 211225) (lf 6697147352768548) (lf 3412485)) (node (lf 14105727527) (lf 8878025998356496) (lf 14105727527) (lf 14105727527)) (node (lf 34006723245) (lf 17483234322460) (lf 34006723245) (lf 34006723245)) (node (lf 113357) (lf 50393152) (lf 113357) (lf 113357))) (node (node (lf 53302923) (lf 210255) (lf 8598066337709098) (lf 53302923)) (node (lf 31855040141) (lf 28476192792) (lf 31855040141) (lf 31855040141)) (node (lf 67470013) (lf 8881051534403614) (lf 67470013) (lf 67470013)) (node (lf 62770887) (lf 16795916888106) (lf 62770887) (lf 62770887))) (node (node (lf 23794622089) (lf 26210220048) (lf 23794622089) (lf 23794622089)) (node (lf 23802499729) (lf 13768878748696) (lf 23802499729) (lf 23802499729)) (node (lf 10891856397) (lf 28499290156) (lf 10891856397) (lf 10891856397)) (node (lf 6669628066400871474) (lf 5850795049756684) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 16530959) (lf 51216448) (lf 16530959) (lf 16530959)) (node (lf 48064167) (lf 17477865592860) (lf 48064167) (lf 48064167)) (node (lf 6128982939130169364) (lf 33870116916) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 6849877879488034876) (lf 8314938333350926) (lf 6849877879488034876) (lf 6849877879488034876)))) (node (node (node (lf 51718789) (lf 204069) (lf 6204154091426854) (lf 51718789)) (node (lf 31319216805) (lf 7049263269832720) (lf 31319216805) (lf 31319216805)) (node (lf 17062723103) (lf 8948396622106654) (lf 17062723103) (lf 17062723103)) (node (lf 54887) (lf 8880645391555660) (lf 54887) (lf 54887))) (node (node (lf 11839114384516) (lf 218455) (lf 8317004481071152) (lf 11839114384516)) (node (lf 8468586027) (lf 17475986537496) (lf 8468586027) (lf 8468586027)) (node (lf 30791801541) (lf 8949222598010920) (lf 30791801541) (lf 30791801541)) (node (lf 31333126312) (lf 6624438387743752) (lf 31333126312) (lf 31333126312))) (node (node (lf 7400970914441363) (lf 26221245464) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 5514450355327091730) (lf 14595394670616) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 7754883078391948) (lf 8878992097569838) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 34021419701) (lf 8174063136557068) (lf 34021419701) (lf 34021419701))) (node (node (lf 17054225) (lf 66160252) (lf 17054225) (lf 17054225)) (node (lf 8471737907) (lf 14042952394780) (lf 8471737907) (lf 8471737907)) (node (lf 111303) (lf 14043232376886) (lf 111303) (lf 111303)) (node (lf 130687) (lf 6626089265810452) (lf 130687) (lf 130687)))) (node (node (node (lf 70153) (lf 210231) (lf 8597928361883686) (lf 70153)) (node (lf 31590276779) (lf 12801181512720) (lf 31590276779) (lf 31590276779)) (node (lf 25954184879) (lf 8949221255833630) (lf 25954184879) (lf 25954184879)) (node (lf 124579) (lf 34146942036) (lf 124579) (lf 124579))) (node (node (lf 21378702983) (lf 209261) (lf 8316593774820412) (lf 21378702983)) (node (lf 23802500751) (lf 14591636559896) (lf 23802500751) (lf 23802500751)) (node (lf 9816541705) (lf 34135407656) (lf 9816541705) (lf 9816541705)) (node (lf 12814616116631596) (lf 6626087655197704) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 14592727393412) (lf 25812566044) (lf 14592727393412) (lf 14592727393412)) (node (lf 7126927893) (lf 66123800) (lf 7126927893) (lf 7126927893)) (node (lf 16383207118022) (lf 17340694589486) (lf 16383207118022) (lf 16383207118022)) (node (lf 17487962426550) (lf 8174887770284044) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 5263725831013024772) (lf 37761040) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8809175004828826) (lf 13219120837660) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 31765017) (lf 13219135520826) (lf 31765017) (lf 31765017)) (node (lf 17557085609150) (lf 6909076073117716) (lf 17557085609150) (lf 17557085609150))))) (node (node (node (node (lf 99973) (lf 222127) (lf 6626091413294116) (lf 99973)) (node (lf 24606232199) (lf 21244165136) (lf 24606232199) (lf 24606232199)) (node (lf 16793229853) (lf 14595931543580) (lf 16793229853) (lf 16793229853)) (node (lf 128715) (lf 7472856570040384) (lf 128715) (lf 128715))) (node (node (lf 13766481744518) (lf 206149) (lf 8315766725174314) (lf 13766481744518)) (node (lf 8200149517) (lf 17474107535376) (lf 8200149517) (lf 8200149517)) (node (lf 8740698673) (lf 26885001246) (lf 8740698673) (lf 8740698673)) (node (lf 64342725) (lf 12941295122468) (lf 64342725) (lf 64342725))) (node (node (lf 12853775) (lf 213919) (lf 8390129521055848) (lf 12853775)) (node (lf 8737021481) (lf 47212568) (lf 8737021481) (lf 8737021481)) (node (lf 8177644761352328) (lf 25814925356) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 34288293583) (lf 8319473013542920) (lf 34288293583) (lf 34288293583))) (node (node (lf 49102491) (lf 47269428) (lf 49102491) (lf 49102491)) (node (lf 32932981413) (lf 12804386476060) (lf 32932981413) (lf 32932981413)) (node (lf 43603) (lf 26890768436) (lf 43603) (lf 43603)) (node (lf 65922747) (lf 8389842295115788) (lf 65922747) (lf 65922747)))) (node (node (node (lf 9705989) (lf 218393) (lf 6626916047021092) (lf 9705989)) (node (lf 14103628297) (lf 6556132301101072) (lf 14103628297) (lf 14103628297)) (node (lf 17343127581868) (lf 33855434780) (lf 17343127581868) (lf 17343127581868)) (node (lf 66435789) (lf 27432884296) (lf 66435789) (lf 66435789))) (node (node (lf 10342375949) (lf 201041) (lf 9023439901874218) (lf 10342375949)) (node (lf 31856089741) (lf 34124347416) (lf 31856089741) (lf 31856089741)) (node (lf 101059) (lf 17338547105822) (lf 101059) (lf 101059)) (node (lf 8671741968485542) (lf 16243057796668) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 28089588361) (lf 37766672) (lf 28089588361) (lf 28089588361)) (node (lf 25950509713) (lf 48788504) (lf 25950509713) (lf 25950509713)) (node (lf 5984586550283113484) (lf 33868019756) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 65922739) (lf 6624851241478156) (lf 65922739) (lf 65922739))) (node (node (lf 25543128214) (lf 52528712) (lf 25543128214) (lf 25543128214)) (node (lf 48058007) (lf 13217510218780) (lf 48058007) (lf 48058007)) (node (lf 8600134121530516) (lf 8954172010985524) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 34560407229) (lf 6697144399978510) (lf 34560407229) (lf 34560407229)))) (node (node (node (lf 10228231) (lf 200999) (lf 8174478943081510) (lf 10228231)) (node (lf 46486153) (lf 8878850632083472) (lf 46486153) (lf 46486153)) (node (lf 8471207455) (lf 7048715393062942) (lf 8471207455) (lf 8471207455)) (node (lf 120549) (lf 34144844876) (lf 120549) (lf 120549))) (node (node (lf 14041895736452) (lf 215387) (lf 8601228238968880) (lf 14041895736452)) (node (lf 14911036967) (lf 12804386476056) (lf 14911036967) (lf 14911036967)) (node (lf 8036082504795268) (lf 7260785042027560) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 65919723) (lf 6624850704607240) (lf 65919723) (lf 65919723))) (node (node (lf 11416121877) (lf 28505319448) (lf 11416121877) (lf 11416121877)) (node (lf 25146254995) (lf 17481623703576) (lf 25146254995) (lf 25146254995)) (node (lf 8318658068973708) (lf 26889195566) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 17350255028404) (lf 6204150601765900) (lf 17350255028404) (lf 17350255028404))) (node (node (lf 18979) (lf 17488621141116) (lf 18979) (lf 18979)) (node (lf 5658706694147429402) (lf 24190674972) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 126675) (lf 28501911606) (lf 126675) (lf 126675)) (node (lf 6886012573489609790) (lf 6626364143719444) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 5509489161) (lf 220471) (lf 8177090283216934) (lf 5509489161)) (node (lf 8245948021818506) (lf 13213498376208) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 34276212399) (lf 8878989950086174) (lf 34276212399) (lf 34276212399)) (node (lf 28627557) (lf 66649208) (lf 28627557) (lf 28627557))) (node (node (lf 27824824975) (lf 210291) (lf 8176268602279996) (lf 27824824975)) (node (lf 32124526247) (lf 17477865592856) (lf 32124526247) (lf 32124526247)) (node (lf 14112033289) (lf 7471479496140844) (lf 14112033289) (lf 14112033289)) (node (lf 31871310509) (lf 6204150064894984) (lf 31871310509) (lf 31871310509))) (node (node (lf 6565383) (lf 17948) (lf 6565383) (lf 6565383)) (node (lf 15717386773) (lf 17488603052056) (lf 15717386773) (lf 15717386773)) (node (lf 16383071587470) (lf 8878992902876212) (lf 16383071587470) (lf 16383071587470)) (node (lf 13238136269760616) (lf 6626912825795596) (lf 13238136269760616) (lf 13238136269760616))) (node (node (lf 23264053893) (lf 10877012555792) (lf 23264053893) (lf 23264053893)) (node (lf 8740173357) (lf 48788508) (lf 8740173357) (lf 8740173357)) (node (lf 48733) (lf 13768891338810) (lf 48733) (lf 48733)) (node (lf 17347441217) (lf 8597925945964564) (lf 17347441217) (lf 17347441217))))) (node (node (node (node (lf 99975) (lf 203021) (lf 6204153822991396) (lf 99975)) (node (lf 8104385361822854) (lf 6133644954980368) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 25953662637) (lf 17482160576540) (lf 25953662637) (lf 25953662637)) (node (lf 113245) (lf 27430787136) (lf 113245) (lf 113245))) (node (node (lf 11278859) (lf 213321) (lf 8175716430542890) (lf 11278859)) (node (lf 14645746213) (lf 23096997912) (lf 14645746213) (lf 14645746213)) (node (lf 11267803901884464) (lf 7262020650440734) (lf 11267803901884464) (lf 11267803901884464)) (node (lf 118375) (lf 14523744937002) (lf 118375) (lf 118375))) (node (node (lf 12853773) (lf 210303) (lf 9023998516062316) (lf 12853773)) (node (lf 8737020433) (lf 12806265531416) (lf 8737020433) (lf 8737020433)) (node (lf 20748875) (lf 13767012290604) (lf 20748875) (lf 20748875)) (node (lf 34288279215) (lf 9023435338471432) (lf 34288279215) (lf 34288279215))) (node (node (lf 3899402765) (lf 47793718) (lf 3899402765) (lf 3899402765)) (node (lf 93751) (lf 17339889242140) (lf 93751) (lf 93751)) (node (lf 108227) (lf 27696077876) (lf 108227) (lf 108227)) (node (lf 17346914925) (lf 9023435875342348) (lf 17346914925) (lf 17346914925)))) (node (node (node (lf 37032581) (lf 215325) (lf 9020140561659940) (lf 37032581)) (node (lf 46486183) (lf 8948669620967440) (lf 46486183) (lf 46486183)) (node (lf 8740697655) (lf 6344753068134430) (lf 8740697655) (lf 8740697655)) (node (lf 67484369) (lf 8880644854684744) (lf 67484369) (lf 67484369))) (node (node (lf 4829408839209325572) (lf 214357) (lf 8175717235849264) (lf 4829408839209325572)) (node (lf 6626779844921484) (lf 12390725860376) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 11428729413) (lf 6345166727175208) (lf 11428729413) (lf 11428729413)) (node (lf 12673603213496360) (lf 5005819820644360) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 14317311564940) (lf 21915299856) (lf 14317311564940) (lf 14317311564940)) (node (lf 13217941772432) (lf 13769684058136) (lf 13217941772432) (lf 13217941772432)) (node (lf 31863445189) (lf 7049267296364590) (lf 31863445189) (lf 31863445189)) (node (lf 16808995429) (lf 8313701114325004) (lf 16808995429) (lf 16808995429))) (node (node (lf 8141337) (lf 17482178690124) (lf 8141337) (lf 8141337)) (node (lf 48065193) (lf 14591904996380) (lf 48065193) (lf 48065193)) (node (lf 61017) (lf 8879268049220662) (lf 61017) (lf 61017)) (node (lf 34560391869) (lf 8386818906552334) (lf 34560391869) (lf 34560391869)))) (node (node (node (lf 43848327) (lf 198961) (lf 6697147621204006) (lf 43848327)) (node (lf 87595) (lf 24465402896) (lf 87595) (lf 87595)) (node (lf 17062194735) (lf 6345165384997918) (lf 17062194735) (lf 17062194735)) (node (lf 120551) (lf 28508203086) (lf 120551) (lf 120551))) (node (node (lf 10611335695) (lf 220075) (lf 6909080099649586) (lf 10611335695)) (node (lf 6319525391) (lf 17339889242136) (lf 6319525391) (lf 6319525391)) (node (lf 20746823) (lf 7472853348814888) (lf 20746823) (lf 20746823)) (node (lf 62772939) (lf 5851894024521736) (lf 62772939) (lf 62772939))) (node (node (lf 4973805503337735172) (lf 34124351000) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 8527424343074466) (lf 17482160576536) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 6020685853485732878) (lf 27694505006) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 126583) (lf 6907838048785420) (lf 126583) (lf 126583))) (node (node (lf 84643) (lf 11839088898064) (lf 84643) (lf 84643)) (node (lf 25685227187) (lf 13768341875740) (lf 25685227187) (lf 25685227187)) (node (lf 126615) (lf 34139077686) (lf 126615) (lf 126615)) (node (lf 34560931519) (lf 6626776460582932) (lf 34560931519) (lf 34560931519)))) (node (node (node (lf 4757210232804084740) (lf 220475) (lf 9023576803957798) (lf 4757210232804084740)) (node (lf 8200149547) (lf 26881331216) (lf 8200149547) (lf 8200149547)) (node (lf 34275686071) (lf 7471889933956126) (lf 34275686071) (lf 34275686071)) (node (lf 30726757) (lf 14522662278152) (lf 30726757) (lf 30726757))) (node (node (lf 27829026447) (lf 203659) (lf 8319479992864828) (lf 27829026447)) (node (lf 23533014671) (lf 13217510218776) (lf 23533014671) (lf 23533014671)) (node (lf 5912387943877872648) (lf 6556823253969964) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 34019318445) (lf 6626774849970184) (lf 34019318445) (lf 34019318445))) (node (node (lf 41758343) (lf 33874049052) (lf 41758343) (lf 41758343)) (node (lf 47539877) (lf 12390725860380) (lf 47539877) (lf 47539877)) (node (lf 10892382737) (lf 25011713076) (lf 10892382737) (lf 10892382737)) (node (lf 13238136269230168) (lf 8316449893414924) (lf 13238136269230168) (lf 13238136269230168))) (node (node (lf 30783396517) (lf 12388846811152) (lf 30783396517) (lf 30783396517)) (node (lf 8202775069) (lf 14044563013660) (lf 8202775069) (lf 8202775069)) (node (lf 42571) (lf 27697650746) (lf 42571) (lf 42571)) (node (lf 67501821) (lf 9020275853130772) (lf 67501821) (lf 67501821)))))) (node (node (node (node (node (lf 5639) (lf 203659) (lf 8389843368857620) (lf 5639)) (node (lf 8034428933981316) (lf 37763088) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 8740170269) (lf 17343110479900) (lf 8740170269) (lf 8740170269)) (node (lf 113363) (lf 48820282) (lf 113363) (lf 113363))) (node (node (lf 22720877189) (lf 211265) (lf 8174891796815914) (lf 22720877189)) (node (lf 14641550885) (lf 27686640656) (lf 14641550885) (lf 14641550885)) (node (lf 34275684015) (lf 7050089782607902) (lf 34275684015) (lf 34275684015)) (node (lf 62247653) (lf 16374054823436) (lf 62247653) (lf 62247653))) (node (node (lf 7259959083474566) (lf 217465) (lf 9023442317793340) (lf 7259959083474566)) (node (lf 6697148857535630) (lf 17478134029336) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 28104297097) (lf 12530061700140) (lf 28104297097) (lf 28104297097)) (node (lf 8882779749193900) (lf 8175711867140104) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 9857674860046344) (lf 11980317154348) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 49638053) (lf 41434140) (lf 49638053) (lf 49638053)) (node (lf 54894225) (lf 7472305203609652) (lf 54894225) (lf 54894225)) (node (lf 66976507) (lf 8316587332369420) (lf 66976507) (lf 66976507)))) (node (node (node (lf 99987) (lf 202005) (lf 8315216164049956) (lf 99987)) (node (lf 5513169417) (lf 7470651104317456) (lf 5513169417) (lf 5513169417)) (node (lf 25953659565) (lf 55617564) (lf 25953659565) (lf 25953659565)) (node (lf 24418845) (lf 14594330372160) (lf 24418845) (lf 24418845))) (node (node (lf 44899979) (lf 215373) (lf 6909216464862250) (lf 44899979)) (node (lf 31856089771) (lf 25786595352) (lf 31856089771) (lf 31856089771)) (node (lf 67470015) (lf 14177450105886) (lf 67470015) (lf 67470015)) (node (lf 29150759) (lf 15971283161130) (lf 29150759) (lf 29150759))) (node (node (lf 19499129481) (lf 219519) (lf 19499129481) (lf 19499129481)) (node (lf 25950510765) (lf 17341768297496) (lf 25950510765) (lf 25950510765)) (node (lf 53843595) (lf 27693980716) (lf 53843595) (lf 53843595)) (node (lf 17486885526702) (lf 8313288797461516) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 5119330265992800268) (lf 14044996081728) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 10915271640894486) (lf 14591636559900) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 6128983214411523140) (lf 8881054487193652) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 6849983639570143292) (lf 8314800894396430) (lf 6849983639570143292) (lf 6849983639570143292)))) (node (node (node (lf 43326085) (lf 206113) (lf 8389845516341284) (lf 43326085)) (node (lf 31317118601) (lf 11976547785744) (lf 31317118601) (lf 31317118601)) (node (lf 8740695583) (lf 7259546749259806) (lf 8740695583) (lf 8740695583)) (node (lf 67221712) (lf 17344184250440) (lf 67221712) (lf 67221712))) (node (node (lf 27552717445) (lf 213335) (lf 8386960908909616) (lf 27552717445)) (node (lf 8316454742345868) (lf 41434136) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 28642218693) (lf 7049266491058216) (lf 28642218693) (lf 28642218693)) (node (lf 31333140680) (lf 8594625800443912) (lf 31333140680) (lf 31333140680))) (node (node (lf 40708755) (lf 42743832) (lf 40708755) (lf 40708755)) (node (lf 15449483827) (lf 25801293848) (lf 15449483827) (lf 15449483827)) (node (lf 31867640517) (lf 6556823522405422) (lf 31867640517) (lf 31867640517)) (node (lf 6705727163172169780) (lf 6274107029604364) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 17055249) (lf 55674452) (lf 17055249) (lf 17055249)) (node (lf 50425000) (lf 12531118139420) (lf 50425000) (lf 50425000)) (node (lf 60951) (lf 26891292726) (lf 60951) (lf 60951)) (node (lf 9024618898766012) (lf 6625951826855956) (lf 9024618898766012) (lf 9024618898766012)))) (node (node (node (lf 43855495) (lf 214325) (lf 9019453635322918) (lf 43855495)) (node (lf 31587130027) (lf 7049675586696208) (lf 31587130027) (lf 31587130027)) (node (lf 25954186927) (lf 24200636446) (lf 25954186927) (lf 25954186927)) (node (lf 120515) (lf 8954175500646478) (lf 120515) (lf 120515))) (node (node (lf 4865508142411944966) (lf 207209) (lf 8601228507404338) (lf 4865508142411944966)) (node (lf 14910508559) (lf 12804923349016) (lf 14910508559) (lf 14910508559)) (node (lf 8106588688450694) (lf 27692932136) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 16805844557) (lf 8314800089090056) (lf 16805844557) (lf 16805844557))) (node (node (lf 28493292676) (lf 26218093596) (lf 28493292676) (lf 28493292676)) (node (lf 8201201189) (lf 17345794844696) (lf 8201201189) (lf 8201201189)) (node (lf 32132931215) (lf 45674542) (lf 32132931215) (lf 32132931215)) (node (lf 64874167) (lf 6626775386841100) (lf 64874167) (lf 64874167))) (node (node (lf 7125357093) (lf 13213483675664) (lf 7125357093) (lf 7125357093)) (node (lf 6697975103968410) (lf 24459111452) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 23374361) (lf 7261199774810170) (lf 23374361) (lf 23374361)) (node (lf 17626477227198) (lf 9019313780449300) (lf 17626477227198) (lf 17626477227198))))) (node (node (node (node (lf 71301) (lf 209815) (lf 9023574388038676) (lf 71301)) (node (lf 5299825134215644166) (lf 5921851526102032) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8201198109) (lf 26875039772) (lf 8201198109) (lf 8201198109)) (node (lf 108235) (lf 17479744679994) (lf 108235) (lf 108235))) (node (node (lf 13763258682500) (lf 222127) (lf 6626916852327466) (lf 13763258682500)) (node (lf 8200149541) (lf 33860679696) (lf 8200149541) (lf 8200149541)) (node (lf 8950050333482142) (lf 13215377424414) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 64346853) (lf 14313540329492) (lf 64346853) (lf 64346853))) (node (node (lf 6581132813) (lf 201607) (lf 9023167708319806) (lf 6581132813)) (node (lf 90673) (lf 13768073439256) (lf 90673) (lf 90673)) (node (lf 8177645701663940) (lf 25009615916) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 17074802255) (lf 9020136803563528) (lf 17074802255) (lf 17074802255))) (node (node (lf 15482395) (lf 17477875334188) (lf 15482395) (lf 15482395)) (node (lf 64318117) (lf 11979749609500) (lf 64318117) (lf 64318117)) (node (lf 54891153) (lf 8950048842350644) (lf 54891153) (lf 54891153)) (node (lf 66975475) (lf 8387368393934860) (lf 66975475) (lf 66975475)))) (node (node (node (lf 9703941) (lf 213273) (lf 7330466055086116) (lf 9703941)) (node (lf 14103629321) (lf 8948394743058448) (lf 14103629321) (lf 14103629321)) (node (lf 13219555535020) (lf 61468) (lf 13219555535020) (lf 13219555535020)) (node (lf 129757) (lf 33873262656) (lf 129757) (lf 129757))) (node (node (lf 7118946179815563) (lf 213327) (lf 8319477576945706) (lf 7118946179815563)) (node (lf 25413638821) (lf 14360) (lf 25413638821) (lf 25413638821)) (node (lf 67470001) (lf 41480222) (lf 67470001) (lf 67470001)) (node (lf 62770855) (lf 17620550615082) (lf 62770855) (lf 62770855))) (node (node (lf 28089589385) (lf 12528860032016) (lf 28089589385) (lf 28089589385)) (node (lf 25950510737) (lf 14043757704216) (lf 25950510737) (lf 25950510737)) (node (lf 14649952781) (lf 14591646017580) (lf 14649952781) (lf 14649952781)) (node (lf 64875251) (lf 5991532539160588) (lf 64875251) (lf 64875251))) (node (node (lf 5155429569463331854) (lf 26222850112) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 48064151) (lf 12392873352220) (lf 48064151) (lf 48064151)) (node (lf 32939281045) (lf 34138553396) (lf 32939281045) (lf 32939281045)) (node (lf 6849983638762731580) (lf 6626363338413070) (lf 6849983638762731580) (lf 6849983638762731580)))) (node (node (node (lf 51726981) (lf 207141) (lf 6274522836128806) (lf 51726981)) (node (lf 44386953) (lf 7190000759236624) (lf 44386953) (lf 44386953)) (node (lf 8471211567) (lf 6345027946043422) (lf 8471211567) (lf 8471211567)) (node (lf 58987) (lf 28507678796) (lf 58987) (lf 58987))) (node (node (lf 14038137640068) (lf 221527) (lf 8177091625394224) (lf 14038137640068)) (node (lf 6589011471) (lf 11979749609496) (lf 6589011471) (lf 6589011471)) (node (lf 28642216581) (lf 24471694376) (lf 28642216581) (lf 28642216581)) (node (lf 31332602024) (lf 5780425768183816) (lf 31332602024) (lf 31332602024))) (node (node (lf 76309) (lf 25812566040) (lf 76309) (lf 76309)) (node (lf 5516420680164066322) (lf 52465688) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 8317833031813260) (lf 25010140206) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 32943483573) (lf 8314800625960972) (lf 32943483573) (lf 32943483573))) (node (node (lf 17052177) (lf 66684542) (lf 17052177) (lf 17052177)) (node (lf 8471737899) (lf 14180391872540) (lf 8471737899) (lf 8471737899)) (node (lf 126681) (lf 8950873744513078) (lf 126681) (lf 126681)) (node (lf 17347436095) (lf 8174201649253396) (lf 17347436095) (lf 17347436095)))) (node (node (node (lf 9802355207) (lf 213303) (lf 9020140830095398) (lf 9802355207)) (node (lf 6556273527833738) (lf 8879262948946960) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 25954184863) (lf 6556821374921758) (lf 25954184863) (lf 25954184863)) (node (lf 100003) (lf 17345794863188) (lf 100003) (lf 100003))) (node (node (lf 23526186631) (lf 197999) (lf 8386962519522364) (lf 23526186631)) (node (lf 32124526251) (lf 45111320) (lf 32124526251) (lf 32124526251)) (node (lf 14112034313) (lf 23398997036) (lf 14112034313) (lf 14112034313)) (node (lf 12815647311435820) (lf 6696456399899656) (lf 12815647311435820) (lf 12815647311435820))) (node (node (lf 28501420676) (lf 26222821404) (lf 28501420676) (lf 28501420676)) (node (lf 15717393941) (lf 66649112) (lf 15717393941) (lf 15717393941)) (node (lf 14321487285390) (lf 17478134067246) (lf 14321487285390) (lf 14321487285390)) (node (lf 17345867369) (lf 8315625259687948) (lf 17345867369) (lf 17345867369))) (node (node (lf 5263726380768838660) (lf 19358822416) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8809037429298330) (lf 13768878748700) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 111317) (lf 8879680902955066) (lf 111317) (lf 111317)) (node (lf 131713) (lf 7331288541329428) (lf 131713) (lf 131713))))) (node (node (node (node (lf 71303) (lf 206089) (lf 7329778860313636) (lf 71303)) (node (lf 31050256007) (lf 10877036149776) (lf 31050256007) (lf 31050256007)) (node (lf 5696917197384345644) (lf 53516316) (lf 5696917197384345644) (lf 5696917197384345644)) (node (lf 104091) (lf 26893914176) (lf 104091) (lf 104091))) (node (node (lf 13766481744516) (lf 209221) (lf 8597241703982122) (lf 13766481744516)) (node (lf 14645748269) (lf 8954167179147280) (lf 14645748269) (lf 14645748269)) (node (lf 17071665) (lf 13765133242398) (lf 17071665) (lf 17071665)) (node (lf 64342693) (lf 14525085546532) (lf 64342693) (lf 64342693))) (node (node (lf 4463113) (lf 215421) (lf 8601235755161704) (lf 4463113)) (node (lf 6589010449) (lf 24190674968) (lf 6589010449) (lf 6589010449)) (node (lf 8177645701663880) (lf 7191378906877996) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 34288293551) (lf 8389841758244872) (lf 34288293551) (lf 34288293551))) (node (node (lf 49100435) (lf 51210292) (lf 49100435) (lf 49100435)) (node (lf 32932981397) (lf 14041341775900) (lf 32932981397) (lf 32932981397)) (node (lf 42563) (lf 8950598598168628) (lf 42563) (lf 42563)) (node (lf 65918651) (lf 9023160997433356) (lf 65918651) (lf 65918651)))) (node (node (node (lf 9710085) (lf 220441) (lf 6697971986495524) (lf 9710085)) (node (lf 14105727497) (lf 7189451003418640) (lf 14105727497) (lf 14105727497)) (node (lf 17342724139180) (lf 34124394524) (lf 17342724139180) (lf 17342724139180)) (node (lf 48719) (lf 8880507415730248) (lf 48719) (lf 48719))) (node (node (lf 10346570253) (lf 206161) (lf 6697286402335792) (lf 10346570253)) (node (lf 25412586125) (lf 11566088993816) (lf 25412586125) (lf 25412586125)) (node (lf 102083) (lf 17475986583582) (lf 102083) (lf 102083)) (node (lf 119401) (lf 16380497274428) (lf 119401) (lf 119401))) (node (node (lf 28097979021) (lf 42803216) (lf 28097979021) (lf 28097979021)) (node (lf 25950507665) (lf 24995984408) (lf 25950507665) (lf 25950507665)) (node (lf 5984586549879670796) (lf 34136456236) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 125557) (lf 6695219986180108) (lf 125557) (lf 125557))) (node (node (lf 25543128206) (lf 17344202864712) (lf 25543128206) (lf 25543128206)) (node (lf 64843431) (lf 13767268129820) (lf 64843431) (lf 64843431)) (node (lf 8599858840176788) (lf 6768205708162102) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 34560404205) (lf 9019312975142926) (lf 34560404205) (lf 34560404205)))) (node (node (node (lf 10231303) (lf 207143) (lf 9018903879504934) (lf 10231303)) (node (lf 61170345) (lf 8949219376785424) (lf 61170345) (lf 61170345)) (node (lf 17062196783) (lf 7470927861274654) (lf 17062196783) (lf 17062196783)) (node (lf 124645) (lf 17344721121356) (lf 124645) (lf 124645))) (node (node (lf 14041896524420) (lf 218459) (lf 9023440707180592) (lf 14041896524420)) (node (lf 8468585999) (lf 14591099686936) (lf 8468585999) (lf 8468585999)) (node (lf 8036632260609156) (lf 25008567336) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62248651) (lf 8172963088050184) (lf 62248651) (lf 62248651))) (node (node (lf 11422413333) (lf 83480) (lf 11422413333) (lf 11422413333)) (node (lf 25146779283) (lf 14595931543576) (lf 25146779283) (lf 25146779283)) (node (lf 106063) (lf 8880229048160302) (lf 106063) (lf 106063)) (node (lf 16868812368052) (lf 6274519346467852) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 20003) (lf 19334705168) (lf 20003) (lf 20003)) (node (lf 5660817894048293914) (lf 17341499861020) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 108183) (lf 14592988194870) (lf 108183) (lf 108183)) (node (lf 6885977045520137278) (lf 6696732888421396) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 9804456457) (lf 210235) (lf 8389845784776742) (lf 9804456457)) (node (lf 8245948290253962) (lf 8879675265810448) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 34276212383) (lf 8949358694788126) (lf 34276212383) (lf 34276212383)) (node (lf 30724709) (lf 34157427836) (lf 30724709) (lf 30724709))) (node (node (lf 27829019279) (lf 199029) (lf 8317006091683900) (lf 27829019279)) (node (lf 25682075279) (lf 12392873352216) (lf 25682075279) (lf 25682075279)) (node (lf 14114132489) (lf 24204306476) (lf 14114132489) (lf 14114132489)) (node (lf 34019330765) (lf 6626362533106696) (lf 34019330765) (lf 34019330765))) (node (node (lf 14430743) (lf 83484) (lf 14430743) (lf 14430743)) (node (lf 10844766129644564) (lf 11566088993820) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 107089) (lf 8949361647578164) (lf 107089) (lf 107089)) (node (lf 13238136269760600) (lf 6697968765270028) (lf 13238136269760600) (lf 13238136269760600))) (node (node (lf 30781297317) (lf 11564209944592) (lf 30781297317) (lf 30781297317)) (node (lf 8740173341) (lf 24995984412) (lf 8740173341) (lf 8740173341)) (node (lf 47699) (lf 8950599403475002) (lf 47699) (lf 47699)) (node (lf 17346916929) (lf 9020138414176276) (lf 17346916929) (lf 17346916929))))) (node (node (node (node (lf 75403) (lf 206093) (lf 6274522567693348) (lf 75403)) (node (lf 8104935117636742) (lf 6344751189086224) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 34007775931) (lf 54041628) (lf 34007775931) (lf 34007775931)) (node (lf 24422989) (lf 14044574554176) (lf 24422989) (lf 24422989))) (node (node (lf 37558923) (lf 214345) (lf 8316453919946794) (lf 37558923)) (node (lf 14641547789) (lf 23365957656) (lf 14641547789) (lf 14641547789)) (node (lf 50691773) (lf 27421874206) (lf 50691773) (lf 50691773)) (node (lf 29151847) (lf 14525087119402) (lf 29151847) (lf 29151847))) (node (node (lf 21242381) (lf 211867) (lf 21242381) (lf 21242381)) (node (lf 5478632320136138768) (lf 13218583964696) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 28089931) (lf 8950597524426796) (lf 28089931) (lf 28089931)) (node (lf 17486886587598) (lf 9023985094289416) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 7612941) (lf 51211318) (lf 7612941) (lf 7612941)) (node (lf 8470160935) (lf 17477328719900) (lf 8470160935) (lf 8470160935)) (node (lf 124627) (lf 14180402895924) (lf 124627) (lf 124627)) (node (lf 17346914877) (lf 9023985631160332) (lf 17346914877) (lf 17346914877)))) (node (node (node (lf 39129733) (lf 218397) (lf 8316590553594916) (lf 39129733)) (node (lf 23800925833) (lf 6345163505949712) (lf 23800925833) (lf 23800925833)) (node (lf 8740697647) (lf 6415121812836382) (lf 8740697647) (lf 8740697647)) (node (lf 67482321) (lf 28506630216) (lf 67482321) (lf 67482321))) (node (node (lf 4830535838627795972) (lf 217429) (lf 8316454725253168) (lf 4830535838627795972)) (node (lf 8316454742348964) (lf 12528165338136) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 13578310213) (lf 6415535471877160) (lf 13578310213) (lf 13578310213)) (node (lf 12674634408824872) (lf 5216926054750216) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 14317311564936) (lf 26210267152) (lf 14317311564936) (lf 14317311564936)) (node (lf 13217941770384) (lf 14044563013656) (lf 13217941770384) (lf 13217941770384)) (node (lf 31864494789) (lf 7190004785768494) (lf 31864494789) (lf 31864494789)) (node (lf 16808995413) (lf 8595176093132812) (lf 16808995413) (lf 16808995413))) (node (node (lf 8141329) (lf 54101582) (lf 8141329) (lf 8141329)) (node (lf 50687657) (lf 45636636) (lf 50687657) (lf 50687657)) (node (lf 45591) (lf 8949636793922614) (lf 45591) (lf 45591)) (node (lf 34021431997) (lf 8390117441460238) (lf 34021431997) (lf 34021431997)))) (node (node (node (lf 52236935) (lf 201009) (lf 7330466323521574) (lf 52236935)) (node (lf 7931189803) (lf 12526303603728) (lf 7931189803) (lf 7931189803)) (node (lf 17062194719) (lf 23395327006) (lf 17062194719) (lf 17062194719)) (node (lf 124647) (lf 54063182) (lf 124647) (lf 124647))) (node (node (lf 10615529999) (lf 197987) (lf 8316454993688626) (lf 10615529999)) (node (lf 14910510631) (lf 17477328719896) (lf 14910510631) (lf 14910510631)) (node (lf 5876288089845695494) (lf 26887622696) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 62772907) (lf 5992631513925640) (lf 62772907) (lf 62772907))) (node (node (lf 4974933053048890372) (lf 34124367384) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 8527149196461202) (lf 54041624) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 6020685853485730830) (lf 8880641365023790) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 33354359) (lf 8174475453420556) (lf 33354359) (lf 33354359))) (node (node (lf 85667) (lf 11976528375824) (lf 85667) (lf 85667)) (node (lf 25416259227) (lf 14043220831260) (lf 25416259227) (lf 25416259227)) (node (lf 16934037458070) (lf 17341768331318) (lf 16934037458070) (lf 16934037458070)) (node (lf 34560929519) (lf 6697145205284884) (lf 34560929519) (lf 34560929519)))) (node (node (node (lf 4758337232222555140) (lf 207165) (lf 9023989120821286) (lf 4758337232222555140)) (node (lf 6588487181) (lf 13763254194192) (lf 6588487181) (lf 6588487181)) (node (lf 25684696735) (lf 25005945886) (lf 25684696735) (lf 25684696735)) (node (lf 28625477) (lf 15961199519240) (lf 28625477) (lf 28625477))) (node (node (lf 6132957785691270) (lf 211321) (lf 8389848737566780) (lf 6132957785691270)) (node (lf 32123999911) (lf 13767268129816) (lf 32123999911) (lf 32123999911)) (node (lf 5912387943877871624) (lf 7049404466883628) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 17349179197644) (lf 8174887233413128) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 48053911) (lf 34142485532) (lf 48053911) (lf 48053911)) (node (lf 47539861) (lf 12528165338140) (lf 47539861) (lf 47539861)) (node (lf 23100636303376) (lf 12806013350964) (lf 23100636303376) (lf 23100636303376)) (node (lf 128635) (lf 8386818638116876) (lf 128635) (lf 128635))) (node (node (lf 30781295237) (lf 12526286288912) (lf 30781295237) (lf 30781295237)) (node (lf 16793237045) (lf 14182002491420) (lf 16793237045) (lf 16793237045)) (node (lf 63059) (lf 14181208202298) (lf 63059) (lf 63059)) (node (lf 34560932545) (lf 8176263233570836) (lf 34560932545) (lf 34560932545)))))) (node (node (node (node (node (lf 9735) (lf 206083) (lf 8600949602963476) (lf 9735)) (node (lf 8034429470852228) (lf 19358824464) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 16794286645) (lf 17480549957660) (lf 16794286645) (lf 16794286645)) (node (lf 113355) (lf 33871689786) (lf 113355) (lf 113355))) (node (node (lf 27015844485) (lf 213313) (lf 8315629286219818) (lf 27015844485)) (node (lf 8199099917) (lf 28491950096) (lf 8199099917) (lf 8199099917)) (node (lf 34275683999) (lf 7190827272011806) (lf 34275683999) (lf 34275683999)) (node (lf 64344805) (lf 14522663851022) (lf 64344805) (lf 64344805))) (node (node (lf 7259959083209862) (lf 219513) (lf 9023579756747836) (lf 7259959083209862)) (node (lf 8386960926004390) (lf 12531118139416) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 31325522569) (lf 8949360573836332) (lf 31325522569) (lf 31325522569)) (node (lf 17349177612460) (lf 8316449356544008) (lf 17349177612460) (lf 17349177612460))) (node (node (lf 79387) (lf 12804950881324) (lf 79387) (lf 79387)) (node (lf 49638037) (lf 21237873692) (lf 49638037) (lf 49638037)) (node (lf 54893257) (lf 25817022516) (lf 54893257) (lf 54893257)) (node (lf 66451187) (lf 8598062311177228) (lf 66451187) (lf 66451187)))) (node (node (node (lf 6836920372497540) (lf 205077) (lf 9018903611069476) (lf 6836920372497540)) (node (lf 14103629349) (lf 22586347536) (lf 14103629349) (lf 14103629349)) (node (lf 34007775925) (lf 28485658652) (lf 34007775925) (lf 34007775925)) (node (lf 32815645) (lf 8881056097806400) (lf 32815645) (lf 32815645))) (node (node (lf 53288587) (lf 216397) (lf 8175853869497386) (lf 53288587)) (node (lf 23264578189) (lf 26862434328) (lf 23264578189) (lf 23264578189)) (node (lf 34544647857) (lf 28495620126) (lf 34544647857) (lf 34544647857)) (node (lf 62771943) (lf 16246161070122) (lf 62771943) (lf 62771943))) (node (node (lf 23794622093) (lf 221567) (lf 23794622093) (lf 23794622093)) (node (lf 23802501777) (lf 17479207775256) (lf 23802501777) (lf 23802501777)) (node (lf 8247326714725514) (lf 14179329154092) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 8953285932850350) (lf 9016976244481036) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 81439) (lf 14594751899712) (lf 81439) (lf 81439)) (node (lf 10915272581729302) (lf 45111324) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 6128138514200037396) (lf 8951423231895604) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 6849983639570135100) (lf 6626088460504078) (lf 6849983639570135100) (lf 6849983639570135100)))) (node (node (node (lf 51714693) (lf 198949) (lf 8601226628356132) (lf 51714693)) (node (lf 46486181) (lf 6415944567515152) (lf 46486181) (lf 46486181)) (node (lf 17062723127) (lf 22590017566) (lf 17062723127) (lf 17062723127)) (node (lf 67219664) (lf 17481623728200) (lf 67219664) (lf 67219664))) (node (node (lf 27560059533) (lf 214359) (lf 8598067143015472) (lf 27560059533)) (node (lf 89647) (lf 21237873688) (lf 89647) (lf 89647)) (node (lf 30791799493) (lf 7471478959269928) (lf 30791799493) (lf 30791799493)) (node (lf 31333140648) (lf 9016838268655624) (lf 31333140648) (lf 31333140648))) (node (node (lf 47000211) (lf 23128201240) (lf 47000211) (lf 47000211)) (node (lf 7933290003) (lf 17343110479896) (lf 7933290003) (lf 7933290003)) (node (lf 31863442061) (lf 7471617203530798) (lf 31863442061) (lf 31863442061)) (node (lf 34021435061) (lf 6625950753114124) (lf 34021435061) (lf 34021435061))) (node (node (lf 7614993) (lf 17345813477460) (lf 7614993) (lf 7614993)) (node (lf 50423976) (lf 12805997094940) (lf 50423976) (lf 50423976)) (node (lf 6165082517612825622) (lf 13768354467894) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 8918858818762940) (lf 8314801699702804) (lf 8918858818762940) (lf 8918858818762940)))) (node (node (node (lf 52252295) (lf 219445) (lf 6697972254930982) (lf 52252295)) (node (lf 25144153739) (lf 7190413076100112) (lf 25144153739) (lf 25144153739)) (node (lf 25954186911) (lf 12390743697438) (lf 25954186911) (lf 25954186911)) (node (lf 120483) (lf 55636052) (lf 120483) (lf 120483))) (node (node (lf 21378702987) (lf 209257) (lf 6909218880781372) (lf 21378702987)) (node (lf 23802500775) (lf 14041878648856) (lf 23802500775) (lf 23802500775)) (node (lf 102985) (lf 44101672) (lf 102985) (lf 102985)) (node (lf 16805841485) (lf 8385168833792008) (lf 16805841485) (lf 16805841485))) (node (node (lf 28501420690) (lf 24470383644) (lf 28501420690) (lf 28501420690)) (node (lf 8201201173) (lf 17483234322456) (lf 8201201173) (lf 8201201173)) (node (lf 32132404879) (lf 33868544046) (lf 32132404879) (lf 32132404879)) (node (lf 66973415) (lf 6697144131543052) (lf 66973415) (lf 66973415))) (node (node (lf 5262036981152760836) (lf 14038120542224) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 8809175004832938) (lf 17341768297500) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 31765065) (lf 7472306008916026) (lf 31765065) (lf 31765065)) (node (lf 17626477223102) (lf 6626913899537428) (lf 17626477223102) (lf 17626477223102))))) (node (node (node (node (lf 75397) (lf 218023) (lf 9023986704902164) (lf 75397)) (node (lf 5299825683971458054) (lf 6344063994313744) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 16793233965) (lf 17344184225820) (lf 16793233965) (lf 16793233965)) (node (lf 128723) (lf 8954172816291898) (lf 128723) (lf 128723))) (node (node (lf 7048438653193348) (lf 198981) (lf 6908391831135274) (lf 7048438653193348)) (node (lf 6588484109) (lf 34129116176) (lf 6588484109) (lf 6588484109)) (node (lf 8949980942916766) (lf 8879677144858654) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 62245573) (lf 16787447004692) (lf 62245573) (lf 62245573))) (node (node (lf 4464137) (lf 211325) (lf 8601230118017086) (lf 4464137)) (node (lf 6589012521) (lf 14042952394776) (lf 6589012521) (lf 6589012521)) (node (lf 7614145052117128) (lf 12804939609132) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 17074789935) (lf 8175849306094600) (lf 17074789935) (lf 17074789935))) (node (node (lf 41760403) (lf 51207214) (lf 41760403) (lf 41760403)) (node (lf 64318101) (lf 12392068042780) (lf 64318101) (lf 64318101)) (node (lf 14390073069712) (lf 7191379980619828) (lf 14390073069712) (lf 14390073069712)) (node (lf 66975467) (lf 9020687096252428) (lf 66975467) (lf 66975467)))) (node (node (node (lf 18092549) (lf 214297) (lf 8174890991509540) (lf 18092549)) (node (lf 6587435529) (lf 6345026066995216) (lf 6587435529) (lf 6587435529)) (node (lf 8879681321920684) (lf 66123804) (lf 8879681321920684) (lf 8879681321920684)) (node (lf 58043085) (lf 34141699136) (lf 58043085) (lf 58043085))) (node (node (lf 72205) (lf 215375) (lf 8600952555753514) (lf 72205)) (node (lf 23801973389) (lf 31471640) (lf 23801973389) (lf 23801973389)) (node (lf 17618139969712) (lf 33864349726) (lf 17618139969712) (lf 17618139969712)) (node (lf 64868007) (lf 12942905735216) (lf 64868007) (lf 64868007))) (node (node (lf 28097979023) (lf 13426105548816) (lf 28097979023) (lf 28097979023)) (node (lf 25950509737) (lf 14181197181976) (lf 25950509737) (lf 25950509737)) (node (lf 5984586550283113540) (lf 8951422158153772) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 65923827) (lf 6202638773266444) (lf 65923827) (lf 65923827))) (node (node (lf 25677346447) (lf 17343530989632) (lf 25677346447) (lf 25677346447)) (node (lf 64843443) (lf 12530312829980) (lf 64843443) (lf 64843443)) (node (lf 8600134121530564) (lf 17341499895860) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 34560407285) (lf 8315213211259918) (lf 34560407285) (lf 34560407285)))) (node (node (node (lf 6907426824589445) (lf 208165) (lf 6626366559638566) (lf 6907426824589445)) (node (lf 61166245) (lf 24196966416) (lf 61166245) (lf 61166245)) (node (lf 8471211551) (lf 6415396690745374) (lf 8471211551) (lf 8471211551)) (node (lf 6381115388755739682) (lf 53538892) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 7189451020506244) (lf 210267) (lf 8319478382252080) (lf 7189451020506244)) (node (lf 14911036971) (lf 12392068042776) (lf 14911036971) (lf 14911036971)) (node (lf 8036632798268098) (lf 8949360036965416) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 29152811) (lf 5991532002289672) (lf 29152811) (lf 29152811))) (node (node (lf 11416119827) (lf 26222821400) (lf 11416119827) (lf 11416119827)) (node (lf 5516420955041973266) (lf 26875039768) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 8318658068976780) (lf 12805208044590) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 17350255036628) (lf 9018488072980492) (lf 17350255036628) (lf 17350255036628))) (node (node (lf 19799807113232) (lf 33865660536) (lf 19799807113232) (lf 19799807113232)) (node (lf 8202774059) (lf 14592710305820) (lf 8202774059) (lf 8202774059)) (node (lf 111255) (lf 27696602166) (lf 111255) (lf 111255)) (node (lf 6886012574028586078) (lf 6204151675507732) (lf 6886012574028586078) (lf 6886012574028586078)))) (node (node (node (lf 9804452359) (lf 214327) (lf 8386959566732326) (lf 9804452359)) (node (lf 8245948290520738) (lf 8949631693648912) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 34276212407) (lf 24469072926) (lf 34276212407) (lf 34276212407)) (node (lf 8530729332999330) (lf 17483234340948) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 27821153927) (lf 205711) (lf 8598068753628220) (lf 27821153927)) (node (lf 25682075303) (lf 23116929048) (lf 25682075303) (lf 25682075303)) (node (lf 14114132549) (lf 8948810818018348) (lf 14114132549) (lf 14114132549)) (node (lf 34019333837) (lf 8174200038640648) (lf 34019333837) (lf 34019333837))) (node (node (lf 77335) (lf 28496930844) (lf 77335) (lf 77335)) (node (lf 8201194005) (lf 33855434776) (lf 8201194005) (lf 8201194005)) (node (lf 16383207117966) (lf 24474840116) (lf 16383207117966) (lf 16383207117966)) (node (lf 17345866345) (lf 8597100238495756) (lf 17345866345) (lf 17345866345))) (node (node (lf 5263726381305709572) (lf 17336668008464) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 8809174868251802) (lf 14043757704220) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 56994505) (lf 7472855764734010) (lf 56994505) (lf 56994505)) (node (lf 17347443321) (lf 8175713477752852) (lf 17347443321) (lf 17347443321))))) (node (node (node (node (lf 75399) (lf 208137) (lf 8174203796737060) (lf 75399)) (node (lf 6415535501558918) (lf 8877338803584016) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 5696917197382768668) (lf 27411912732) (lf 5696917197382768668) (lf 5696917197382768668)) (node (lf 128667) (lf 13769696645184) (lf 128667) (lf 128667))) (node (node (lf 71179) (lf 209223) (lf 6697972791801898) (lf 71179)) (node (lf 14642600461) (lf 21214279704) (lf 14642600461) (lf 14642600461)) (node (lf 17331158577) (lf 8880226900676638) (lf 17331158577) (lf 17331158577)) (node (lf 60132005) (lf 14522670142502) (lf 60132005) (lf 60132005))) (node (node (lf 6581131785) (lf 219517) (lf 9023448223373416) (lf 6581131785)) (node (lf 8737021457) (lf 17341499861016) (lf 8737021457) (lf 8737021457)) (node (lf 8177645701662856) (lf 7472853885685804) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 34288291535) (lf 9023160460562440) (lf 34288291535) (lf 34288291535))) (node (node (lf 49100427) (lf 24201982004) (lf 49100427) (lf 49100427)) (node (lf 32930876053) (lf 44060700) (lf 32930876053) (lf 32930876053)) (node (lf 58963) (lf 7473129837336628) (lf 58963) (lf 58963)) (node (lf 8954181570909370) (lf 8390117173024780) (lf 8954181570909370) (lf 8954181570909370)))) (node (node (node (lf 18098693) (lf 211229) (lf 8175715625236516) (lf 18098693)) (node (lf 23800925861) (lf 23123220496) (lf 23800925861) (lf 23800925861)) (node (lf 17343127578796) (lf 17488603052060) (lf 17343127578796) (lf 17343127578796)) (node (lf 65119) (lf 27701320776) (lf 65119) (lf 65119))) (node (node (lf 6047406597) (lf 211285) (lf 6697973597108272) (lf 6047406597)) (node (lf 31859235493) (lf 11840967949336) (lf 31859235493) (lf 31859235493)) (node (lf 104131) (lf 8954169058195486) (lf 104131) (lf 104131)) (node (lf 16267922985) (lf 16795921606716) (lf 16267922985) (lf 16267922985))) (node (node (lf 28097979017) (lf 37783056) (lf 28097979017) (lf 28097979017)) (node (lf 13217941772456) (lf 17342305170456) (lf 13217941772456) (lf 13217941772456)) (node (lf 31864494795) (lf 17340426154028) (lf 31864494795) (lf 31864494795)) (node (lf 16808995443) (lf 6906326220285964) (lf 16808995443) (lf 16808995443))) (node (node (lf 25543126158) (lf 53577292) (lf 25543126158) (lf 25543126158)) (node (lf 8668436843023510) (lf 14042147085340) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 8600133718083732) (lf 25012237366) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 34560404157) (lf 8175712672446478) (lf 34560404157) (lf 34560404157)))) (node (node (node (lf 37556871) (lf 208167) (lf 6274935152992294) (lf 37556871)) (node (lf 61166217) (lf 6556819495873552) (lf 61166217) (lf 61166217)) (node (lf 17062196767) (lf 23126890526) (lf 17062196767) (lf 17062196767)) (node (lf 117443) (lf 17482160599116) (lf 117443) (lf 117443))) (node (node (lf 73231) (lf 221531) (lf 9023578146135088) (lf 73231)) (node (lf 14911036943) (lf 44060696) (lf 14911036943) (lf 14911036943)) (node (lf 8036632797480068) (lf 7050091124785192) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 62248619) (lf 8595175556261896) (lf 62248619) (lf 62248619))) (node (node (lf 11416119813) (lf 99864) (lf 11416119813) (lf 11416119813)) (node (lf 32664022707) (lf 53516312) (lf 32664022707) (lf 32664022707)) (node (lf 6020685853485732934) (lf 27426068526) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 8883330578753716) (lf 6626363069977612) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 22051) (lf 10877012553744) (lf 22051) (lf 22051)) (node (lf 5660817894048289818) (lf 17478939338780) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 126663) (lf 47771702) (lf 126663) (lf 126663)) (node (lf 34560931575) (lf 8315214016566292) (lf 34560931575) (lf 34560931575)))) (node (node (node (lf 9808650761) (lf 212283) (lf 8390120662685734) (lf 9808650761)) (node (lf 88621) (lf 8950044010512400) (lf 88621) (lf 88621)) (node (lf 25684700847) (lf 7049677465744414) (lf 25684700847) (lf 25684700847)) (node (lf 27576901) (lf 17488603052152) (lf 27576901) (lf 27576901))) (node (node (lf 23529856651) (lf 205173) (lf 9020693538703420) (lf 23529856651)) (node (lf 32128197295) (lf 12530312829976) (lf 32128197295) (lf 32128197295)) (node (lf 5912387943877872708) (lf 12392622745644) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 34019330733) (lf 8174474916549640) (lf 34019330733) (lf 34019330733))) (node (node (lf 14433815) (lf 34332) (lf 14433815) (lf 14433815)) (node (lf 10844766129637396) (lf 11840967949340) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 10892384841) (lf 7049680418534452) (lf 10892384841) (lf 10892384841)) (node (lf 13237654830239832) (lf 6909074999375884) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 24337795717) (lf 11839088900112) (lf 24337795717) (lf 24337795717)) (node (lf 16794286651) (lf 17342305170460) (lf 16794286651) (lf 16794286651)) (node (lf 63069) (lf 27429214266) (lf 63069) (lf 63069)) (node (lf 13519680638611520) (lf 8175850916707348) (lf 13519680638611520) (lf 13519680638611520))))) (node (node (node (node (lf 83595) (lf 208141) (lf 6626366291203108) (lf 83595)) (node (lf 8104935922943110) (lf 6555857423192080) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 25416264365) (lf 27680349212) (lf 25416264365) (lf 25416264365)) (node (lf 32815701) (lf 8880506341988416) (lf 32815701) (lf 32815701))) (node (node (lf 40704651) (lf 216393) (lf 8386822664648746) (lf 40704651)) (node (lf 14645746189) (lf 24172836888) (lf 14645746189) (lf 14645746189)) (node (lf 25954187953) (lf 14040011151390) (lf 25954187953) (lf 25954187953)) (node (lf 31248999) (lf 14525355555882) (lf 31248999) (lf 31248999))) (node (node (lf 12853769) (lf 213375) (lf 12853769) (lf 12853769)) (node (lf 10699422554935312) (lf 14592978742296) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 20747787) (lf 7262022529488940) (lf 20747787) (lf 20747787)) (node (lf 17486886587566) (lf 5991120222297100) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 16005653) (lf 17343528368182) (lf 16005653) (lf 16005653)) (node (lf 10911423350197270) (lf 12392604915740) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 108179) (lf 8951010915032116) (lf 108179) (lf 108179)) (node (lf 17346910781) (lf 8595176361568270) (lf 17346910781) (lf 17346910781)))) (node (node (node (lf 43324037) (lf 220445) (lf 9020278000614436) (lf 43324037)) (node (lf 31319216807) (lf 6556269740055568) (lf 31319216807) (lf 31319216807)) (node (lf 8740697631) (lf 6766965536346142) (lf 8740697631) (lf 8740697631)) (node (lf 34417520848) (lf 52490312) (lf 34417520848) (lf 34417520848))) (node (node (lf 4830535840239196676) (lf 218453) (lf 8386823469955120) (lf 4830535840239196676)) (node (lf 8315629705185420) (lf 12803044293656) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 5840188786643076100) (lf 7048854174194728) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 12674634408300584) (lf 6202088480577544) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 14317311563912) (lf 17343518406672) (lf 14317311563912) (lf 14317311563912)) (node (lf 13217941246096) (lf 14182002491416) (lf 13217941246096) (lf 13217941246096)) (node (lf 28105345677) (lf 7471479764576302) (lf 28105345677) (lf 28105345677)) (node (lf 16808995381) (lf 9017388561344524) (lf 16808995381) (lf 16808995381))) (node (node (lf 17055261) (lf 55617571) (lf 17055261) (lf 17055261)) (node (lf 50686633) (lf 23385365532) (lf 50686633) (lf 50686633)) (node (lf 61011) (lf 7190830493237302) (lf 61011) (lf 61011)) (node (lf 9024618900871388) (lf 9023985899595790) (lf 9024618900871388) (lf 9024618900871388)))) (node (node (node (lf 39657095) (lf 203057) (lf 8174891259944998) (lf 39657095)) (node (lf 5372024291182269986) (lf 8878988071037968) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 17062190623) (lf 11978426833950) (lf 17062190623) (lf 17062190623)) (node (lf 118467) (lf 33876932686) (lf 118467) (lf 118467))) (node (node (lf 6316367371) (lf 202083) (lf 8597929972496434) (lf 6316367371)) (node (lf 14914706987) (lf 11980286482456) (lf 14914706987) (lf 14914706987)) (node (lf 54366919) (lf 13766475419688) (lf 54366919) (lf 54366919)) (node (lf 65918635) (lf 6203737748031496) (lf 65918635) (lf 65918635))) (node (node (lf 28635900563) (lf 34142485528) (lf 28635900563) (lf 28635900563)) (node (lf 8527424074368146) (lf 17344989535256) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 6020685853350202382) (lf 28499814446) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 31780407) (lf 8315212942824460) (lf 31780407) (lf 31780407))) (node (node (lf 87715) (lf 12388846809104) (lf 87715) (lf 87715)) (node (lf 33738290859) (lf 14180660309020) (lf 33738290859) (lf 33738290859)) (node (lf 111193) (lf 8954172279420982) (lf 111193) (lf 111193)) (node (lf 34560929471) (lf 8174888844025876) (lf 34560929471) (lf 34560929471)))) (node (node (node (lf 4758337233298133510) (lf 208189) (lf 6626779413372970) (lf 4758337233298133510)) (node (lf 14642600491) (lf 27418204176) (lf 14642600491) (lf 14642600491)) (node (lf 34275686063) (lf 12803060560926) (lf 34275686063) (lf 34275686063)) (node (lf 30722629) (lf 14521858017292) (lf 30722629) (lf 30722629))) (node (node (lf 7258857692533894) (lf 213369) (lf 8600954971672636) (lf 7258857692533894)) (node (lf 32123999887) (lf 45636632) (lf 32123999887) (lf 32123999887)) (node (lf 27030030985) (lf 7190141956287532) (lf 27030030985) (lf 27030030985)) (node (lf 17349179197612) (lf 8315624722817032) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 12528190825606) (lf 13426109218846) (lf 12528190825606) (lf 12528190825606)) (node (lf 64318131) (lf 13215362726940) (lf 64318131) (lf 64318131)) (node (lf 23100635779088) (lf 8949636525487156) (lf 23100635779088) (lf 23100635779088)) (node (lf 33356411) (lf 8597924872222732) (lf 33356411) (lf 33356411))) (node (node (lf 6345029317903492) (lf 12801165244432) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 8202770973) (lf 14594320924700) (lf 8202770973) (lf 8202770973)) (node (lf 38427) (lf 28502960186) (lf 38427) (lf 38427)) (node (lf 67501761) (lf 8598475701782548) (lf 67501761) (lf 67501761)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 207763) (lf 9023162071175188) (lf 4650039322884967428)) (node (lf 85543) (lf 17336668010512) (lf 85543) (lf 85543)) (node (lf 16794286637) (lf 14045636759580) (lf 16794286637) (lf 16794286637)) (node (lf 128733) (lf 34140126266) (lf 128733) (lf 128733))) (node (node (lf 27022140041) (lf 215361) (lf 8597104265027626) (lf 27022140041)) (node (lf 14645746219) (lf 14587887921168) (lf 14645746219) (lf 14645746219)) (node (lf 34275679903) (lf 7261196016713758) (lf 34275679903) (lf 34275679903)) (node (lf 61196997) (lf 14522665423892) (lf 61196997) (lf 61196997))) (node (node (lf 74257) (lf 221561) (lf 9023992073611324) (lf 74257)) (node (lf 8386960926004366) (lf 12805997094936) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 31329723081) (lf 7190416834196524) (lf 31329723081) (lf 31329723081)) (node (lf 122479) (lf 8386818101245960) (lf 122479) (lf 122479))) (node (node (lf 8141339) (lf 51206188) (lf 8141339) (lf 8141339)) (node (lf 64322229) (lf 17338547059740) (lf 64322229) (lf 64322229)) (node (lf 28105347729) (lf 13218330214452) (lf 28105347729) (lf 28105347729)) (node (lf 66451179) (lf 9020274779388940) (lf 66451179) (lf 66451179)))) (node (node (node (lf 68101) (lf 206101) (lf 6626778608066596) (lf 68101)) (node (lf 6587436553) (lf 11564230922256) (lf 6587436553) (lf 6587436553)) (node (lf 34007775917) (lf 17345794844700) (lf 34007775917) (lf 34007775917)) (node (lf 113365) (lf 8951424842508352) (lf 113365) (lf 113365))) (node (node (lf 44906123) (lf 218445) (lf 8316591358901290) (lf 44906123)) (node (lf 31855040165) (lf 27400353816) (lf 31855040165) (lf 31855040165)) (node (lf 50690737) (lf 14589766969374) (lf 50690737) (lf 50690737)) (node (lf 61197991) (lf 16383600024618) (lf 61197991) (lf 61197991))) (node (node (lf 28089589389) (lf 209281) (lf 28089589389) (lf 28089589389)) (node (lf 25950510761) (lf 13219120837656) (lf 25950510761) (lf 25950510761)) (node (lf 105037) (lf 8951009841290284) (lf 105037) (lf 105037)) (node (lf 30729779) (lf 5780426305054732) (lf 30729779) (lf 30729779))) (node (node (lf 16530967) (lf 50415168) (lf 16530967) (lf 16530967)) (node (lf 50163379) (lf 23116929052) (lf 50163379) (lf 50163379)) (node (lf 6128983214411523092) (lf 47247412) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 6849983639568037948) (lf 6696457205206030) (lf 6849983639568037948) (lf 6849983639568037948)))) (node (node (node (lf 43330181) (lf 199973) (lf 9023439096567844) (lf 43330181)) (node (lf 23800924809) (lf 6556682056919056) (lf 23800924809) (lf 23800924809)) (node (lf 17062723119) (lf 8878027877404702) (lf 17062723119) (lf 17062723119)) (node (lf 52837) (lf 8954174695340104) (lf 52837) (lf 52837))) (node (node (lf 27560057477) (lf 217431) (lf 9020279611227184) (lf 27560057477)) (node (lf 6589011495) (lf 17338547059736) (lf 6589011495) (lf 6589011495)) (node (lf 28641168005) (lf 24203257896) (lf 28641168005) (lf 28641168005)) (node (lf 16042568028328) (lf 6202225919532040) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 47001235) (lf 25007256600) (lf 47001235) (lf 47001235)) (node (lf 15450533427) (lf 17480549957656) (lf 15450533427) (lf 15450533427)) (node (lf 8318658068976836) (lf 24473267246) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 34021427893) (lf 6696319497816076) (lf 34021427893) (lf 34021427893))) (node (node (lf 17054233) (lf 99960) (lf 17054233) (lf 17054233)) (node (lf 95803) (lf 13768073439260) (lf 95803) (lf 95803)) (node (lf 111315) (lf 27428165686) (lf 111315) (lf 111315)) (node (lf 9024618093459644) (lf 9018489146722324) (lf 9024618093459644) (lf 9024618093459644)))) (node (node (node (lf 6977933276680327) (lf 220469) (lf 6909078489036838) (lf 6977933276680327)) (node (lf 31590275755) (lf 25002275856) (lf 31590275755) (lf 31590275755)) (node (lf 34276212411) (lf 8878852511131678) (lf 34276212411) (lf 34276212411)) (node (lf 124611) (lf 33878505556) (lf 124611) (lf 124611))) (node (node (lf 23526186635) (lf 207213) (lf 8175856285416508) (lf 23526186635)) (node (lf 25682075307) (lf 14179318126616) (lf 25682075307) (lf 25682075307)) (node (lf 14112034373) (lf 33866971176) (lf 14112034373) (lf 14112034373)) (node (lf 16805829165) (lf 6203875186985992) (lf 16805829165) (lf 16805829165))) (node (node (lf 14592727393412) (lf 26220194844) (lf 14592727393412) (lf 14592727393412)) (node (lf 15719492147) (lf 61464) (lf 15719492147) (lf 15719492147)) (node (lf 32132402831) (lf 34136980526) (lf 32132402831) (lf 32132402831)) (node (lf 66973367) (lf 6908250365648908) (lf 66973367) (lf 66973367))) (node (node (lf 5263726381306497570) (lf 14587878453264) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 8809175004832922) (lf 17479207775260) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 23368217) (lf 25818595386) (lf 23368217) (lf 23368217)) (node (lf 17626476174526) (lf 6697969839011860) (lf 17626476174526) (lf 17626476174526))))) (node (node (node (node (lf 83589) (lf 220075) (lf 6203878945082404) (lf 83589)) (node (lf 24607806119) (lf 6766276462525456) (lf 24607806119) (lf 24607806119)) (node (lf 16793233949) (lf 17481623703580) (lf 16793233949) (lf 16793233949)) (node (lf 108187) (lf 7191381591232576) (lf 108187) (lf 108187))) (node (node (lf 13766479907972) (lf 200005) (lf 8175029235770410) (lf 13766479907972)) (node (lf 14642600485) (lf 17336668057616) (lf 14642600485) (lf 14642600485)) (node (lf 98881) (lf 8950045889560606) (lf 98881) (lf 98881)) (node (lf 62245541) (lf 14522669618212) (lf 62245541) (lf 62245541))) (node (node (lf 6581132809) (lf 212349) (lf 9023992342046782) (lf 6581132809)) (node (lf 8737021485) (lf 14180391872536) (lf 8737021485) (lf 8737021485)) (node (lf 8177095005538440) (lf 8949635451745324) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 12886153764588590) (lf 9020274242518024) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 41760395) (lf 17343526271022) (lf 41760395) (lf 41760395)) (node (lf 25414683285) (lf 12529507520540) (lf 25414683285) (lf 25414683285)) (node (lf 108115) (lf 7261748725321780) (lf 108115) (lf 108115)) (node (lf 66975419) (lf 8319473550413836) (lf 66975419) (lf 66975419)))) (node (node (node (lf 5511685) (lf 217369) (lf 8315628480913444) (lf 5511685)) (node (lf 14105727525) (lf 6415394811697168) (lf 14105727525) (lf 14105727525)) (node (lf 17343127581876) (lf 66649116) (lf 17343127581876) (lf 17343127581876)) (node (lf 66435797) (lf 17343110508608) (lf 66435797) (lf 66435797))) (node (node (lf 6047408653) (lf 216399) (lf 8601227433662506) (lf 6047408653)) (node (lf 31856089765) (lf 33855387672) (lf 31856089765) (lf 31856089765)) (node (lf 35395) (lf 34132786206) (lf 35395) (lf 35395)) (node (lf 60657319) (lf 14526165583932) (lf 60657319) (lf 60657319))) (node (node (lf 23794621065) (lf 14044983498768) (lf 23794621065) (lf 23794621065)) (node (lf 23801975441) (lf 14593515615256) (lf 23801975441) (lf 23801975441)) (node (lf 5984022775292528652) (lf 45150252) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 64349875) (lf 6273007517968396) (lf 64349875) (lf 64349875))) (node (node (lf 21381065870) (lf 17480969944128) (lf 21381065870) (lf 21381065870)) (node (lf 50163367) (lf 12805191785500) (lf 50163367) (lf 50163367)) (node (lf 7755433910044820) (lf 17478939373620) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 34560407277) (lf 6626775655276558) (lf 34560407277) (lf 34560407277)))) (node (node (node (lf 3936775) (lf 197927) (lf 6696735304340518) (lf 3936775)) (node (lf 31317117577) (lf 12388864649232) (lf 31317117577) (lf 31317117577)) (node (lf 17062196791) (lf 6556134180149278) (lf 17062196791) (lf 17062196791)) (node (lf 118501) (lf 33876408396) (lf 118501) (lf 118501))) (node (node (lf 14041896524426) (lf 212315) (lf 8600953361059888) (lf 14041896524426)) (node (lf 6589009423) (lf 12529507520536) (lf 6589009423) (lf 6589009423)) (node (lf 7473132551373956) (lf 7049678807921704) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62773995) (lf 6202638236395528) (lf 62773995) (lf 62773995))) (node (node (lf 7121154581) (lf 28496930840) (lf 7121154581) (lf 7121154581)) (node (lf 25146780339) (lf 17344184225816) (lf 25146780339) (lf 25146780339)) (node (lf 8318657665534092) (lf 25815449646) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 17350255036596) (lf 6626088192068620) (lf 17350255036596) (lf 17350255036596))) (node (node (lf 19799806586896) (lf 33874049144) (lf 19799806586896) (lf 19799806586896)) (node (lf 8471209515) (lf 47212572) (lf 8471209515) (lf 8471209515)) (node (lf 108231) (lf 14180671331382) (lf 108231) (lf 108231)) (node (lf 6886012574028577854) (lf 6274520420209684) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 9804452357) (lf 219447) (lf 9020278269049894) (lf 9804452357)) (node (lf 8245123388097674) (lf 25807585296) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 25954180767) (lf 12528182651934) (lf 25954180767) (lf 25954180767)) (node (lf 117349) (lf 66123896) (lf 117349) (lf 117349))) (node (node (lf 23529857679) (lf 218023) (lf 9020281221839932) (lf 23529857679)) (node (lf 23802498703) (lf 17340426115096) (lf 23802498703) (lf 23802498703)) (node (lf 10890807817) (lf 6556685815015468) (lf 10890807817) (lf 10890807817)) (node (lf 34019333805) (lf 8385306272746504) (lf 34019333805) (lf 34019333805))) (node (node (lf 8139287) (lf 28505319452) (lf 8139287) (lf 8139287)) (node (lf 15719492133) (lf 34124394520) (lf 15719492133) (lf 15719492133)) (node (lf 16383207115918) (lf 12531135441972) (lf 16383207115918) (lf 16383207115918)) (node (lf 6777925770117435480) (lf 9019312706707468) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 24338846373) (lf 17474107486224) (lf 24338846373) (lf 24338846373)) (node (lf 96829) (lf 14593515615260) (lf 96829) (lf 96829)) (node (lf 111305) (lf 26892341306) (lf 111305) (lf 111305)) (node (lf 17347443265) (lf 8316450967156756) (lf 17347443265) (lf 17347443265))))) (node (node (node (node (lf 83591) (lf 198925) (lf 8385310030842916) (lf 83591)) (node (lf 8104935923207842) (lf 8947707548285968) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 25953662645) (lf 17344721098780) (lf 25953662645) (lf 25953662645)) (node (lf 17209452237978) (lf 7262025213843520) (lf 17209452237978) (lf 17209452237978))) (node (node (lf 3938827) (lf 211273) (lf 6909079025907754) (lf 3938827)) (node (lf 8199096845) (lf 22559078424) (lf 8199096845) (lf 8199096845)) (node (lf 17070641) (lf 8950595645378590) (lf 17070641) (lf 17070641)) (node (lf 8601235784829092) (lf 14523476500522) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 10876099081) (lf 221565) (lf 9023997979191400) (lf 10876099081)) (node (lf 6588486161) (lf 17478939338776) (lf 6588486161) (lf 6588486161)) (node (lf 104011) (lf 26888671276) (lf 104011) (lf 104011)) (node (lf 34288291503) (lf 8601222870259720) (lf 34288291503) (lf 34288291503))) (node (node (lf 12803069781130) (lf 26219704372) (lf 12803069781130) (lf 12803069781130)) (node (lf 8597930391455892) (lf 22580056092) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 109267) (lf 27427641396) (lf 109267) (lf 109267)) (node (lf 129661) (lf 8601223407130636) (lf 129661) (lf 129661)))) (node (node (node (lf 18106885) (lf 212253) (lf 8316453114640420) (lf 18106885)) (node (lf 44388005) (lf 11839108831248) (lf 44388005) (lf 44388005)) (node (lf 97855) (lf 6133646834028574) (lf 97855) (lf 97855)) (node (lf 48671) (lf 14183087250504) (lf 48671) (lf 48671))) (node (node (lf 10346576397) (lf 212309) (lf 6909079831214128) (lf 10346576397)) (node (lf 31855037069) (lf 11978407427096) (lf 31855037069) (lf 31855037069)) (node (lf 100933) (lf 23129511976) (lf 100933) (lf 100933)) (node (lf 16267907625) (lf 17624163474515) (lf 16267907625) (lf 16267907625))) (node (node (lf 12114126772360) (lf 51191824) (lf 12114126772360) (lf 12114126772360)) (node (lf 12186746441872) (lf 17479744648216) (lf 12186746441872) (lf 12186746441872)) (node (lf 28105348749) (lf 17477865631788) (lf 28105348749) (lf 28105348749)) (node (lf 16271074869) (lf 8172963624921100) (lf 16271074869) (lf 16271074869))) (node (node (lf 13078081645710) (lf 27431596108) (lf 13078081645710) (lf 13078081645710)) (node (lf 50687669) (lf 14179586563100) (lf 50687669) (lf 50687669)) (node (lf 48729) (lf 12806281786422) (lf 48729) (lf 48729)) (node (lf 34560400061) (lf 8316450161850382) (lf 34560400061) (lf 34560400061)))) (node (node (node (lf 39654023) (lf 199979) (lf 6626778876502054) (lf 39654023)) (node (lf 8174891678910600) (lf 6767925729979408) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 8470158879) (lf 11840987879454) (lf 8470158879) (lf 8470158879)) (node (lf 117411) (lf 8954175232211020) (lf 117411) (lf 117411))) (node (node (lf 6316368399) (lf 207763) (lf 6697973865543730) (lf 6316368399)) (node (lf 8468059687) (lf 22580056088) (lf 8468059687) (lf 8468059687)) (node (lf 101959) (lf 25813876776) (lf 101959) (lf 101959)) (node (lf 65920747) (lf 9017388024473608) (lf 65920747) (lf 65920747))) (node (node (lf 11422415381) (lf 33874049048) (lf 11422415381) (lf 11422415381)) (node (lf 6556824359486610) (lf 17344721098776) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 6020121941324106766) (lf 8880503926069294) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 17350251358388) (lf 6696731814679564) (lf 17350251358388) (lf 17350251358388))) (node (node (lf 26147) (lf 11564209942544) (lf 26147) (lf 26147)) (node (lf 5660817756472759322) (lf 12806265531420) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 102039) (lf 33870641206) (lf 102039) (lf 102039)) (node (lf 34560931567) (lf 8596688995374100) (lf 34560931567) (lf 34560931567)))) (node (node (node (lf 9808654857) (lf 215355) (lf 8601226896791590) (lf 9808654857)) (node (lf 6588487205) (lf 7472850127589392) (lf 6588487205) (lf 6588487205)) (node (lf 25684700831) (lf 7190414955148318) (lf 25684700831) (lf 25684700831)) (node (lf 27576869) (lf 28364553770) (lf 27576869) (lf 27576869))) (node (node (lf 23529856647) (lf 207221) (lf 8388199470112828) (lf 23529856647)) (node (lf 32124526223) (lf 12805191785496) (lf 32124526223) (lf 32124526223)) (node (lf 5911824443228325896) (lf 8949223134881836) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 31869737645) (lf 8596687384761352) (lf 31869737645) (lf 31869737645))) (node (node (lf 41758355) (lf 99868) (lf 41758355) (lf 41758355)) (node (lf 49638067) (lf 11978407427100) (lf 49638067) (lf 49638067)) (node (lf 10892384785) (lf 7190417907938356) (lf 10892384785) (lf 10892384785)) (node (lf 13238136269754456) (lf 8175712404011020) (lf 13238136269754456) (lf 13238136269754456))) (node (node (lf 24338844293) (lf 11976528377872) (lf 24338844293) (lf 24338844293)) (node (lf 8202775085) (lf 17479744648220) (lf 8202775085) (lf 8202775085)) (node (lf 47643) (lf 8950874281383994) (lf 47643) (lf 47643)) (node (lf 26405626247232) (lf 8598063384919060) (lf 26405626247232) (lf 26405626247232))))) (node (node (node (node (lf 99979) (lf 197903) (lf 6696735035905060) (lf 99979)) (node (lf 86569) (lf 6766963657297936) (lf 86569) (lf 86569)) (node (lf 34006726325) (lf 17344989535260) (lf 34006726325) (lf 34006726325)) (node (lf 24422941) (lf 27699223616) (lf 24422941) (lf 24422941))) (node (node (lf 44898955) (lf 211277) (lf 8597928898754602) (lf 44898955)) (node (lf 23801976485) (lf 24441796632) (lf 23801976485) (lf 23801976485)) (node (lf 34544647869) (lf 8880501778585630) (lf 34544647869) (lf 34544647869)) (node (lf 27577927) (lf 14526160865322) (lf 27577927) (lf 27577927))) (node (node (lf 10884489737) (lf 215423) (lf 10884489737) (lf 10884489737)) (node (lf 10700453750265872) (lf 47737880) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 54368971) (lf 27425544236) (lf 54368971) (lf 54368971)) (node (lf 16455422287022) (lf 6202226456402956) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 16005645) (lf 13219146793018) (lf 16005645) (lf 16005645)) (node (lf 10915272581735462) (lf 12804923349020) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 109141) (lf 28501387316) (lf 109141) (lf 109141)) (node (lf 16807942717) (lf 5992632319232014) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 51712645) (lf 217375) (lf 8177090014781476) (lf 51712645)) (node (lf 44387977) (lf 7048850952969232) (lf 44387977) (lf 44387977)) (node (lf 17062723131) (lf 7048440515153950) (lf 17062723131) (lf 17062723131)) (node (lf 57782480) (lf 33875359816) (lf 57782480) (lf 57782480))) (node (node (lf 23257750155) (lf 221525) (lf 8597929704060976) (lf 23257750155)) (node (lf 8316454742348940) (lf 13215362726936) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 5840189336398889988) (lf 23397948456) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 31333388969) (lf 6624300948789256) (lf 31333388969) (lf 31333388969))) (node (node (lf 13380115) (lf 17476662393872) (lf 13380115) (lf 13380115)) (node (lf 91699) (lf 14594320924696) (lf 91699) (lf 91699)) (node (lf 31867642573) (lf 24204830766) (lf 31867642573) (lf 31867642573)) (node (lf 16271059509) (lf 5992632050796556) (lf 16271059509) (lf 16271059509))) (node (node (lf 8139281) (lf 55658068) (lf 8139281) (lf 8139281)) (node (lf 50425012) (lf 17340694551580) (lf 50425012) (lf 50425012)) (node (lf 60999) (lf 25817546806) (lf 60999) (lf 60999)) (node (lf 9024618900871356) (lf 5992633124538388) (lf 9024618900871356) (lf 9024618900871356)))) (node (node (node (lf 43851399) (lf 197939) (lf 9019316196368422) (lf 43851399)) (node (lf 5372023466279846922) (lf 8949356815739920) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 5730834862954798110) (lf 6767790170073118) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 118435) (lf 34145369166) (lf 118435) (lf 118435))) (node (node (lf 6316367367) (lf 207203) (lf 9020142440708146) (lf 6316367367)) (node (lf 14910510607) (lf 12392604915736) (lf 14910510607) (lf 14910510607)) (node (lf 52792967) (lf 7473128226723880) (lf 52792967) (lf 52792967)) (node (lf 61707947) (lf 6625950216243208) (lf 61707947) (lf 61707947))) (node (node (lf 28635900549) (lf 26213891100) (lf 28635900549) (lf 28635900549)) (node (lf 8527424342803602) (lf 55617560) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 32132931275) (lf 14591914453038) (lf 32132931275) (lf 32132931275)) (node (lf 33353271) (lf 8596687921632268) (lf 33353271) (lf 33353271))) (node (node (lf 91811) (lf 12526286286864) (lf 91811) (lf 91811)) (node (lf 25684694683) (lf 14592978742300) (lf 25684694683) (lf 25684694683)) (node (lf 23374409) (lf 7050093540704314) (lf 23374409) (lf 23374409)) (node (lf 34560925375) (lf 8315626333429780) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 4758337233298133508) (lf 201023) (lf 6697148158074922) (lf 4758337233298133508)) (node (lf 8199099941) (lf 8880499899537424) (lf 8199099941) (lf 8199099941)) (node (lf 34275686047) (lf 8879264827995166) (lf 34275686047) (lf 34275686047)) (node (lf 30722597) (lf 14522663326732) (lf 30722597) (lf 30722597))) (node (node (lf 7259957204161670) (lf 214393) (lf 9023167439884348) (lf 7259957204161670)) (node (lf 32128196263) (lf 23385365528) (lf 32128196263) (lf 32128196263)) (node (lf 31327621831) (lf 7471616935095340) (lf 31327621831) (lf 31327621831)) (node (lf 16317982808236) (lf 6626912288924680) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 6565397) (lf 51199006) (lf 6565397) (lf 6565397)) (node (lf 32930883237) (lf 13765120637980) (lf 32930883237) (lf 32930883237)) (node (lf 54894285) (lf 7050092735397940) (lf 54894285) (lf 54894285)) (node (lf 32831035) (lf 9020137340434444) (lf 32831035) (lf 32831035))) (node (node (lf 8034429471640226) (lf 13213483677712) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 16793237037) (lf 50364444) (lf 16793237037) (lf 16793237037)) (node (lf 63003) (lf 14593525065786) (lf 63003) (lf 63003)) (node (lf 67500737) (lf 9020688169994260) (lf 67500737) (lf 67500737)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe395d58cbe32e24c64a32408369927cbca35b8eed44dd20244d507b4459079926cf7a1c3885548cceee47d923631a92323e763373c08c6a2278ebe3e750eb8cd90e9458cf022279161925ceba3bb6493242a31d923d15244b4b4b2c88b49410d1364809041922cd6e68b648726c89f1402c00e46b9009920e2924175ddf079a25d45ed1b245e5dcb7899dca1129ddd454d236454647f01d811191ec39251a636f0eea36d91dc8b291864732c88bc20ab8e7e30f8b4d261cb2e261646f3598ee191acd6e2f280ea26c8af227c4e0b3b38e0a2d8646722c8412189a0b1918c4121d2644b3b9910b912921d391e3564424e0b3c788f20c8a4561f48e46382645f2f48c4a2c882a239d8b4e916e41e3b9642f2c882a290b64570bda4530c8836d913ca3e30b63232308ffa8c8644b48891f941dd07646c9229911cefe39ea4431fd8f4990fcece90ecff68f864373038c121f364332c8a42f39d8b4d90ac8f28c864272b18201908cc128de641f35e91f9906ce7e3b964171d0a4131e9a40f435a40b48890e9901cb2225c8b45900cefa8d750d348d90d18ffce268fb63fb3b991ef47b90d18fde36a47d63f326c918348d91822e263ef3b08eca33663eb2f78c79444d11644463e7490915f477915d8f8cf063f163df39e8ee588fceba88f63db3128b2239d8f4a0ce8b4d8f5cfc68f4cbb20d863cf3ffa3c1458c68245863cb23fa2418f1cff28f0cc5632063a320da3a18efcd120ff63bb2eca3b7232a2418bfcb2e8bf63b33148b1231f63af30a8f818eac742436d202436505b48090598e9cc568e8cf123e0632f8cb92318e7c8e68e6cfc630a83618e5c0820b0a39300d81a1363cd06363617b16fa1792d8cf1e23f8fd12d6cb2e2d849872618b598e3cb2e2d641270a286ad048c12200481258e2cc563e063873898e2e33663833bf87ea3d2637f235a37b0bd83618ddc31e072835d438d11643863738cd916d8dbcdaa137636b48d92318cac8128ca636731a8ebe2228f9d8d8c32289087ce0bb82f61ad635f31a8ebe22d8f9d8d6c9ba2896357488921d8d4d2268d08b4d45cd1723d29202489634f1a086e527dc9f68d2d16e8d1d22244c634348091718cfc8ee0bda2418ced21e8cdd22248e633345b9222415508346c908141bd22241b632f48d91058cacfde8c9cefa3d24d5f0c783610f4c06e0f44d5b3578d5a2ed63233c7a31f3b38fc5032c3b635780c9131c4c6336506346c90618c6c13e064631713088698c4d0664224e1f3e58e1d8c3cdaa04f855213862bf8af908d8c2cf763458e058a8c14e30b41a704fa2a1067c19e00581a51c0c3be1c063073488e9d11ec5de353847a8b063030dd95451c0c28a1c0a2a58bfcc4e2d862f7051a2f58bec3be1be8e5e1ad512346b91218bdc5d213762f33418d518bbe2b642262eb32c8d898b9c0820b045e725085e619d62e3250867526fc9be012497f2578b4225f46df0e88cfe1b783cd085c12e08581718b7cd0636240cb03284358b6cd9e37e43270ca832601251ef48d91f542cc5f202f84de32c8439427c3261f34637427921242c863542fc91e1df4a8702183b22a149ab2588a8a26a49832578cfa2d089812a1c7061024a732a18a7230b506748490bd408d022419500f3a182b640391ed3e3db226638d6e6d34f7f3df8c0e3e362d73538d898b4c0c22ed62cf25889a98b2c0ca2ed51eb47691e98b1c3b202185660fe62c302f84318afd21642d62bb10a842e0098cb213951d334983b21c583fd405d01647462b7484909d8acc3b20258d2a1014d533528d892b3c9660308ace35489c542bcdf6368cda23698c2d2a8d21642b45cb11a83b2172a2b21008c9e3288aa18acc012005843232c84dd1a4c27e1a462af258809634a89a1413c9620258d2a269500f403904d8aacdaa37f4aa310c80261374a972a88c0a2a5503746b90358a9ce5e1ae62a317384d58a7c3b20258d2a100629b021819146ecdbe05484e1401d00646e8c99382c14636d84dd380cc4e2f58c7d081ce023288e09080c20200982058a5d49e5438e82547520b1b786e2768513b0288d42105501f0518daa139501b47f92024434d9736599212e0d206482901a407913a41889f22e083058a4d1de44e628f2f78b1631f4d976228d6e6554d933658c9e364628b18a95f98a1cb2e2f58bb58a0c4521109dc189fcafe28f8ad589ec13e150819117dc5f689dcdb638f627336e84dd28ac31e0124a1f28a8b922874daf36c8dae30b4d7b488916d35dcd7a3238d7589bd172480907189aca3229762673c484c221087d1898cb0226e8add897c9ba2c08ad5896cf1e3f262572c28c5231e62533c48f89391cece3c78fd217e87d1390ce4632c8e41458c3121fc87a51edc7b605384e11f2c9de25e8afa447921645847c71f28c2a1f1624f0bb831a0db624b3428d85891cdde37a8cd9890c3220d8623f1a087412f8c2e60a983052dbcbd23b941432c88b6e2f88b4d04ec13a0508c2d88ec28a1ad62370e883d1) (ReplayFast.packedGroup 6 0x991e36a8cd66436ed9cea98d9c1198fe44a911663b6e99cda98de33622782e61a0a3ab3afa3a998cceba8cd889e1a0a3ab8ea923d98bd6c23f696c998ad66e3f69665989c6822278ebe988d1629038741987caa242d661b0e2949d985ceba91765ff97f8a150b5cefa22a92368ce8f9d0b2c2d600682c9984ce763b9650f2efa50d983c14601250b305190b18d4cefa8d4507f41f8ab5982cf022298f9d981d1922db660304f84dd97fc07e8b365fb25a8c2d97dc9ce3ba65f32ec836d360c0861024d7f3ad8ee526dcd7e3608cd9003c9b600365ef3678cd9910cefe91065eb3c787cd979c60238f44d313487d1978c01210d4e2b4499099388ce2a3888cd9977cd1a26865db3ae8ee9975c2ae93365d32718bb5973c2ae7f9650b30da26a9428b45972cea2971ce820aba5c32079fe196fcebe461923d96ec96e2a7624b342a24a96dccb63a765b3348899996bc7a643cd0f248b4e5b3968e9d96ac13606465a73c78fd1968c9ba2b4659f17ea275966ca32440499f022899d965cd22269659326c91fd07bc36e07ac1ea07b8049963cd6e925658b3c4883e3e265873708f7991dcebe91d658334aa2cd95fcd9e37f64db3fca4d995ec90a0d849f725c8c3627d8b4995de45a2d3657302289a195bcc6a0b98ebe44a92463e6653394c924195acaaa8f98f99959cc3a0a98e822d365633088a9d957cece2428fd1956c0aa045655723fa54d954c02a0b0654f3c78fc541fd15e41f654b2e18ee5951c07e01c8a95950c08206449f32e2a29227c51cb2f591c994fd23a8d5923594ecbd28f665373c9a2f594cd15e2ac652f3be8eb63e6635f8d7a3f62db652b00d82c1949d022492634b8d28b45948c0260454acb36b8aca292651f26c8aad946c07e26765173458df9944e3e62aa650f25c8b4a296a50b4529175941d0d288f64cf30d89729338b49940cbd68f164ff0bb804992fceb691dcefa3e7632b0d78322244415705580498c0cd2226862bf9078b4528fca3e2b44eaf1c68ea33ab8ca63a8464388da2be19042930bb82918aecdae38f500b402919d8a0cf023e7524f8c48695484cff248452373128efe2008f49488cdb613852170258d2a10252133b3a3e1480cf063f051ff28c8aa947ce38e2d682be26851e302489a1477ca6a30b51db3438999475c07601f8b5d472cc4e31e51bf2968aaa257d15244f47cb25787c92e0cbce2e051b73afa475387cd3638751b30dfa3012f8cbc62f843d334083d146bcc4a8ca513b0eea2b942cc3ba42c41a715081a5445c44e8a046930eb86911a6c45644e46970eb869512fc3ae1a644170e984150eac3aa12f44bb0ea84b925ec95e25e4b532c88b510f3c3a20f343db0e883d92abcc662ab4b4f2c88b4d2d1cb222d14f9f31a8f9d0d5cc6e0d54f9b31a8f993e9cc6a3e94abb3198ab92adcc662ad4aab3198aa92accc662ac43d70e883d50f2c3a20f250f344590f1433d116433519746c919544ad1b244a504747c9045447d216447508f485908d452d1de45251874809185464d20247f50c748090c5463d22246351434889141430d2224304e5348d8e51440d23646450e748d90e526dd10226d51ab440924d469d10247251274409125459d1ae459508746b9085409d1ae409504b4769049326d21232651a348491d540fd21240f4e534788e51326d1b6326519f46f8c99300d1aa300519b4688c01465d1a630051934668c01463d19e3004b8b4638b89462d1962e251874628b8944ad1922e250134618b8926dd12a26d400f404800d1d5cd42106c3a6106428f1be8e5e0a387561ad49872f68c5a2614fa331a8fa12dbceba2db41270ef8125260c06a26062f70eea2f58b0c3b68b0501f0ee901d8a9c3be8a945f735585f589cc3ba89c440b0ec8409101c3b2101499b2588999269c96226947b70ee87b50a4cb3a0a443ff0ec83fd100c3b210043fb0ec83f910dc3b610d443b0ed8439135c3ba13544330ed843110bc3b610b442b0ed84292dacb2e2da4b5f2cb8b5d2d9cb2e2d94a4b25a8a49267c96226749a325889a1271c96627144e70ee84e5136c3ba13644e30ee84e1137c3ba13746bb0ef86b91afc3be1af46b70ef86b51abc3be1ab46b30ef86b188ec3be88e64572f7a4bd23bc8ee915643f236a43d8c3c3ba8c3447b0ed847946ec3ba46e45cb14f85c9895cbde89564fb2f78c8193dca3229664f3077a4ef0c888f60d964eb8fd8ee5939c90a90864e33428e9a32d8d89937c2e61d264db3c1a4918d4ce828d464d73028c7d453d22a46c914d8d4cb22312881e8d464d345e92298d1c9b289a89ee8d191418d4cf4a0aba351933e34a27a516f45b8b8648890560c164cb2f48e7690ba4c79078ee9930c1ca074804990bcbd2312a42d92fcc522c28c7d92eceba3b964b74428f4992ccc522bf8a8d8f6ceb63f68efa312881e39ea44a3d24edf47e8edd487ceb63f68efa2f08e763b991fa488916e487a3d992be4a668864ab57582a2694501b40689318efc3b28ef64a7)) (q (ReplayFast.packedGroup 6 0xaba6859d0d63a5b296c622d881e876434f3b5834e5af671b9c6a00d0d3ced69c4834e2f78c8a2c5a7330dd93d10d3e7126b8a47245a8bc22c88ed61dd834e9a296d69cca3da0dd96d24f48c569cfcb06321673331b969658f96b60baa3f10d3e7126b8a47245a82ae2f08b223b5a73231ba6821de8f1e2338fc62e58eb28f38c8a3a89fee5a583760d393d24608b0626c96b59cec2ae7ce83527fb67372f08bca5a46733399a6529cbcc568e8672b3158ea280067133b595556cecffa8e74ed73b59b3a6115d1b3c1a7116cec7761dea6826b88ed66ce8e7e0a99d1a617a39e2f497c25c18eba0b98c6e05098122f78c8a2c5a68f0df9405746cbd23ad9d1a30c8c5695da5d73f69859746ceb631a8bd293e97c260482e60505b3b3f58ffa3ff8ea26118e7e0a99d1a6ce9b6b3ae8eb65f35b3b2f4a5769968c365f2982e0b9a45605098193b5dae23b59b3a3fe8ffe734a53a7335b3b6da8ed66b887768e79ba273482e694e9cce8f38b9a8ed9b3a6fe63d323781de0da639f8f48c82745cb962e6a39d407c58640785716daced6650c3726524ed76b8829e2f4a6821de877639fa47245f8d7a40891fa6da8ed60dc9be63ae82e62f8a5da0e29942745640f315a4f9745d4226ba9921650cbd227981425088c667458b066505be70dc98d96dae47235e91fa30f8e7e0a78fd62548ffa3ff8b6e3a8a5c29a34ed76b8a47235e91fa30f8e7e0a78bd29a0877a1dd9be63b5a5768068b6e3ac8eb63a89bb2239a4393b5ce7e0a78bd29038c863208b962e6a39e8ed8ed66da82e60e2814231a8c665468b0672f5b6b91c916a30f8b220e294b26ec9b6a2c48b0631a83123c09b8e9669b993b5cae62f48b7e3ae8eb63b5838a52fa5d62c49b8d903ce7e0a78bd23048c568f48ea2746a40e050a7273ae8eb66ec640f0a782da0b9a40d6f9dae239f829e9a0877a1dda72a9c99be60b682e63048c563a8a40d9caceb63ae9be68f49bb19c9dae291c917e4088bd20a78306034838a45a8c3e39f8b229a0877a1dda4c695d9be6315a7263a889ae74691816f9e47245f90ce45a90e639fa4fa3208b962e6a39e8ed9b869ca9be61a087f21b9672b4589bdd9c9cd66315a3d29c1a7227208fda71f67232f78b1628967079c895198f4cc1230388e68f4a7059c8cfda54567072398fc5995c9363f1640f8ed836224d9fe220787f26dc51db7fe91da8025b3b995a40e4585b1f319a3f16b8e7069a0877a6b88ea25e796221de87766c79ada6d49b273aea4c96c7c2a22f08b223599ada6d48eba0b98e7690b9d1a45a838a05091825269b2226b8b160438bde2895aeb2f78b163225ae31de9ae25e749f331989b227c5ae36b8a3ce2e6a7061de87769c89ada588a3ce2e68b96315a4fa321877a9c9838a0a88c3e2f08b226c99b566ce8b4e2d28eda9cb9ae96c6e72a5265aeb31a9aea52483128cd8f022c48b0648e9b1a6c78a324635b3b0b98eba9cd91696c9c2e63ae8ae62f08b229cc8b4a45a91768a4a7366c994a627a8b0626c9b399cdcc6a4609b2252689b22c19b319ccdb229cbd49a25ca72b2c49b2d931cbc29318b4d9c9e39e9c567238eda71f9c596219c6c33a87f67170dc98c59c4cf829c3c93690e670b2c48c859c1c77a6cf5ae31de9ae26cf66ff07c83656b8cffe3fe8fd61de87769bf97865829ae26b98eb691766ff3ff8ffa3f5877a3aea6fe9c0921e5e767031de9b519bfd62e6d8a45e5ea623f0baa23d9beca4a30b66f71a0889a1fda1ad98ecfd63fea63941fd07e0d566f33a09fed88fc89a88f420b0828b0607d66ef3aea6599bacb4e432d0ca1b966e73738f4d6eeceba3ad9bb99b8cb9a320663f39ea63d9b7c89e22d98f9843e10e8448eda84166d39b4a6e29b7a0fa14b9ea19b8c4ee14685167aa66df13f85027b166d39b4a04e7a0850a80c66d39b49e7e148a0399b6c4ee147851684d66d713f850685d66d313d84f27a266cf0a082f99b2ccb63a966c785f9eda142a10d9b0c08e275cd2610241432c8814245a917e35e918240891fa0c189d63ba66bf024a2cd9aecebe59065f731a89b246290e21d086827014eef3e8a3f63bb41432c881422d4a6ba0c190524089182483a5f59aec9d2278918247d8ee99add0da48fa3359accc362d349ff28389fe2ed652794983059abd50a5af837e65266ab347856e10266a73ad8eba52f667b589a67a63266a339f8c3695d667f99f98cd9a7c9722d2669b934a3259a5ce7e528669339ea4eb3bea4ea3e7668f2f09ae26ee8e7e3ada5759a1e5769a18e7e58a668b3ad8eba592668739da57589cc7ce89c87c59a0c77a0b2667f0df94a199ec37e52766772068e7a2f08c3a2d3917e8d090ce48986ea1478f5199ce3424898f5199bc2de6374553154a36d99ac8c613087d1999c65a16166632548c81997d0e249266436d6a6425b6665b2f08e7630ea575432d17a4326657227a23d8d3c7f68d3665339f8e7a5b161b37f28b4286c664f2dba64b8fda33598edbfe98e96c1) (ReplayFast.packedGroup 6 0x4f8585807ceb68fd5dcf3468d223df5db3773845e114846676c5dcf80784621129dcd807e01e76e611734987163a96063818a13281a84ee85c606381884f2145a041818e05a13fa1057b4ded281a9eee146a1717b4e0627b485167a4606314b852281660373188de63e15ee365ba48a6975ea701d811d7a1de867b8a11614b9ea57b8c4fe1409ee17a1e036818850a7a167bb0d48d959e0e7ba9e09eaa1419e899e0c5129e067bb7bca06e140a1359ede7b6142852e81167b77ae84fe7a567b33478f7d9ebc37259967ab63d837259867a709282662b567a300580360b1679f004802a0b1679b00f80220685a0f518973e0589a0d9e5e7969e6a14e1429f059e6c50e14e9ead9e5e1d284a85127b9679300b80328fb678f34784019e2c44a114a051622d88a0dc95a99e1cafe31e57db34983fd532d7da05b815e532677339fa7715f6d3fa05997d99e0c53680e677f02183f99dec34e1e067774c8878190ee43a2e5a3cd9dce4720aba76f45f90ce1ba676b175a7651edd1ba36d87b630b676736d84d9807c456807676312383f9736d8ca73698dd1e8c31688f889a1e8413b04ea642064675f39fa4c59d6cd1e0ff47a3435a40a1e86757311816e0d167533138bd632066bb3e4a68a9ae674f5998e7a59a65370c887ce1f1a5360d962833ada2819d2c08a9d1c13606567430238b699c2c08e0258b5d9c0ccba3318e3d98bccae0078cd20b08e9e2d65b333288e3d6cbc43a3b28d563f443af0e983ae1d153231de979e1de87766b6834e2f58c4e3208ffa2518e022b9877a9c096226d39b564c993220dc838a3ae8efa631949a98ba28e8ec8b0669f9b226cba6766cc67030d38bd68f3a70188ecbd6313a6de397a23a9c2672b3458e9d9c4cbd6313a6ab8e3a6aa2d6670b3a78d222d766df2d6a38e0a2a6ab02482c19a1cc0e30487d19a0c4c215d666f3f68efa8fdcee68fd8f9998be4c219988de077a3d20d9a66e98b667722ca51199bcb9a304a643020808a2d7651338689b228ca5123e964c3804a4c198edde20c09f99930e4c228ae0120da83660bc8a2998be0128f481de0bc836609b831e0418049988e3ee3f341cf07381d601265f7041810201265c3021a6a993fcefe3d263ff3f1a3fe3f2646f35c91a64266413232895944cc9b293389ea44c91420cda2698fcc8ca0c887cd270c3220d941db27081da2b5639f3308ea5804c31a0bb8361746cfd62565cdb1a098f938ace2a25e42930c682916d6c3161fd8efe4a75b4322682ea88f831643790820d55b3723283656b7c2ee8ed5abf3b9910a3d55a6b3188df23e150cb39fa4720ab87f21a090c9458d16243aa335560c0720654ab328c8ab1543c2ae7f8539b13087c54cacf121f34be30b9a66d0d3e6821de87760d396ce2f88fd625189523fe8ffe615932a6d09ba698e9cda735829e2079fce0dc838a22c994e5439d1a6af532b3a882a24ca9ade560a5c26ed532b3a8939a4ca8e82737539f39886b54cac2a26d79b5a4cb932a986532f0dc98c94cad32e7f3932a0cf9e654cbc89e22c9af67469a814cad32a4cb882220099ea6cd9af54e6c2a27f8833e0dc838a79d9b4e20788164e7939a658951e9909a6a6cdc17e8ed8182476c2f293f4be30d398560d396ce2f8838a5444ed70e294b52f8c7761dea6820d396ce8e78bc60a88ed630f8b4e45f90220dc90ce45a8b222f89baa0dc99566ce9aea0b98c667389c7a3afa3f12f8daea6a6a4123218c8a8048c0a3158b922e68ea26cd8ad607898ca637993a2f8992625c89e64765b376cd9b9e6519cc28eda34e6fd64132c19cb58e7c34e73260139ca8c853b5c34e3b59cc9746c3226b8c1de0d94ed71de834e3b59b4d6a6cc529c255df0dc99613b5ce821dd877a0d396ce3b59cdd560dbb63a09add3b5dbaa3999b4e315a3ce2e59d1a738a3ce2e68c568e895823b5886e22788b20da9a9a077838a5344ed73af82e693e8c862f18b223b59be20e294d22c1a5f66fd4ed73af8ed5560cebe0b9a6de0dc98fa3b5c682988434f6b887763b5a7120d396be0ab8e7e91c917e43396621fc86e61a0963d4a7c682226a41288f434f9c48ed66b8a6821de87760d395de58e95824a792a23aea3b623283222e68bae0bc82ee0d9a3ce3a8a6525b1881e804a39e0cd9efa04d804a01c808a6ce881e31296ca98ba3da8c9a7364898a22464a46d8e7e3b62e6a3ce5b1a65225488328e78c82574a62e31496a6373820688c60137f889528e7a62e80655df0d3a7123b59ae21dd8e7e30f82ae9a195de8e79585577c7763b59ae239fa71230f82ae9a1834e577a3ce2e6a3b656155df0ab8c3e2f08e7e1dda68a95da47245f907a433a6821de8ea29d087de253893620c86ea7f095de3f695e299d851a2ff8345577dfee56396e259195de0c88f9622c84ee0d9a01258085fa7eb67437f8881e205958e57788ca19689599a1cbc23f58ffa9a2a5750d3e7123b59ae21de87760d38fd625189523fe8ffe9a28ea2994a7422f08c3e))) (q (q (ReplayFast.packedGroup 6 0x3a38e8a8e150f33bf8c4243c69574579175334ccae3348e9da54c086a3165b7327a5b5910e5ae910694f32a8cce3a7694ba228e7e73368ff327a8fda20ccba3338ed2a20684b3338cc625aa849a51ccaa32e8d85a10ccba2598cc625aa841a44cf02a4465772f0a575a50c54608155a702a81f54f3d5a603a93cd960c096960693f25c965d466d1864665dcf77389998bacca28ba693b1c4a9370238405a4cca1236468cf023a8cd0a2c28a1ae692f8aba02da4ace563a78c9e3b4692710a842e0318d598c0cbd68bfa302a0669232f482de0c1691f05484e5a46cdaa13869170ec83ba15c69138da8f9da43cff6a2e689b3fe88cea268c8190ccbc290c690b151a6858b7cd06a3fa2dda41cd1e101690336a8df5a3fccb237d68fb2c18a49a3dcca23308e9da36e8da9ca469b1a688aa22d94a9a3cc0aa04468ef3fea31f236a31d666ceba3ad9999a3acca23308e99a39cbc22f496bda38ce1a99b68bfa36a8bda37ce5ea2468db3298cc237d68d778d830280668d336a84d9a33cd1e10268cb13287d1a31cd2610168c337085859a4ceb69a466079819225a2fcd163a668bb3c18f85a2dc4c218262bf35b8c3625ca2bda2cc8ce89668af383a66da2ae65258a50f3a2987fe12d90f1a29cefea2950f343c87a98a0c8aa8a068a71ffa6e5a28c8ce953689f3738166298689b2e5a54d9afcd1a9af68978bc9115a24cd263a7688f1f18752182688b39d8e7a6cf639f328a39d9f6c8e290e488712d87a921ec88621e9b758d2e7da8d299018f8c80a39e8f498d6cbde2c0a359870cdce7025213241921186dcff28f85c4b817a6d68425b833ae8eb66e05b136c48e7a39d9b056c4db1239f9c497d1df6e7d184fe7d66123848a14e870879a874612386da1361e4a12186dc79e1e5a1b5a21c4e23288409a20c9662cc8bb5a1fd81235b9729a16c17e06080498afcbc28af676f17885da3f4615b867a22613ea1599ace76e9ac5edb7b68b42796641b9d683fe3498f798fede1e885846281e617f79c9e4e1479e5985be16e85f8b427ec61cb7f3a1ca2d0a1d98d2c87aa1652db2f0a4193bccb2230d918d03fd2da4b7804903ee34a27a400303e800203f4ee33b88b723bc62bf8af8ef188fceba8fea23da1de3c22e5a875a1ec8f689066e30d9836a304a6e1a1dcf062438fc5a1ccbde2c08c7da1bcc4225ca4499a8cbd20a9a6a1a1ac36a0d98b9a3048c7d928c2f692868679348b45a18cb9231f463318c87e224c685f2c18c7e2e48b9a2b58c260d7669f30da69da16c87221f98e5683d4ca683666f3ada66d1e8c6821e8529f0c5929d052cc0a05249f72ef89f5933cbbe93365db2f4a5d9a08cdaaa0844270ed84259e1c2ee0d766d713ba6d599ac83299a64972f4a495394cb2a39451b30e191b1916cfe29164f573be8f559d8cc529e1673701ea76195ecbd29cd65670bda5790f4cbc695943a30e883d1069c3ba069681b2f5a8199b0c72a9b0645b3c0887e3e7ceb63e7644b39da45a2d14acb30b814b0528ac927eceb6912a32502dc0b627e89c546fca3246f68570c8835da14cffe9d451733a091722d3530f4da8dce4c3684748ea3568c964b3258896a92c602f2f58c4e8e35ddb25a8cc62598cba2c1a8462b54a8f258896a3148b122a3410f258896632e8caa2f78b162858a1a0438d89772ddda7728456118a02da13e4d23d1684b3ca8c2da11c1e638e8ad1a10ce3a2b8683f1238401a09cc2a3e160871db8ea580ad3963869319776de2683984468215db34aa83724bb511776ca826445a02a1169dd9a0ec3c29e085329ed47bf1ef8c2da0dd07a0d1683323489598fde3f615d682f3c48f85a0acf1230b682776c9df6816844682e68231518dfda07c8c6256681b3138b5d8d9c83a13083f215c4f573f7a3653d1cf462fa8f55324c14636d8c91992cbd2992a495a05cbd23ae82e692591f64348745154c13e15488c68c349ab0228d1a26a469b536889a52f43a70e98699a04c3ba1388cc6012678f021a78da03c13e135680b34480861006807353842d12fce4e12f67f301e8401121c4869fc413313d8131689ca56689680335584359ffc89e558442732e842601267fb35384359fdc6ee1da42170cd82159fccd4e02c84359fbcd5610b67eb02f84299f9ce1a60d67e302c84319f7c0b210a587761d989222b999961dc8ba22c987591be2ee91b67db224888a21f98d59f5c33605c67d30288d459bccd5610c441b0288419987cd3635c646f02985c6351cd4610562f73788cd94f1d3c650783724ff50ab35c91a642a4b87355a2c11cfc2ae9bc473b1cf8b861ce4dd336a85468bd43ab34d8dd104cc1320ea4dd333ba46e37465e73678d562b1a5e5374c06288d43ab366859a18ea61e0ea4c9317e84dd323cc8e3248dd140ac0f644990296b8c8de6b8674701c82469d167cf3678df502bc0ae7a964bf3f6a4bd282ca0a343807e26967cb02f9b2d9f1c2f623583699f0ceba35b8ee99efdec6813853685d63f713684e6) (ReplayFast.packedGroup 6 0x6c907d106c056106a2ee88d632b122a32994cce1a06da5323e64b7f47f8b7e3e66b433739a51770c3c677069ab314a9a90b4c0760b46b3f3739ef1acecb963206b374538f5143ac8a6acd90ea98248870c487fa2216b373bf87fe22162670c8a265acce492acbcc2a959626723da2652b2caca3f467b71dca7b5acac4b215e65af3bfa5ae3d264433bf86821fda441ac9e20681c850685047a31fb87a1ac8e3ee4806b1f3c488423e16b1b1a787d98a6c13e8a66aa7313aa63475a301a97c8a6a9867b7aa98ece2e1876953bc4de23184e1511c7e6a9753cf4f3944603b80e253b53cf4f3969191bcd0e2694a03280899927fc9fe36447632e6876210d632b15587060ff443703284360318bb57a7c8c64e65e8b110a46e0f549178ca8915794c0260058119793de4e7a283360ce9e9e1109ec5793de52793833e7e15e53794833e7ec84427e45e5379684427945e8b0cd833a7a24113009801604467839e0a7b614e850e79f4a0f2838d91ac5ccfe1b880660f56b1333b83d58facb168fa66ff237a6fdac3c8e690e685f2c1a85d0acc27e0ac6b0b00f80220666b0700a803607f6afb005aaf9ac0e83645f6aff0a1832d543ce825436afb051aa8dabdc14613969d3a41857e0fe5e1f787894e8775ae73ad8eba6b96217104a0dd863d23681ed226464a611101c3b2a748405787e18e837845211384428859e1e81eaaf301eaaef3448405abac1461356ae72ce8b2e0b4598f6638d6e6c86ae329d857dab7ce5e1ac6adb0618279a4dc72aa4d6ad73388d422798d71447ccea0e9897a44790a1a9fc0aa045801607f67bf9efaa7d97ccaca97c6ad339d8ee99f2c3223c78b6232487d16cbdb2e9f282f20db498f2f6898d36ecdba1386acf3fea751ab2c716a316ac7029859e10567bfab1a7be145851a7bc67bfab19ed614ba7bdab1c53214d851e7b16a7fab1aa7e7a0853a9ef6a7f149aa7dab1e05e7a5852281b6ac32d086e26ca6abf356a5d1aaecf063158ff23e06ab73af8749aaccdba1366aaf0a182c13aacb2e2cd8ea9aaaceba91867779dd877daa9cece3f4685f078a85e3028c122b58bae0d76aa33e8a3e62ae4d9b22c841283645bb3c78fc112ecd9a16e84b9aa7c0523388a56aa6c9e225e68770ab88167984dbf36f84dd00bc02e00e81f59dee77a1df634b3fca87521ec87a8d267c32f2a7c1052cc26052669f2efa69d9e1c31a9e1691f36fa91d050cbce050413b2cb813998bc04298b65132baa51199dcebe99d63472baa3458d8ea1e8d847cb01687c9aa5c0e26675bff3a09bfdaa4c8fa9696a8f15fa90615c6a7f14a9e89511d44603999b12d5cb56a9f6a8b9b0a8ce3e26a87130864a15f59bb25a89622a7544f51380e666e6a832ce8b361ad6a7f9458a9d402ce164026a7b3738a6197ecb3297e6a77142a111265c9962d76a730488d9244551c344791c1a9bc8fa8ff6a6b3b388da3f36a4ba9292399a0c64a9a06a67205a755a98cf0248c6a5f1fe9a21a96c2a22d3623f056a23da95cdf20628852a7d401f00780420b06a532d68b6a2f6a2ada93c9962da6a4b90287a9a91c08e0b46a4357e861e5756a3f3fc9a9948cceb648c693fa4f9655961ce669616a3b19284c218169e3192a9e1a8dc3be0ed8769a8cc64a09b623f09b827a06a8ae62ab48932f08e7e88f487b2248879a8bce928bf6a2b8f18b9686d6a270fb8571a88c44e9f46a1f0ef83ba1f16a1b3038fc5a85d07a9d54d8b3438d8927bc9b22ba89eda84e29292169fba7ea9965a06a0f0568345a82c60e02f8435918c2ea22ba461a81cd1a345a38da80c306920a485a7fc0820b169fb0dca9965ff69f70f7865e16169f332c8df9a19cdc225ba86545ccc3a45c69ef02a8049a7ace76611686f1fa97e18e0cbcaa1b510b442a381963cbca96369e70b782ea59169e31308571a77ca7a26769db2c48e01897cc0a89769d739da381a74ccaa012695720ea955a73cdce68069cb23e9399984cbc298469c754c83de54b69c3185827519ac5e219a69bf02f81f54e6c83a4e64b4725c8b4696469bb9908195263c98e475a6429c28099964caea964628b8a293d190ccc3a90c4ee335b8ee12a5c18a2a569b33a8a9b1a6dcc3a8e069b3217a20da6bdc6235b99c1a18cc522bfa86228f69ab2bf8c7da69cb1638069a3125a2c5264c99280b68fb04d8279431cb12a3e46e743186e58c1cb5e8c18b59a67d6b69649695952cb76952699b2b38bb5a65c37a0e09555a55c4c29a14b47a558b45a64c9722d1698f25c9bdd2d1cbc230d8b4523ccece23ca5a5a62cd1a2664e473918931a61ceba6af6983310a38131ecbde2c08c79a5fcdbe292697b44d89e9952d1929526867a198f45a52cc9e38f62ff2f5a2fda22e94aa229b51a5dc3de1e169730fc8575a5bc1fa18149bf25989bd97fcbd6990a3018d6c1667cc49bb2c089ba2f7a5fe8d6696b3b38fc1076cb0607651730a99171a59d0029d44d873418d85a58ca323bc68a7310a8a5a57ce763d2695b)) (q (ReplayFast.packedGroup 6 0x68e65339159a3e6918a323ad8efa2e0a5329b5946a94ba9a648e9a5235ea42da48d74a575837262a4aa72a9a6d6699689f0a8a69d9d7c9ee0348af19b9cebe22ca51168de6e668d6743460916aa6464cb367a94a95f49d79c289d58d1cfd632163338b2aabd03ecbbe25c8aea26c80f988fc39268860cb174aae968cc2ea68c60c30b991b582ad15a3b6a97933ac05a33a589f571837262745b382b9f5e16ca0f97b8c9728d15bab1048896827879a832545f104945d692e09282b879a82a5a431d7a7ed68ec38a51a5a376ea9739374cf12232832220d87d21f3a3b6270895a0a38dd168cc6820c587f69055a0710ba7ee3b2920167ec42e9fa842a32e801228a545f225a0c1415c03e011832e97e4b832e0a23e65b8fd69d4974a8cc8c568f0a4fa3218bba2b9945e6819a565769a320b982a203b83064158d7a9a79a422bf9ee2a809a49517cfd68cc8c5693ea23e7b88fd69d4945e69459f76a694670e29509517cfd68cc8c563218ae688f8b8293e974a65b946657099f692299fa6a6838a51754673f58c563218ae693ea23e65b946668ba48a57554673f58c5693e95d668b8fd68f08c56321a23e3ae8b222b98bba65b82e603b89f25199a9a9cf9a39519d96e2b99a362bf838a519648b03b82a227d63336979bb25d28fd68cc9aea698946a3f69a666ce837662a640f0aba4898cce23e7b89a5e2e0914e3ae8fd69d49a525d295d69329a61696d46e0e295d968dceba5759a460b980ee27c59ef9d697da3df4b838cc8fd6903974a6ec876e8cca43e697a23e65b8fd62e095e267b9a362f4829e35b80ee9d49a5a91c916e9224b836ec876e8cc9a5e88f8fd63ad8b81922cc3e9d74b8365b8c565758bd29d48c862b9a6e6679a48a68b9a5203b8b8239f8ee99b9c29e9b966f30dd93b18ccda5e9bc9a225759a623f69a666ce98aa9d08fd66baa7521dba23e65b9a520dc974203b973a0a983d28cca921a0fe3320c167430df94699bcda623f99a5d9b9c2a2678655f9d4a77993acf861c38f7988fcfd61ec9bb3688a4a65d25baf3869a016eac2a60a797451ece7520d346b31ec86ee1ac5ba30998a7a0674cf7178a6f125fc45635089e233d90aa0e9406b01a897d12fc27e12f5b9b01ea83d6e3c07e97753cb53e816e5014e53394815e05b93c95a9ca562d096a5403c7222754e6f2d0806a09f8e4e1b5900d394d3a6059954d1a1ceba39b86863945b8740d81756dfc5dea6f5a03680a69d6b6c0969d05a8f9598c2a9575997077a4a12bcc9b228ca23e89a4ab726c8af22ad58db28ca89d5f0ce763ada4e958fcc4a208a6e552ccc6237cab1d2d2c2a22d2514f58f97c252c82960a89ba2453829ea8b9ad952cd14e52c97c23159a8e6df8ffe8faa3ce9d48c866a69baa6e18bba6e88ae62c19b8e30f9b9a9a7897228c89b245a917693391528a4914a35b8aae27ba26a66581aa034815a199826d221c8a6221514f5f0963e0e39b7e6ea914e5f098da58f514f6eb914e6e897c258f9bb29c99be73f6a45d6a3d63e0e397c1680d16a454a591636db3a6f9514f45393373f5a75147fe3e647f5333077a4c2990a9cd453cc4e2f59bae52c963e5f093324cd9baa4539a026e3838e0dca752380a9a66df98da3fe8ae62c19b861989bb29c99b9a26c8efa28ca56a3869a8e6b881de237a3d20c68a2a0bca85aa73d1d609b4acb8f288fe3c78bb22b28365680cbd68ec94b1453cbd652c914e8ec9b8d453dbae5f09a022088c4a52c963ea73816e0e3a7523809b7e2b98b063fe9b9a6ec8a323beaa7a4538f4dad3c32230b6a5b30faa59263c2be2636a9b009819552cd7c258f838a52c69b73148afe2a469373ff8c859d2cc5e30b507741d8345465cefe2c88e76465922aa6d4db338c8fc9292cdb2292654b2298e1a3c08fa5941ca7a9d263a72b18e415c7cd26a4d57175c897365c588ba22c96e68cf971d33acceaaa6620b0c88f1e23f87d13f4cfe23ad8fa13bbc88e3868fe23ad8eed16de20a85085b6835436f24381f23f48c2230a8ae22eb836d629c0be17c8429628ceb631a96ea55aa8522f498a62c88c3e0a8a3e2625876e62682e695d8e663158ffe8e9a4fa62798a28cd923a48f8d7a41691862d289d20c163e339fa5753c3c84a3a48c5e3ff91ca80b8f7e3e08d1a29d8f0e37f63a720fa3a56ffdbfe70458c365498c12fbc3be0ee87d9202cefe39e880a1a08eba9528bee8f8a63e4868b76941654b3ae87a6905a54a43b69f365498c9630d8c2633595365499623a0994d654ce7a39f995175ec21a0849d79630ce76630688b3b38bb59a5e9ae7266297144a031763cc9ea7c5c5fa3aa515711c2266c4e2969a595096c3db127179c463a09b0d6a1dd8e0899e3d1cde88a7379b4e3a09cc916bc79e16b87366a14abf36b8abe292669739da6959b5ce1a691606f81ba6da9b5a0f981be04e81b84fa80e6b4b39d9236934a431ad1ca820674493124a3bd374cdd22558f7da32c8ce90e43270128326a32507f26c8af2) (ReplayFast.packedGroup 6 0x6b3878e4dd8022331804632e92aa7b293926ea8ffe7ab93860b18e364e582a23ad837280595d24bf8e1a4c9876e239914e2279ff17b2d2ee1e389622cc804600f8f2e6ab938680b8c4eab38e664e5a84a48d8eb60cb921a8daa54a8cd931a453838a665926d7abcc564155e8f0628df9415eb0e41553733f693714c0d36235b9301787d38639d939176be07aa755cf739d8edd6eac9620088046a06a02e3a482c16b3d3526b0d2ee0e392a94aec38e4ae5ab3850a18213ea2052abcaea28c89b29649ab22ab5ab739da18d4a6d29a4965ab317185aa16fa0916abc2a2ad25aa73f59a99415cf064155a97a06a6c280b52d773d89f14a6d29a0e292d53b7cf4a8d58edd6a4c60207f5a6fa0ea7815d3d74e814a03e13d9e8d696e29227b5a4f0b9a5be8cd52df0e392dd691cf1268d5a3f0399d8168dc32297e597b8cfa77962ae81a1c6a02d127c49eabc58a323781fd5d3d74e146850283f574f7b284ee7ab5743304a82557dcf1290d8f85565c83620c820554ccce62788069521e1ea7ff83427c6546f125aac9517e07a3d053172f7a3cd298cc6628c910229848e723988de52095fa0e297754c4d4860e297794c2cbbea0fa69d4c1d7665da89725dc528b05b81664fb522326c897228c89ee9238aad44bd12e56580e665e512f03880ea57d50133f6a691382cfda92f8e7694f48e72379ac64048e0a23788e62f4886e251a75244b4b8b3198b8944bdace2a99ab9404c8de23992226b34b8b2ba89b22c88c3625c90124608b8a450912e457a75d488d2223f58c6a38288d6237a85e9d49aea6a6928a6a49ab66b09aa66ab82e63af8b222f18c3626c89724048d7a2d2977d4a2cfd66a69aea9d4a85e31a8e0a23588de8f38c562ee8c862b9914e6b19ab26ae9aa26aa82e63af8b2226c8972404918235e912ea648eda27a522323288de6a58f0238288de21b92223e7923a6b28d7a8f38ffe2f78bd66a69aa26ae9aaaa279775488c8de6b14e0b23795f932cc7169ec84012a9cfda5f0479b2f2a3d91ced0daaad41cb072873a23799d51cec1ca1cc99d61afc1de93c9ae28f486561af8c1e0c78b9a2ec843632c8d56138860d1afc1de93c9ae21958606184831e48841cb1e6996e1cc858a4a299fa2a9930a6ce8412255a0b2254a01216281ca4c186be0d99f4e0c78596135a09d1afc4121628732078aaea8279baa166945e83686be32d8e09072c9521628b820c889c227381ca89c867e1ce90da48fa476699530b6ce88b26994aa765b928a1cc879a16299fa1048b82837889622c9b3a68789c20789a4e2a98e4283c528b65b886e23988ca4a293072e095c668782e646d90da48fa476273528b239886e65b84122e0930657882e654c9a6e1d290d247d92894c1c86e65b84122e08ebe8cd923e436874a0b995da65b8b828cd923e464928b9639a2d1e6d96e2e0928a0b993123ae97424c184121e6886e23988ca1d293169ad93091e6d7424c1996e0ee83b60ef8b8251b930a1e6945d51bd46e254aa1d1e6c79a2549ba95d0c3ba0ed81de2378656181479b1048896831a0a6837879a24da0d551bc03a0efa4f20c888ca8eea27225383b665b8b8293ca556232a4124c193161f7882e22c9e1d392c33e0ce9e6d382ccc239249cf698a92238289ce5d2a85e315946e5d08b965d3a34a3fc8f066ce8fc26a6a4ca9268f855d3e85e51b97422e69a2e315a4a66888ffe8f49a9a32199d62b99a166999a4668f8f0299d57438f3a4ad5bad242457a59151bd46292b49cf382a922698974a273a47a518e3ce2e6a3b54ecc8fea8a49cf68ba47a6ce8ffe8f395329d48bba69689ce0e28b8257195e22278f0248c8d6e51b49cf2e0946251c93b2542889e31a8f028cd82e62c88c3e48c923a491912a35e89ce2d255333af8eba69b4e0b382914d51bc34e65b4e0b6988e0a6998ff23c1a49290f98a9382da6238295325ba974e0e383720e29a22a52999651b56eb5d096ea54c8b8268d9a220dc98a168dd6ea0e395315d0d6ea54c99965d0a47a3ad8b828f3876e2f5945a57495095d0d5320e296eb88f95325ba99965d093ea0398b820e59a223ff876e9d49a360b29dae1dd81215bae23e5d095325ba83826888ffe9d4876e94c623f2729a2d574c29e30fa3e154cd5325749a2288f93b2665837a55a623f54ca23e574d5322e08ffe1dba75256f95da574a6d70aba6d5382ce0a575647b91e9a21382da62a5e891e38298aba7e98a9a5eda623829a221db9a626888ffe68ba75294ccc6a68da94a0b783725d3973a5d18eb694c694b2e098a262b4e0b6758b823829a223ff88d68cfa7521db9a360b29ff2229973e6849a1a677a6d730f8eb68f84e0b0e3974923cc8ee0c888f23c78e0a324ab1a21a653339f8141298d13e29864ef07ca4ed8e4cbc239da9858bbe2ee0e95a3b020a3920b15a2f5d2a4ae68b9a5e5d295d6a48a532a179a3994cdb3a6998bde8f39a623ad8b82a52a45e6948e022b9a5329b599d5a52cc128a39a399b5dae2)))) (q (q (q (ReplayFast.packedGroup 6 0x8319d361ac83cd1f0cb362cb87c11acc70e2538b8e1ac88691b1d79e0a89b3d1accf6a8f0448775483ce3078c1a2e09d562559a22121870e1be9d361f589ce1fa88125cf44872cba0f23a843cf2cb9d2e1b183ce754870e81e9d4a1478b827558f6a3a843cf74b83ce146851e73f9d4a1ac843e11784421169d4674a9cf20ed8d4e121a7e28358d061d7860d1acc6c62168c062e3a6621ac49272d09d0d216c6c21b8a0da74346b32cb89aa74f806233f86c62cd83d6422909241991ea24a8f2e393a0da2169d0e1e38b4212f9b0674c89261ac9d39393c6ee1c29d323ef9d0d24acb2e26a9d3e24a86ee1c29d327438e4e2d08e8524acb2e26a9d3e2cda0da7438b423a19b466c18e4e3db9d3275586b224a9d39493cb2e1b086e20b29d0d0f3dd2e2738cfe1b18b2e67886de0f386ee1c2845e110845a74c9d0e7519d2a73c8e4e019827e12183da1cc924d678ce8239e9a550f3ccfe2cb83ce42290661b799e21bb9d31678cb2e1b7870a7438f2e2e09d562548fbf12f878e21846df67a8e7667846c71b19d461179d361458b2e65b834e24b9a211b1dd361458b827558b362cb86c674a844265b84aa0d39cf268880562489d3a3ef9d4e168aa22428908e0f2a2361b786c23378ea67544fbf3ef900283ccf2e27346c774d85163078c1a120996e1169cf2121875e1d49d3a1f49d3224886c61e49a221db99dd341cb362cc8d0697b40632cb806e0189d3e26a9cfd83ac9ca27889e674fa9de75060e32d09d51087c09e08780f5836c082ab9607b3dda079245c5ea2528fbe24560d701c8b322ce8136a7b60c714c84fe75260b72e38c2d829c38203c609313c9ef17a5de968249ea21439ec5824c53a144a0f97a5ded6842850a85d5e7f79f851a14a84f68115e7f79f9e9613b9eb979fc4fa1479e7d81fe2ae5c7a38d81ecd163aa60573278ca238e602b83da22e1159e3507dc03200f81f5809c4b67ac60172efa4057ffdce27b6cfde7374cf734585811f0cd0a3a947bf1f087bd08bc05208b80f511dc47633d5ecf7b69ecd7fcc32297a5f7739da9916a4c1360938ac602f9a911d8cbb21d8511f3c7aa6d202cfe620242170178215016c05a4475f5304daaf97d3cbc2ab4538b30e938938ac06e38a503f310903d415e8ca4154e6f33e8e6d03ecc3603e4b4b2f18b497c6cbd6aa95a4325187b117fc5fe69044bf1b584bd1acc74e1ac5e8f093a505776cbc6a96406b33e80696eecfda94b5bafa1080fd636ddda03f414b305814951bc07a51b57c315ba78d054c152a5f4dbf0548dbd4e8e4b203f539723aa88d4e2cbc291253772f4a3dd4d9cfe68f7535f30da50d4d6cc4e97f534b3e68ab78f98ab5031c43a031a2c94d0d62e0a897a938acd0238a83a133dc0b233d533b88aa08e1189e314c9c08e1c483f94c7c0920b3491324488e62464b871808b854c0d6da0e298614bcd5120e29855265cc5a26552df4b792f2815845281f52f3112844286552df838a0b6117a0254b1cc2e2e983614b0c3ba005803e0518a294aec38a5ca52af56c838a5cc503f2bb98d940bd02e83a85aa7d4502f168859e7dd41c7084812e0298172071903e40b52a38bea33e8a9527b4538412673436f38c836d480cb12a1a4b573168b552a3ccc632a8a8d2d9cbc22c88c6626ca7412d8cc56321410f2e5920103fddb24c993424bfa33e4e392fe03f8b9a0c89f1a0438b626ce88ca2d992a24ab927a0e292f14a8d3964bb921e4e1529b39da66d2d9c96280b9ff27b24b6304392a24a6410f4a893764e392fe03f8bb2043a4f29c08b6280a935293c80220118b660b1a77a00c8cba10ea9461de92ba4c092c24b392c6104a0e54aee94620b877a4c0a0060cea1f54a8d38e4bf83227c6931e24789621df98aa4ae92a24e4921e4bb52a34b792a14c7c91e4bf80fe2ec83227c68cc632e88fe3c7a5a60d98e3e6eb85fa9f29e8e1f64fd33f6935d03fd2fe8f292fe0c89f1a4e3a8822ee8bd603fa3b6890935a4d2935e21b8aa503fd38e4bfa8822f58bde2ee83227c69376a1ea24221b8fd221b891e4ae8fe6008804600f80325f092a20e380fd3f4cc664ab938a4ce931e6ee93664e88b220b98e1a26c918648f8fd12d7ceba0b991811cae38e1ca8b5d691e7be65b4b678ed8b9a8cf88ca25880466919eca20b9f4e20b89622d9a38e1bda4357fcc82e25880467d3df4e1c68b5d7d3e2fa90d5ecb258802201182c2a538b65691cc5e69152f7386888e3e852bb4d792ba4bd5e8f1bb8869450d1422d851af95591432eca3c93bcce763f98eb681e91ad0cce59245591423118a3231989726808ef20cc8a5d2a3ca8e7a39ec97c6c96a2cc8c56a0a5baf13088fa3c7896a3338b320118c2ea559bad7b2c96225a8b123148a917abcb427f75b370c89b356ebc6b61f653274e39ace4dd93264bb92aa6eb93923f693966ce83724bf5baf4aa92ee3f5878e6ea8c567ab93864e582a20dc92fe8f38c8693e8b9a4d8838a49b8b128f4936a6eb93194c9d2ee) (ReplayFast.packedGroup 6 0x12880060f686c21b486da3aa9d3274d88421ae4007000807e425909a40d91a600183b60469d29001c0020018129027c0567518cee0009d2e11783ca426809e4699d2a987847e11140d7094824601ac5721ac8579002c0023018b8e002806a0958c7d01ac00a01884ea01980567518cee1b883da425912240d800274280d674b812e74f806a2769d42098821673f412f00080623078c162cc8b3a01f809e74a83b602ca85a05540d7002820e01884ea01980567518cee1b883da4259036000825e73f812e9f5400b01884ea01980567518cee1b883da42691a6422a2b6000800a74f80d674a809e128821d05cc172105412b000806213a8b322ce80aa835804a73f812a05d409f0159d46350844a000807e42691a6422a2b601883c22cb9d2eab19d0a08b809e269422f32b8d1a8358579087c0567518d42112811a74280a6ab1841674b817316285c28b89d39046c00201f805675180aa046809f272809d035c00201f80b211f811a28183cd027ccee1128d4235c400b01884ea01980567518cee1b883da4259122424904a422a2b600083c22cd8b2e2ce8b42260806a54289ca048843e128847e74b9d2a350aac6742a55a01c9cfe05882b6002827e1d59d321cc86b61bb857101bc70e1f04057015800212a8c062e381222848c7d015c0022cb8a0a74f8d0201b806213a83c208380d673f80f2743805674d85721b6825209a83da7429d42425812e2949b85015c3c2018800203c9d0e2cb8a0a74f8d0201b84aa0279d4209a8a1209580563639d2e74286b23538d4a7549d2a75386e27a2409f00080d603c9d0e73f8b2e2829d3e0cd8c163018ae62948a9202798221c3a0e103ccb2e2ce80760b140d70008c062e3826231f409f0008b2e2829d3e1f0aac2754405709a826215e4007835823673f400373c80560f0822e74b845a0f290964269026469823e0279d4633b8006087800274284ae0359a929879d4d035c06213a83c273f857a97983aa753400701883c25cf841a15e400373c822e74b823e015845a0f29096409903601884ea0f08c062e3821e74280d603c9cfe15c822a99880f600099aa001838e05c40f3093823a51040d708b9d2e73c845a01583ca42590260879d0a027823e2e78b8e2c58b0a2889e8e0159d2e11683ca425902640d806213a83c22cb9cfe15e822a9af80f6000950a74380060a88171027dd2e02780d67539d2e08e83a1035c45a01583ca42590260879d0a0359d2a028823a03d40d71208b85027dd2e03c809e02880d67429d2a0e88482111cb8675340f32729d2e08e9d2e015845a0f2909640980f20e89d4e3528d8601883c215d857a0c08fbe74343a3015845a0f2908e42d908a8ad806213a82e274a8482353863a16285aa8b09d090b8c5a2a88423f015845a0f2909a4699096459902640d908a8ad806213a9cee3058b1e2cb8c06750823e0b89d460e889ca2779d3e343a46e266808a2938a9a73f8d8605d8d323538d4a0019d2a75385a210543a308f805611683ca42390b6425902601884ea08780f674280a274a8482353a2c216286390b8c23e116805633b89e60878d7235d8af603d80022be8d3634f8d3a2f48a320b891864568ab908bdcf2015806224a83a210f84a611c83ca7519d2a425909a0288d4240991a61119d42279aad608b9d4a1589cfd111c0560f2909a46990964098cee01883c22cb8b3a1118d72278973e74f9cfe160822603c8302743870a4c744471589cfe106822603d441b2cb89ca2789d3e29da9890e8dcf23078ba60e8867610684621119d4674a847a1769d0a0d79d3a0868352508441b0158c1e2e983ca42290968ad90261069d0a0d7809e0869416829943d0f2c06213aa2360f28cfe33b86c275487c2751441b16285ee1779d4e9f49d290e8d24e73f820e73c8c1e2e983ce0968b162c4835e742809e04b83a21188d9275143a3015806213a8b2e106909688d83a2337899a74f441b40d902605c80f20dc838e61e43cf3018b8e31f40632e78b8e0f38d06018843e1069cf211884467519d2a3648d4e19e8b163628a19106c06210f8d060f3867a0f5cc062e3826a31f40630f383d601580660189cf274384a20b4996e8319d350f5cd0612183ce2cb83d647a9d46106867a19c84a211c858a73c9d2a0e990a2423ab121b0885a7119cfd106da5608383ce3418e4e47a9d4619a848633f8ba6688996e88d84a211c86524259cf274a99d640980a210680f61cc88822799d3a750825a2459d0a1719d4d695c3ce4939cfe0f58b8e14d9d4a8ec820547acc061298d928a386790f5ce4e34183ce3cb89ce47a9cfe493867a1289cf212983d6751524f3018b8e0998c7d0f5cd061218cfe0f3867a19c8472493858a74aa2ee0f5573f2cba0e947ac53614b9d4a3db9d350b4cb2e2ce870a0b4466b3508d3674a9d4e11c86693efc70a8364e4f3018b8e320405b2788059341c3ce24acc062e3895632044871219d522cb8c062e38c823d99c5d1acc70e81e44877548486)) (q (ReplayFast.packedGroup 6 0xb885a21138635019dd3673f800274780521c49d0e0d0800a74b85221198302a7140630029d2e0009d1e65b84661139d4674a8d12353876e9788401015c00a74b9d3673f85220148002747805600483ee01e83ea65b9a2273c846611389227519d2a74e875e9fe40572cb8b3a0b19d3673f9d0e0d08c1e30180520009d1e3068c162cb86f21c59d321f59d520159d3e960904e0188a061258a9a8a78df25ffa86e61640632cb80027479d367438c1e73f834201486f274c8c1a1f58716754805674fa582293805e0029d2e14886c273c822a05e903241183020ac40572d08e6e5f787ea5fe40533078c1a2cd8b3a01487d21f5874e1ad405374d800a74b8b362ce86ba74c805274e89221e480560189cf20009d1e021800a74b8b2e0299d4601f84665cf999e0d39bbd015cb3a0009d1e2cbaa4673f9d362cd8b3a1ae9d320149d3a1e49d0e0d086ca5e240532cd8b3a1ae9d3274d800a74b800274780661cc806a73f85221d79d2a014807a0239cf2743844e0d086ca5ce83e25c6405373f800a74b8002747a9d202984967519cf208a8052015406b74c806273c8002747a5c275280861cc800a74b80a61d79d4674a8466338973e0288d4242a8755019cb362ce86ba74c9d360009d1e2cb806a2cd8b3a1ae9d320199cfe0188002747808602780a7126aaed027dcf20009d1e751973e6c8807f2cb8b9e2e38a222898a7a960406374d8002747a5c20189d4a74d80027478c1a2cb8c06125946e001a2b27548f8a7439d3e3cf8b426d140630009d1e1258061019c00a0009d1e056806673c807a125a9d1019c15a2cd8b3a1ae9d3274d800a0009d1e0199d2a01f846e027808eaa39325027c002747846e0029d2e74d85220569d0e0d0973a5c6aa8e11980129fe9d4501fc002747846e018406774d815a2cd8b3a1ae9d320009d1e2cb806601ac6ce8459d51019c00a74b844e0349d360009d1e2cb8b9e2e3806601a834e01fa5824139216ab88a2501fdd460029d2e0348b9e2e39d3e28889e224b9afd01add4603480027478b9e2e3a2b274f8a222789985019c0027478b2e344806612687c2a4e9d3e66289267544067002800274783b22cd8b322cba58241392168ac89b6378857d015c00a74b844e02880027478b2e1d590a640980f627289e24139d3d002c002747848a0009d1e01585563078c1a2cd8b3a00286f21ae86b61d387d1002c00274780561579d4a1559d361569cfe0029cf23068c162cb8c0674c80661c487167439d523e283423cf8e6e74fa58241382262a68b0e50340670009d1e015855674d9d320188c1a30787d61579d4a1569cfe3058c068ac9d3e2a78a566bb80661e49b022509d39019cc06305a2b22a787e65e440630009d1e1b286ce743971e75440570009d1e01591d2000848a74740570009d1e754805612280024c99d1d015c0027478c1e3068b2e743848a8a79d3e2d080567518d12a0284928ca9cfe1bc9d3674c87d60d08e6e5f787fe5d140577438002747848a8a79d3e2d08b9e2e3800a3598a2273c9d3e2788b2e0c09691002c002747807a1238c1e3068b2e301aaca7548006743800a6e6a7368a78d1e1c186f274f9d4a3e29d3674c87d62d08f3e39b9c021fe9a61002c0027478006743807a123aaca7548c1a3058b2e301855a155855e73f9d367528f8a3cf83426138b4274fa5824138a062a6400701e8b2e2ce87120b340030019d0e03c8001001c0567518cee00080620f08c1e2cc8b3a2e980660029d520019d0a0d7809e74b806a117822201c83ca422909a8ad91a601f9d2a0ed847e02c804aa169e5250589ca0d4a61e74e85fe753409f00083d63078ba6001835e742800a75480020188c1a2ce8ba20279d2a029858a17686469db9d3a0d480d68be87da21e9911035dd3a0008476753800a75480660159d4633b806213a8c1e30687321d49d321f6827e1b483da422906646886921a587923259d36387870e7558f6a21740a702c84a22cd8b2e10ca7de19d8c9e821409f00084a20019d0a0198056751844a35080a60f2908a8ad817101fcd42ab1400701f800a754800201883c22cd8b2e00184a2027870e1ac857a3a98cae835409f15c85762a0a745001c0060f08062000800a75480d6a3c40070019d3e0f08062000800a75480d63078c1a005807273f8336046809e2959d4a1ac9d3615c86da128971a17986fa74e87da74c87925c8409f01983c201880020029d52035801604683ca425903601c9cfe0cd84ea02789ca05e823274b84a2048411b0159d460008c1e2e9843e117844a74b9d2a1779b7e9f7875e0d8409f0019d3e0f08062000800a75480d601980567518cee13a8b3a25e8e2a448845e112909674b9d2a0f69b7e1b086d24a89d3101fc00674f800a754805675180023058b9e3018b8e7508a16276807e01c9cfe2a48336294980d01fc3c20188002035a559001c3c201880020029d5203580660159d4633b84ea2cd8b2e2ce807e9658d222728a068b39d42293809e) (ReplayFast.packedGroup 6 0x2008f163c78ffa85082b212d828a08b98b101bc8022e083ea0dc98963fea75201b43eb2e095ba55a88a23fea1dd0f6c0a608acf0608a43d72f5a6a90f3c0a625587b10ace1de0aca1bd0f2e77a0eaeace02943a7056ab290e8eace0b24343004a5510b8ce829ce42d30dc83764ee42b31e7a1410a0c38a506423f0e2942504bc8020c4868222687a61b990ed029c21e0298c2a04b96120dc98be05ee5669dd412f3c18f1e087811a08d88020298f1630a8c0e0b4828208f82b23999b0e8a3812e80ba7523808bd6a7680922688faa2c181790b4c21e046823620080a63c58f063c78c0e0a2812d08fcf063c7821e046823620080a63c58c0e0a0823e04b8fb20b3e7520b242831cc877d08fc21e046823620080a63c58f063c78c2a30382b204b82ca08fa75104bc07e04b827f0ab829e59f423f0ad82ca0a58f063c7885e087811a08d88020298f163c68c0e3f5806a056827e2f5a3b28a3823e0a084e636e864a161aa0637d42b7005a5290acc2b295996360e294ad0acd3c60e2837655f428384fa03a3a78d160a0427f12c827e1e7a1da3a7a892345a0660a0c582a0e9a2109fe1ba3a7a8927a18cf6688423fa24a92d08dcf1e0299bce3c7821e6cea7a908bc29e7f9421f087955508aeace3a8421f5e7821e6ce822a087811a6159706303a68e39e8ffa8a3a73e6a6834e61198266049836a1f80f908aeace087c0a61dfab2ea7e96f905cc2a65fe411b05c8f0608780a6601877608a811a3fea7525cc98626068d6e55782ca3a8984e0a98e7e364a00908ac1723c180a66018c0e3fea4f9087c1723c180a60879805071cd0e342a38d05cc1c605c8ffaa9a821fab3a779071c21607180a63c1837264642176ce8c2a959877d071c17204680a63c1968a0719b3a56341c73c18f1e59a87f23bd8ffaa9a96464a796d905cc1720298f065a28c0e3bd8f063838fae05c9b3a5638376321a75293e93da2b98b122c196c65a796ae0cc96b905cc0a63c18f1e05c9bd66ce837263f41733eba75205c417b3278c1a303a6aa8e3802a0a0898a97441733eb8c0e05ca3ea0b2811a1fc829e0298f063c78c823a8812e745a55e1dd837205dcd926548d9680241730b2811a1fc829e3eb80a63c18f1e3038c8204b9d16055c38a0dc942904bcea2217812b6c39fe1046cf066d440f72c1a33103cc0b2035c37a02740a730a90be95980a602ce9965c140a70de8c2a42fa566027c38e561407f2f5a30501bd9e2883406b312831241d9235019c2ca973405f01783520cd81c5018d98222d986d015dc5a7158fda71440533438a01013ca06946400b3f89ed9001ce7661540030009d1e001804e0028706127400b0009d1e013807a001800a74b8c162cd8b2e2ce8c06751805274f805673f946e75482d21c18496743a9062d09d4a2a78a5666f9b2a11486d674a9d321d486b5015c0560009d1e013a9a200140570009d1e1c18005014c002747800634a80521598a85014cb2e0009d1e413804e281a5820018c163018a9a15a8706485404f0009d1e001870673c800a74b8c162cb8c060148d1201b849a0299d528b1a3be8aca93a0139cfe13a856a74f8a9e743822a7528a562d096a62609b2a449829e40e8179014c00274780061c19cf20029d2e75184660149cfe08a805613a856a7528ce20189d3e278aa9e295912247391c63238d71018c0027478c162cb8b3a301a58241380962a682ce2c39d0e4f4949a0a99509015dd46014800274780061c19cf22e78b8e4859d3e28889e201886b2a339d520159d0d018dd3e73f800a74b8c163019d4a2a7852a689405773c800274780061c1921674f89e20029d2e1198b2e2d0953266c9a2a446834e11ba2b67089d2a18783a5014c00a74b9cf2119800274780061c18086159973e8b1a0da102900e485846e7438cde7549d3e74a953235091c235c40070009d1e0148712001805274d80027478c1e3068b2e7438056018880e1fa86f21c587d67548f3e752856e26a9a122d09d3d018c0560189d0e001805274d800a74b80027478c1e3068b2e01983de68885261ff9d4a26a9d3e1bc87161f59d522d09bc9019c0560009d1e001808674d97c27528f3eab29d51015c00a74b9d3624b800274780520029d2e74d806675285263018c1a1c58f8a69883de75486f274c805674340670189d0e001805274d80027478c1e3068b2e15b97c226a9d3e1bc8716125849a74c87d67549cf2751807e39b8b4227894466f64063743891e0149d360009d1e2cb86f21c5834e74c9d52015c33a0029d2e74d80060009d1e5f09d4a1498f3e33c80521b08b2e39b882a74f90fa96090162938dd5001c05274d80027478c1e3068c162cb8c0673f8056018806600186f21c59d0e74c87d6754834201a9d3e960904e281a29e2a68df2615a9ea616406b2cb8b4239b97de3cd8792755894674e40670158b2e0d340630158b2e0d39cf20009d1e014800a74b9d3673f852201580620fc857e08a891e0199d468bca2d67539d2a))) (q (q (ReplayFast.packedGroup 6 0x739a7523f5a33e93c9b364539aca06a8e1a22caaa126deace3808b062b9a7523f5a9daa14a9a627589b661649d7a1496d1272ccae334821d26ddce671f9c9e72e8eb63c0916226c8a32453a56a3869aca665843b0dc9959007c01e2c489b5007c43a1fd8f2e1e386c2a1780fe272801e0b281262f58c4e9d4914e1a08946255a0124cca4c286b83d69c2a642225a8f6a36a7be8fd99d9272c43a1e386c2272aade8bfa779272c43a1fd914e1b086827f2a77a0c09f1a77f443b27589da70389ca1b0a85e03fa33e93c9ade6cd88ca8ed9462074825a0958b9a27d8c4e98b83d6930a5b6892a70a10e911612b99d127de33e1b0a779276c6c2380997a70349d71b09c828a3a9a6304a37e9de49b71b08e029de49ab0ee83be23187c5268e81a29e91c91abc6b61abaa82398ab4d1b7e6d215c996d09fd9e21b7417309f817255145137989fde1449fa1266de1681c846287f498b09d807209c49833c4a3a21f5cc121f5497b3958ed124ee7ea9f7826d24bc77a100492b5f0877a97049270048026068492377c84fe77849177ec84ee7e848db84e85aa7d5487b21ea1421489ec121ec4f613c9efd216c96625a8ad203f484381b884221684f2149a045216e05e143a031210e06e9b68532712449b126a80920ac6a242747c304fa30e1eccdba3e147a704f84e103ed7b65ec97ba03e97bd1e7c836a0b475704f94ed1d3cc36805473fa4f96511b9e8d2aac8f851b8c8ba5d546db3198a320c48f0244046d7319a9611b4e6c61b49efa13da13d1b4c52213c9ebd1b3de961b386d213da0911b4c6ce84d85227ae46cf149852a13e9ea91b2c03600681a1176c5da7e0459f167a0991aecb2e9d246b30aba47289baa65090c84a09096211a4c84a5e746370ab8c3eac0a471169c2ae0a7965d159c1ea28a4243090884a159424324dab0e212894e1698c563ffa3ce2f5a4fa9b88c862ee82ca07781f22b9932204882425ea97a254e979a5e393f25e5971a3ad8b2203b8d6e18b89f20bf9d9d090cc563ff9322212a3ce3218ae6169a6e207c81de06aa4fa090a61a3ff8c5693e93220488c862128bd60b2838a50d950a5248d6e0a880ee2839da5090d62658593ba587959a057862e03aa46a4108241169c94e18d8836213884aac396223158ffe8f38bd69b88c862e682caaba93220d88c2a906869212d85a65ea9b4a66482a21869f991a4cc563ff8c862b9a4fa6a0997219d9a7a69c80ee35b89f669d86221a445a712d88a680fa0fe5d385a6093ab451a5c38a52946935d5838a51d467769e97560a895e50f3de7e0f3466b0c4863b3c084b6229aa4a982463720d884a6bc46233ff9a99180cc5e2da45ff0ab829e5b245e7275a38d0f3c3ce17985368a545e77a085067a845df0a8960d176c56a13e9f89171c0360068191169c51e13ba14d164cd26360456f1419fbd15adfaa7e6851e7df45679c5979d157d74a6949a16699914e2278e09156c2b6aaba6f9155ce2e3b2aa9112ac372623410f043a3c1128cafe321449f22c914d123da8e2e18369122e0563548e4281589b9121cefaa118f9d120c7c64e787d111fd2ae514447b61c959a0dc971911dc31296b447301ba8ed11bc46e11c956511bc46e11c93ad11bc37e11b406361d806265d447311c837e0dc93e511cd4160e296e511bc37654b444f196866256a92ba512444b515838a5cd44471b09322048441b4008c85105cbea80743eb3148c850f6cf1e1f643cf79fa05e84285027b543cb30e8efa3f78eb60eace7692da6110e8c93a90e432b1378dbe136832a30b42e39f6a8ca136428b39f92da9078b5108dcba297c422b1888931087e02e478a2fd05ec8fe7fc414705181fd05dc5021429d25029cc622a6407f65583725b3406f02983a201b80a66ce821e3c58f06303807e046d9425af406f029817a01b821e04682362008b3e0b281763b3a77905dcf062cf8ea20ab8e826ce8ffa2388c4a3038fce320a4fa2e68bba9de834e9ba817619f82e2180876904bcf163c6a386988406f0ea82ca05e80a608d821e046806e08a837204b963a6d696c104bd14e0ab8e823bd812d08ac3722368f063a895fa5af88a21cf406f029806e6ce958501bc0a60f288da0ea82ca05e806e0878f1a3c18f1e0a79b3a6548ea27fb9fc262d85a61649f3aabd9fad05ec22a30a817908ae71e08742170a0957101bc0a625380a6250821602983ce01b86620a2855e0fa80a6087811a08d880230383da029821e04682362008c0e93eaace08a81220b2950e4f39e124829dbd0facffa029428b029806e19883ce085828a3fe80a6087811a08d880230383db93e8c861e0aa6a99e998e364a4268739f6a0d498c50a2c0a601b86620f389560f680a6087811a08d8802303a4faab381220b2950e4f3822f7849e163cc9e0901bc3ce08580a6087811a08d83da01b822e5618f1e3c684da20095fa12d88a284a422f3c78f1a136821e0dc80a6087811a08d822e3f598c60a78f06303a4fa9d482ca05d422f) (ReplayFast.packedGroup 6 0x72c012aa6411b27296be1ee855e04681ca3f583226b89b3a636a85e232a2422eba33e5189c96733937e7349aba4539cca3bea4c222c8bd218f92320428d669c841cb0c89ae26cea85e3908a0a232a2422e6a33e6cd94627258c8a096824e9048832565834e072816e2849f29282dcd22829cb1289cb023224a1b38ca8b1284eb42733455f6fe8a12046855e3ff8c5693e9c765af94661ee9c966cea85e72c8a32319a3ce2e6a3d239083120248ffe3118a1a7348f02282a592455915e46392422de9d06952824e2754a1b1ee9c966cea85e72c8ffe05b8b822138662256886e23988d67348f02944a6e63ad9ba5284c55e0469bfa28496bd285c8de07ca6e1284c3121ee9c9631194668f38b9a6cea85e8f48e4272c80922b98ffe3198a327348f022829d6e463915648e8b7d282ce1a6ae49b732f8cca38f455f04689b615796bd18fd14e72c9c769b99ab9157c11a2829cce28494666cea85e6fe820e3be8c6a1ee9c96311891e0c488024de9382732914e9c99cb294ea64a0b9a336993889e28c9b3e339923a48f8e6a902a35646390da1eaa8a63d3874a1578dc63508662211900675690ba163863d284db3a7344a0b0469b3a1ee9c96235a4220e2950aa1799968a39cce7349bfa3be9cca72c9aba71d8eb6281c8a694441cb07299fd27dcc2230987cd27ac06e8c747bb5af98461ee8fd667d49d7239a6e126ddb3a26d9ccd06de54a38681b62ad40a728b80a526ddcca3f69cd11eed84626d87ba652a3b62e6a3b2272d50a0e296bd26dd8460dc96bd1eec7ba6fe493f254a0191eec7ba73298465afa8e60dc994a24f89b63ff9cce20094667348f029159c768eca85e2e69cb28f489b26ae8e422298e1a759a1d695b88d6453493f73298465af87ba734837265283123ad87de272893e3ff9cce94e9b3e2119a5218e9aba1d89465272d84626dd9f65af47bb6ce8ffa6a6a6ad1d8c1de48044731db84710e9cdc20e946df80481ea0da46133af8639156c8de256447b222888e6a24437367857910ccae203f43cf3368deea5c418f063aa250ebc69e3c7a7b50beca7a16142373c780b70c888fe95582368964093315a935007e9a62f58c4ea7689b6007897a275401f9d48956007402b00a809281a853a7a4409314c85367bb402b7c7a08214ba1f1007e9a631389b6364801e3808b069d4aacea76a8522f58b2e00a8092004801a475a64209b83ae25480b60b082069ef99e61d8876e356a92607782f90b0c5860b085710ebcc4e2f58092475a642a6989b6364a9daa14a752445895202dc6de02d85860b0ea06a4040b70819a45024c02aa69a9daa14a302024871a3344093024a9a6a76a30200a801e1c6a77502bc1521ef4093a69a9da8c0802a313aace6368e022c1a8522cb80ae02480b6a3d83ad02de9a6a76a3021c68029024e9a6a76a30200a89b63a58092954811d024ce022c1aace327802a3a5a9a626d8d920078bd62cb876211e402b00a876e02440af235a4c1024e2fe00a82ba2f580ae3808b06ab38c4ea76a9a60878c9e3288e3632b8ca68e3809226d8d92636a8529d48b2e3b48436445914e67099d267399c666d8efa9b9997e0738946184402b007a77602b8bd6313a9daa69821ea818ca63288c9e8e3a2fe02489b6364801e3808b06ab3a8522cb82c2aab855a00aa37e3ca80b620ca68210c911611e40b7679a3969ef87ba0f340af3808b06ab38c4ea76a9a60878c9e2f58ca68e3a2fe02489b602b811e02da28600a8ed21dba6a926dc01e4c8497b8ab87290ebce5a156401f26daace0eb9ce239e8e022c19cbea699c822b9a7523f589525b587666748776007995e0dc985d1d9cbca35b8ee203baa1248143af313a9a60eb9c7a5b3a9da7268e022c19cb626d8efaa1486c2272aace636a7522f59856207807e1d9866625187764cc914e9b99ac51d9cc4ea7683aea699c7a3808b0672da8521b089caab398da9d48bd667280ee1a1895625193329308e426b191d63869e0d1a1c9529d443af26da9a63808b0627a89b6a6983ae2f289790ebc9b6a6983ae26ca3da60443afa698bd6313a9da9d48fd6380aace636a8521b089ca26d876627d8a3231086663ad8e7a3be8c6a2b9891e083a56a3848e1a38590128f68d7e21b91f647e90d28daa3563d08dca1dd914e900868628182e62d783ae2c9919e4218399281d5fa4cc95851d9c9b6a69a9da1d989f77188bca8f698251d9e9a63808b0626d876627adc6a2f2a3da60d476726da9a61d9897b604a53a5a5476728189b6310a9a62f5a752380a9da3138b06ab3a8521b089d63ad8e7a3be89f62b98fd62cb8bca26ca49e35ba01e4818ede386a292206a48627a80d225ba02e96d87621958662675476344587628cc876625e4a07a6989b666d8bca8f69729280d9660dc986527dcc4e2f5a24a071821d26de85226d9cdd275e70a81fa8c6a9449b7a14aace26d9c0a7398eb6275995a61689db0dc96d1275e9daa149c9e3808b0672e8a32a699c7e26caace)) (q (ReplayFast.packedGroup 6 0x1928991052cc5e0de814a201838e23b83920cc93d266595850ccd3d2561a4f226f414b2018392308814a0d9838e1f684765618ece204838e23b8fe639d8c3e2f082f6242a85ea8d80fe959ab326a3a4e69308c1e3098e0e8a38ace2ed8c761dc96625aa96b65a58aea0cc47730618a92a198a9911dcece204838e23b8fe639d93ba4ea93b64f082f6242887611d867e1da877212343670e389be23b414b30888060e383921c088120e388ee3f98e762f08ae25618f1e39d8bc224788fe0c8a85e2958bee03f914246ba3ca0d9a012930814a0bc92c631c914e2848616a90a85a09e81061e14a133f98a1222095f92b8d3be4ed88828a28a112b0daea7204a13406a4b926fd6624538eba35247db0de87da23b80c23f88eb604c8a09201c0c228247db26f87da0e3958623b80c22828bc230f82ae39f88069ba86c25b5a4da34247db03086c21f6a77926fc8ee0308a0a0ab8e7e20186c20b2891e3a89fe21df885e1f6c38e1c0e33e561413330f82ae8f840c30e38ae24a98702030aa2e0af82963138bd63a4a38e6ea88ee94096d63f88eb62be820ea17a28ea7696b697796965aaa4c22ba89b228ca58a311886e26f966257e87e60c48f02916999695a923a48f924a453906e902919244483461eaa58e04c89311c0c38e31387028a38af91c0c38e2b896221c080c22f58afa380a3c22b98fd61f688ee3ada85e5aa96965ad89b226f95fa93c999632d966126fd2f638691fd1f6c0c22f5a3c65b547030e4a9da1f6431f936877d07fcbd6313a38e087a2ae34384ad07bc0e603a95a1035cece2f58c4e2cb82f62b38bb5030e996027a7520358bd63138b2e24782f603090022b3a889030c0d60bda75238081ee2f58c4e2cb891e400a5662428ece6a38a120c7831a0daaa362ed8ac22c680c226f81fe26387021e247071c183f9352cc3a3564c172268d492afcc162af4d73630a9f1359cef223b46bf23786bd350cc3a3504aa72f08aa52c9cf1e2c9410f3fc810d1bfc6fea374b4b30f8b4932cc11a5fe425b17b825a9094af32ba8af11c1c70632c4d5b3f99dad353cc3a8e44d4b3bf9a312afcc0a2af4b5f2f48b5d1afd9961af4d433f9a9d534fc3b667e480b2f1917116ac2a68f840d716a80d51bbc87220245ab0e396d2247a752334900207b90be453838e2048e022c180fea69a9da9d48fd62b98bd623b891e59892a60c485aa34a878516ad6965ad966221c96aa57e90f25758d3e443915a24ca99e16a86ed34fd6962f28c4e2f5897a464a58e92e95aa399865e8bf91f2328aa061c2a3f5342d14e59886825884cd30e487db0e393d10a4dfda0cd9eed07bc0d69d48c4e2cb891e07b8aca40041ef9d48e022f5a9aa2c490020a48f1e0c8a33e07ba3ca23f836688e82f205187d9271cc4e2f5858615d813ea6e41ef3138b2e2b2a33e07b49934e6883a13086a2334860d23de5b6a4a89c50f6d2166a542930eb88fe0c88f1e3138b2e0a4a44e07b8d090aed66658991625b7412f243812d0a4cc4e2cb83223c78c2e2908a4623f8bee68d8bd624191da012a452030a2869e48e9626441ef23d83223138f1e68d8bee23d83223138bd62cb8f1e0f68c2e2418a4647681ee0ae8291348ce1a5ba92f52b2c3222b242931a882910f6e23a3c788fa0f6a3161f349070af89951c0c41e2418ece1da87729b78e5e1c0a3052b3c90a0bda28e6a38ace0da46ef28c8d210e9c7aa0e98f4d12fe16a82c870e1c186ee1c28412862a0528599fb612fa312ac54d3b259896a10c4d3729da20504bc12e8ff4d339d4950934ac1de24386520d98c124cc4477312847523cc4c223c4d232baa51d342eb0689349c7271a285341cb2ea8190ad340cad603f4cff3688df933dcbbe2ba92212dfc2ae2df4cf320e8cd133bddce25ca1e9338cc669664cdb0c3831263e4cd307581cea1683eea784cc3130883a0fb857519dcb3e19d4cbf0ab82a25884cb7458914d325d8ea25c98ed323e25e31e4a3f2bf8a3d317c38e5b44c230e396d5306c2ae4d04c071b592392a5cb122a54903240a379222c88e22295e92fae69a2d34bb337ba2f52e9c9726494ba33188f0680d8f863e08ddaa56ab2123cea0aa2d469f26c8aea93343af2428ece0bdaa361a783aea7288f123bc38e5b343af0bd83ae23b425309489c12e7c4de00584012dfc2a258946770ab86752dec90e0dba01203f85650dbc90e0db81f22ec83692d4cb962e6a3992cdc87a8604b337d7a17a83e4b2723f83221f64b1f15da95215f4ab732d8ab5182ce3203fa38512cc4b21824b0f38882012bec3924f44af756383764f64ae30de95850ccd6b65a596d25aa8efe0cc4abb25c9ee92adccc238f41d3303ab39033c1d203340b70c88f123158ff223fa1b602da25a2e58ba23b2a7628ae4a873fc8c85295e3ca2e6a3b1294c11a7104a1324282f63b38b0a9599a8e0da8c1e30a8ace9248c762ed4a0b0469c420e396bd272e8fa09d47bb8cea28118fc8e236c411b0469845157cc22309a669) (ReplayFast.packedGroup 5 0x804a4220bd86462f5a62e0f586de96da2a6990a70a99885720b0858617c8bb23b1876908ac09e5a2809e59396125a1822a48a917a91c8701107c2ba1dc86468cf8832563959256295723ad8efa23a84c21f186aa1e38732162809e2048e7a22f87e643f921a2a8a36a3e68e0e12ea8b684f841e9ca8b1d0aec6ae22286460ae47473a08e7e73a42bb0ae880512ccc068cd42bb0ae84b21eb8c4a3be87460468bc2a57a352486960a991960d1ebd66a591916258a4747237a01231383d639987e6486a36a453a336583916259844b3237a0125b8964a59b962e5b78c4a0c48efe1a0a68a04c822a98f811a4868b762f28c4e0f590d243987465a8a5b6a3d87ae103a87238d84b1222c6ae027a9666c39002a6c47e7312a3251abc4c21f9855e23188329a187c61ab95765648ebe55c958a88e813204646af6b786ad1f9c09e5a396363af96125a181321c0e96659f44bf12f8702027888a5849572579960e58b962a8df88a6304831a58987e623b8485222c7025b596d222296cd23bce660f58119222c81257e88a65984773027a33e64444bf12f8771201d576564957245895791dcc77220182bb0ae9641201c80658c95ea5829646229881339e8485201d622458a74e59a95ee22c84851f9d60e38296291dcd6e2581964a59b962e3128312225a44239e82b912fc7721f984be562406701981191f9e3b66b796ce5b4a77a2e696d6313a6aa399848612795f91dcc7721f6c09e714448731284851eac09e6e09b1604c9c4d12fd58e55d959255c84be55b4773027968a58495f258d968e12fcc4a39e88b2a11a47511dc61e2209b2e12f43930bd890a3b3a7f5078c0fe0789bad04ec19e31681390e3cbc235b89722ba91310decb4682aa59108acc4a911414b0af8c5aa93409f0de809d030cc3e3119c95027c476027838e0e480c20528c564f4a28e5a540c323b814a334838e1dc8f92636a85e0308a0a2f08b223ad8fe231a87da58892a659896b61f983123c0a45a21f89b248e923e491924a44aa40a1b5919244482da1ea96aa8dd8b1208a95fa66581de453835e963831a24c95aa97da9c108acf2e12d822a273aa5656a47733ad8fe23158f128cfa4f22228322a1796b657e89b23868d225aaa3b22e6a0b6a15864b28b81aaaa844770278cd20528c568a3a85e3088ff23c1810e6a68c863838ae60308a0a30f814a31588ee0e396965ad96aa26c89722d1a58646f43672f08e762fa414b317814a0308d662824333))))) (q (ReplayFast.packedGroup 2 0x35baa5d107c09e5a042bb8cf877d01ac06a69895da57895be1e69a2d01ac06a12f422b35b8edd01ac2ba107822a561864666589020c296d612e811a0b28ea201a8c3e58a96da4f682ae994a4727f0917e08ca83501ad6223a0a3520ab9fc22f096664f5823201a44bb92881f203f88d2) (ReplayFast.packedGroup 1 0x19dcffe2138646a0744bf561841e3ff884e8f394622ee8bd62f7811a0b2834e7f9867630682ae2df960e585959a)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,16807930396),(2,33856749121),(3,246989877151181639122422788),(7,55935633),(10,4259573763872444461),(11,11979107934351),(19,14596634151561),(20,16040147130565),(21,17488620356160),(22,3699591022661129),(23,1136528616110431757),(24,4582072756907572776),(25,1210884657892403371338269),(26,1201808623501637703973400),(27,66975412),(31,41480221),(36,66429121),(39,33309),(41,8917891906082891),(43,3970570573867480747),(44,41452060),(45,17557472763039),(48,28507683357),(49,4439649310553496743),(50,26757124263),(51,3572702457211719815),(53,17552102997649),(60,80961),(61,2272848034251719650449),(62,1003045390994649762524188),(63,105667),(67,66976494),(68,22586398345),(70,55673428),(72,26887659657),(73,12806297577109),(74,610452829327856675856611348),(75,4620673727434933407),(76,4511930544056861),(78,8810965062721677),(80,572496795310984970644500),(81,7259960828305030),(82,16796194531973),(84,27702433451),(85,8877338803583513),(92,14594315676181),(93,7436843795895821),(94,17548748612767),(99,3699578818289554565),(103,27425579149),(105,13150431041165),(109,2291985805262741009),(113,16042431721685),(114,27418237575),(115,3500961728144154244),(116,67237623),(118,27836097159),(120,17480965242513),(122,3500961729889246852),(123,6555847893721609),(125,13423693340815),(127,2254347035254553136264),(128,14179607584911),(129,33885100204),(130,7365512199476358),(133,6344063994313757),(135,16798209906888),(138,158759133730301045782211754025),(139,2365587071120497211400),(141,9024752302782111),(143,5569042508691993),(144,17411981207597),(148,6697905037320841),(150,16452052925583),(159,7471479506922028),(160,3248160765088643609),(162,1182775520751705418260),(163,64317079),(164,4185965305452853277),(172,2364612604068494342203),(173,47262347),(174,25818917023),(176,610339529804621823985666188),(178,55666837),(179,67201173),(180,12388846812701),(181,1182883855499109613085),(184,8989432367896747),(190,2180488036345503111844),(199,17557474076831),(201,605380804738976608546262148),(202,4511847916955588779),(204,1125715986425781528380561),(208,47262343),(211,55673513),(213,10066995192540174),(217,1182883855702053648404),(219,34279874207),(222,159987345389664694688725371972),(227,1117688337233120350749),(228,8985027473132703),(232,17557474343601),(233,63240340393445830122564773761010906125),(234,1182847721355409926716),(235,4602551300970605215),(242,4477021452534332),(243,300148354829225420987663996066),(244,23381421615641),(245,16797136152722),(246,28635650213),(250,67215565),(254,12392635386500),(255,15692245061797),(256,15691170269828),(257,3248514064563375236),(258,15692245060228),(261,2310319755123800664),(262,17488627736768),(263,50346520),(265,8139638313653380),(266,12530342776454),(267,15829952975015),(268,16382399448718),(269,4313721689099290764),(270,17338547059225),(273,13769846890633),(274,8948394743058457),(275,25950509608),(283,22590070824),(284,66945719),(285,21734601040183998900825558391142913695277),(286,3825468013987004991),(287,17339894528040),(288,1755833985930919228562),(289,1182883855705268844573),(290,4584080882299919528),(291,4600369248871464598),(292,16035843758245),(294,31317904013),(295,24460951087),(296,34417516237),(298,4545550273231206937),(300,605636478808724117155354),(302,1192004415262806069041823),(303,615330738431965316024646168),(305,2236207379967984883362),(308,4511881036793994906),(309,12805221734026),(310,16105367754923),(311,16103756617354),(312,16105367230090),(313,16105367754378),(324,2180108499150053595668),(340,16312470165133),(341,34286171823),(342,9020487392911007),(343,13976006909613),(345,3501490389229839492),(346,2179892327468521247764),(347,2179891545427051039252),(356,16860476164749),(359,1737062235410834150415),(361,7471876504042005),(362,2310108439505037849),(363,3357093644141876775),(364,1737170469836129591343),(365,2365477294646656792623),(366,17626476174523),(369,23124058253),(370,23801450149),(374,2179892327468521244692),(375,3357017158693435925),(377,3970782160059717797),(381,32132126375),(383,8951415964973589),(384,17418832677012),(386,8988677133917858),(388,1182881564452284291610),(392,34010923665),(396,5769115597764581905),(397,2182737021564630028),(398,1182883605215121791514),(399,9024756330103471),(400,923491852253352173572),(402,959961648543356363246654),(410,1182883605215121791517),(413,17411980746413),(417,55935677),(420,17411981207580),(421,4582000320914143769),(422,4582214040905596432),(423,3665026476184084),(428,2182738189799930394),(429,16654588274322),(430,17419637986458),(431,6802632851144337),(433,14592701903381),(434,27425580685),(435,8316454741547053),(436,4402140015747983405),(437,14680278366460442),(438,3811543722439579301405),(440,3248722548293123612),(441,2365748637763852916907),(443,4406370307436085),(447,33887184549),(449,9024608411929220),(458,7755433906367141),(461,33878534261),(462,14821356358880278),(463,3826243864794264600),(465,8954164760848949),(467,23380213668425),(469,8246431608559245),(472,14113040055953),(473,1182775449832401424921),(486,4477021449382429),(487,9024617015509691),(488,2181821884297139231),(489,16105367230093),(490,1201439906701159356232221),(492,1211263591891507801577098),(493,2310156205475825801387),(494,13414058936268319),(495,7755020111804075),(496,2365748637763852392077),(497,13081982624938),(498,3524013705142281),(501,8811305308611754),(502,50393117),(505,6849983777411725341),(513,1201199918812335439362584),(514,2310249450925222425),(516,1182883855698020559389),(522,8809175004834451),(528,8316454741559341),(534,62496963),(542,4618312381515194925),(545,5660997938939976221),(548,2310106167325256223),(566,2198555242800705986090),(569,25954172462),(572,1126048027819177154534056),(573,615326616288392432304860294),(577,14872049183365),(580,8949980942916654),(581,1737170468588169218580),(584,1737170467761924885000),(585,27425577607),(586,31860279949),(587,8035324033845892),(590,3284824957994738316),(591,4402316828005689364),(599,171853),(606,3970782161138707109),(607,3842321375841801),(608,2365749482532652278954),(609,32805067465),(610,14317311564933),(611,15146926041733),(613,14872049166469),(614,2365369207839256508457),(615,14595962014349),(616,17620828235917),(617,15696547383940),(618,13288141053603),(621,32132127907),(622,8178470873831625),(624,25550470798),(625,2180560058135082256528),(626,14317311563400),(627,45152300),(629,17618131819566),(630,33855389213),(634,17626462252724),(635,5911824375046506504),(636,558200063828146558086152),(637,13975604524722),(638,1182883855705276723260),(639,8671395412529302),(640,17475986583577),(641,1173570162493812405807),(642,55617565),(643,31329723048),(645,17620019797663),(646,9024750555068079),(647,15970888681608),(649,34416467657),(650,6838846670838916),(655,31998188230),(658,16451657373322),(660,55617600),(661,17551030304401),(664,577126495305366597022732),(668,8812407777757850),(673,34291955920),(675,33876706961),(677,16245362612881),(681,8744182524478),(682,11759150178276422),(683,3083782787208475611695),(684,11759150178277902),(685,32677665966),(686,1811172557806920562700),(687,8423454733579402),(688,17626315422792),(690,8987161406830239),(700,809131899105242688649466436),(701,8877338803583512),(707,617697189192352748854124687),(713,17548612031647),(716,2198555455842092605487),(717,2364576152505227966509),(721,2183831177381321289),(722,23376048437785),(723,11970670340647444),(724,17626468547743),(725,1192300302709817137506956),(726,16797136956052),(727,7444210364093853209),(728,67238608),(729,1118157802722487996950),(730,16797136160916),(731,13238136269205017),(734,17546997218948),(736,45154860),(737,32122162831),(738,832476018731502141739542),(743,4223403268374352037),(744,1211282344353003178647202),(745,3608447090452367902),(760,12528182637079),(762,605636533943530016765972),(768,7786519121491432474),(773,4406163342649887),(774,8949216950106645),(798,34417516233),(803,34414105230),(804,32123213455),(805,1885177330382583133214),(806,7011619336587609122),(812,28476211228),(815,24181488149),(816,4257989987711933061),(822,12803060546075),(824,7444245411029359130),(826,22279223282185),(827,317525369548654119791107543612),(828,917867135022908597412495),(829,2996110820121608),(831,4547982818198247578),(832,14320815146638),(833,4547982267906365594),(840,1182883606523214594607),(842,1206199545396419499736721),(844,34397530128),(845,2364955477082586011708),(846,62490254),(847,6697561039654559),(848,13378667591008827),(849,10351839440555526),(850,4406377427796539),(851,2310249385299310647),(852,32139233448),(855,25543126155),(860,8881054496123422),(862,213845),(865,31870799048),(868,61182120),(869,13766485398046),(870,2198591129836156902953),(872,16318114931866),(875,16455553885338),(878,17273598334602),(879,27291900075),(884,17626193819295),(896,109264),(898,2292234983696791069),(904,4602202692574348450),(912,34154060974),(913,13414050599303216),(914,8172963624942109),(916,14038112415757),(918,17351061129396),(923,4370911592200213),(936,33887201460),(939,33887201429),(949,6413467445115417),(955,2292093078384443951),(963,17414666676908),(977,13378874294458428),(981,26267918565943),(991,17626207213756),(995,13768098632244),(998,13449243308649582),(999,13449243308651070),(1000,13449243307596862),(1001,13449173917031486),(1012,4582531385452196416),(1026,80637207161997664643913496398852),(1028,4477021453319221),(1031,1737350825481400819340),(1032,221977),(1034,5857215541300956164),(1035,4295741783590068783),(1039,11689812091492881),(1043,28506688165),(1045,17557481424577),(1046,215833),(1048,219929),(1051,213789),(1054,221981),(1055,1015996634260212034577),(1056,219935),(1057,207649),(1063,8809175004832915),(1068,12530075127439),(1072,213813),(1073,16108462350986),(1074,4263158111562269),(1075,222005),(1076,211767),(1078,215863),(1080,222007),(1081,211771),(1082,1182883855491456064026),(1090,6795940443230077499),(1092,222017),(1093,8174891275718697),(1095,4620673727438085794),(1098,7732335187937758230),(1099,7048854167364105),(1101,215881),(1102,6556823552086183),(1104,34288006815),(1106,217933),(1107,93238),(1108,211791),(1111,217935),(1112,4512334934207005),(1115,12006060317747208),(1118,219989),(1120,7444104811786046486),(1121,7588219999861902358),(1122,7786378383466204182),(1123,7516303143849202714),(1124,215929),(1125,310076423356316507032548890),(1126,295536007888346133676176406),(1130,208769),(1131,34426680991),(1132,50347537),(1133,10915890115400214),(1134,27295045803),(1135,1016519721563463126084),(1138,67218128),(1140,32928518309),(1141,15147331818117),(1142,6836922120737924),(1143,4511953470081047194),(1147,193335),(1148,2254617815286635663541),(1156,34291936943),(1157,26488166565),(1159,8744182524445),(1164,2310319824512790590),(1165,13378874294433309),(1182,8878991292259879),(1186,6131986694953485),(1190,4477021459099733),(1200,25546276491),(1201,8811238468959898),(1205,561584912377357735586704392),(1207,4186670920545378345),(1212,37810201),(1213,6886012573481468463),(1216,33855434769),(1217,3826243863183645724),(1218,1533938089839831048),(1219,14044990863981),(1220,11976547785753),(1221,66425537),(1224,50680372),(1225,23129574037),(1226,8914728121099418),(1227,6344060773087769),(1229,109185),(1230,2365442813545666369577),(1234,605636479971938971951630),(1238,14664681465997),(1239,1948551218563944980),(1241,6777820216993808949),(1244,4582848250959426124),(1245,6777926045398493721),(1250,4512205833284164),(1253,4294054382359633578),(1256,61971139),(1260,34291938975),(1265,13215383715856),(1266,14038112411661),(1267,7472853364549641),(1299,3608800588128596489),(1303,605618033333973109749845),(1304,34007774879),(1313,2364720688393940404253),(1324,17626196965037),(1330,7190413071374861),(1339,8246431608559242),(1347,2253894699800775911965),(1376,14038137640073),(1381,16313947093691),(1385,6132957785691273),(1396,2310108438557112857),(1399,8877336118180377),(1405,4620603907913119410),(1423,6849983639559887389),(1477,4581790855494914076),(1488,17626205091995),(1520,31853726349),(1526,16860476166309),(1570,22590017565),(1575,6556134180149277),(1576,1903498149665244517510),(1577,12529940123279),(1578,55937205),(1590,66684561),(1630,28503271583),(1637,24607800977),(1638,8949360035687976),(1646,16247378249356),(1659,4620600608031854757),(1664,3876132708717076),(1665,4620675443810980007),(1667,7190416852022285),(1675,45125676),(1678,14595954649741),(1679,1810307725115122786828),(1680,50691753),(1682,1737206710017479958566),(1683,605635974511324186832409),(1686,7659221030466258952),(1690,9024618890623149),(1691,8316453934667821),(1697,3175539957498389006),(1699,34288004767),(1701,28639844517),(1702,67213969),(1705,53813889),(1707,2310249382205471257),(1708,2365441266262491559981),(1709,2310249386641487389),(1711,605618015213882967109692),(1712,99905),(1715,100032),(1718,16797136145029),(1719,25953123987),(1720,13286388872337),(1721,8949361646300724),(1722,67211921),(1731,8881056112503360),(1732,8881054492453392),(1734,14386549778448),(1735,7444104398663094806),(1737,2256064280956516889),(1740,16454885153966),(1741,25953123982),(1742,66945695),(1744,4261370867760654),(1750,4406369501080095),(1754,17479206497820),(1763,16313948932745),(1768,14388858017933),(1770,66431683),(1771,34142510222),(1772,50419756),(1774,26267918594670),(1785,2292234988131990041),(1791,4547100309231793205),(1815,17350253717676),(1846,3357094069227513374),(1853,310076433066993405409667644),(1862,13288409751681),(1886,6202088480580111),(1891,33885114028),(1900,99871),(1904,2142781466134418051592),(1906,4295601049061874729),(1907,4620602260527876796),(1910,23380213643801),(1911,14252096446097),(1927,17345813475957),(1939,1737170328962028556829),(1959,6803458695454381),(1961,13766483055238),(1963,2180107722959275461180),(1970,17346355103412),(1971,2254039801739206746124),(1972,4185967232828887085),(1976,850138490570293909512),(2001,2180108500249846241806),(2003,13237930111324245),(2004,3393052224650288779),(2013,11971292707461705),(2047,17488603836481),(2052,49888915),(2057,1810848297463096039948),(2058,2365586928871181183017),(2059,64072388),(2069,34154072750),(2072,4185967233640484909),(2093,17209454072986),(2096,10915890115400217),(2098,12805624387215),(2108,66410540),(2115,2365586929562937483306),(2117,32946890917),(2120,4258096022131628091),(2134,2254762349932603035693),(2139,2254040225876890908720),(2143,2179892115261703333900),(2156,1811173899147758827570),(2157,34291969214),(2160,8879258239005741),(2162,2254040297070268808252),(2178,17548748608671),(2181,2364611826561819893289),(2190,17345944316083),(2193,4566173758381447842),(2194,17350252662964),(2196,8918445423950011),(2197,67214025),(2198,17626474052795),(2200,31998186126),(2201,17411172293279),(2202,5984022775561750540),(2203,174877),(2205,16454879108267),(2206,12186336434820),(2207,27836910734),(2208,13449243308357151),(2211,57774737),(2212,217929),(2214,11842744557709),(2215,26486067365),(2216,8811239545853579),(2217,16861283575442),(2218,16317171194027),(2221,199463),(2223,2310108301124473385),(2228,8670227165945479),(2230,17349448419500),(2231,17349178923176),(2232,13149222293648),(2233,24198325389),(2234,61723304),(2238,32931145362),(2239,64072340),(2241,4548158189766797460),(2242,8636489138272940),(2246,11842739051140),(2248,34276210359),(2251,13484419343480880),(2253,26268053304887),(2255,49114783),(2256,215893),(2257,57778305),(2258,34291932831),(2259,5552840766824147476),(2260,2310320026237037085),(2261,213885),(2262,2365439574105761536529),(2263,1182883750152150728217),(2264,4512127327398619295),(2265,4131889198145559180),(2266,211839),(2267,16309915047562),(2268,196437),(2269,21380014731),(2271,25952075418),(2272,2310249386641496649),(2274,17626208790716),(2275,16797136956100),(2277,14042977610381),(2279,32945055924),(2280,9024618089251515),(2281,17486880005263),(2282,13484350219510806),(2283,9024618089248923),(2284,56728209),(2285,25953123990),(2288,67238616),(2289,66976472),(2291,66433217),(2292,13286388870289),(2293,9024756325629594),(2298,34417513105),(2299,8989020060222626),(2300,8809381163263135),(2302,2365369278208000687145),(2304,13449243309403679),(2306,213819),(2307,4265431901956637),(2309,577218187818277337052182),(2310,2365749695493233004709),(2311,193365),(2312,29712019103),(2314,34426681015),(2315,11971292707437081),(2316,23381431069204),(2317,15212555105970),(2318,34291942078),(2319,34291942071),(2324,13081841052814),(2325,105161),(2326,26267917517371),(2327,2310249386641472025),(2328,10915271640109599),(2329,1755617070480610841105),(2330,11548799724179985),(2332,23380884744733),(2333,13449243309407287),(2335,11564908352134),(2336,168729),(2338,960764735757178124825),(2340,17626477194911),(2341,13238136266059289),(2344,24607800974),(2346,14591626066453),(2351,26267918594622),(2352,6838846670840452),(2353,2183901960995908116),(2354,8425379147635884),(2356,195413),(2357,56729803),(2358,34291936927),(2359,10915272581729305),(2360,17350252669096),(2361,34283548319),(2362,9024618898766005),(2363,27832180383),(2364,25144671889),(2365,5984586550283639364),(2366,67221705),(2367,6849983638758520891),(2368,66976469),(2370,1071499419523797518348),(2372,1173570162493812407343),(2373,17350253728940),(2374,14595962014345),(2376,13763259208324),(2377,13481665185196040),(2381,3429363253233670303),(2382,4477021444127257),(2384,11839786261130),(2385,16245767606917),(2386,13449173369910831),(2387,17626476149947),(2392,8847524772546700),(2393,34273574554),(2394,605636479971939107771462),(2396,15695473642125),(2397,2310108442728114708),(2398,28506649177),(2399,16455824414892),(2400,28507736741),(2403,13238136257932841),(2404,22967089928777),(2407,16454879106703),(2408,16383207118025),(2410,11839114910340),(2412,16864779538629),(2413,33887211188),(2414,8318657665505349),(2416,31856872077),(2417,4402138085548386845),(2418,1191995101605257847007773),(2421,17334655578652),(2422,13237654558633497),(2423,16313948932740),(2429,3500750621911618697),(2432,16103756617357),(2433,13414058129649177),(2434,13449243307570735),(2435,3500820990655270020),(2436,13238136807418965),(2437,2310249382204422681),(2438,6343098700413465),(2441,4472477100292630),(2442,8949629680120856),(2443,8881609098225827),(2444,2310319747458951702),(2445,4512334934207001),(2446,3176525669672703001),(2447,1182847685961388684853),(2448,15147331820165),(2450,2310319753499799065),(2451,2310319755110411801),(2452,8881046566496792),(2453,9024756340327101),(2454,4512205833284116),(2455,196407),(2456,29584622269),(2457,4258201574576572556),(2460,6147316337618237500),(2462,12390750023732),(2463,4545972488402659353),(2465,15212555105962),(2466,17479206497816),(2469,14045660893772),(2471,23376050819604),(2472,2310108438563416601),(2473,8949356814462480),(2474,8600134121515154),(2476,1071499419315082643476),(2478,24460979736),(2479,16315023723157),(2482,16867335973044),(2483,12528190827142),(2484,6626779440683053),(2485,4512343263570461),(2487,8600134121515187),(2488,34409627278),(2490,1071571583011992658964),(2491,4512205824618004),(2492,6061613517650456),(2493,1755833665338289711647),(2495,14250881662618),(2497,8954167179932176),(2498,15147331832453),(2499,17557488239293),(2500,32805054610),(2502,4619861731911454749),(2505,34139075191),(2506,17350255041204),(2507,17626207191739),(2508,19335494168),(2509,12393307523721),(2511,34417516177),(2516,131285),(2517,5118802502559740948),(2518,16310720352421),(2520,34416467661),(2521,16448965138603),(2522,16448965925035),(2524,4263158245247005),(2526,55667892),(2527,12392635386509),(2529,41756302),(2530,3428939450392531495),(2533,4258096021049998381),(2534,27431622797),(2535,55650951),(2536,55650955),(2537,7297072978272909),(2539,12797944020509),(2542,7048440523816463),(2543,8316454739974189),(2544,13237654550507049),(2545,25952075406),(2547,17349448419532),(2550,34291942063),(2551,12530342776457),(2553,14173286981148),(2554,12530342776463),(2555,16448428265639),(2556,15691170269833),(2559,8941167770875928),(2560,16448426692230),(2561,16036111405223),(2563,12805221734029),(2564,3356741605425482884),(2565,2310107472457124889),(2566,55937172),(2568,16317171196587),(2572,9020487394746543),(2579,12006683782993980),(2580,66431681),(2582,3500891359399975558),(2583,54345361),(2584,62496461),(2586,27967176334),(2589,1736665005568474495500),(2591,13766475698716),(2593,3357023152484193412),(2596,17350255012005),(2597,2208661533271721578537),(2598,34283291323),(2600,17626476151483),(2601,13378874284209709),(2602,4547099897452882456),(2603,8417809111771224),(2604,17626474054331),(2605,4294124750164023974),(2606,9024756740372668),(2607,17350253717708),(2608,6626779843336301),(2610,34291942075),(2612,16311526185131),(2613,4620281193986844697),(2616,2292234987864366639),(2617,55636569),(2618,33887213268),(2619,34291155639),(2620,11564237001348),(2621,33887213236),(2623,33885114060),(2626,4277201274961486509),(2627,8989432643420860),(2628,14539958843112507),(2629,12942929381004),(2630,16311525660298),(2631,27295046827),(2636,31327604873),(2640,17349171307179),(2644,16860475116173),(2645,7788828078464685),(2647,3507191623460580272700),(2649,34157472448),(2650,17626477223095),(2651,498976313784963450101896326),(2653,13218614696613),(2656,6849983638754591291),(2659,7049667669166650),(2660,11971017158466121),(2661,33311),(2662,4439965969907002511),(2665,55939729),(2666,56729293),(2667,7191378381820492),(2669,14252499372172),(2670,3970782161124006538),(2678,55941777),(2680,3393298446534386316),(2681,17341768285719),(2685,4258025171679781516),(2686,98335),(2687,28493292685),(2689,16317309628629),(2691,5121056503409947668),(2693,7802947880472556564),(2694,17626476165822),(2695,25550747299),(2698,66976446),(2699,34013014676),(2700,6169173083887752),(2702,3429327243553874574),(2703,34291948177),(2708,8600133716494996),(2709,8915757970051729),(2712,3970782161138690185),(2713,5118802021523403796),(2716,3609083718579331113),(2717,2364359765720039447053),(2719,7261747937353353),(2721,4258025584266125964),(2722,2338024478456954309269),(2725,1848031001423823249929),(2730,10915477798539807),(2732,17273598859435),(2733,10915891057019926),(2734,34291968188),(2739,66955969),(2742,7332460547608709),(2746,12805221734031),(2751,12803069782666),(2754,14044990873741),(2755,34291942047),(2759,9024617015506605),(2761,2365441265849369393197),(2764,34426678943),(2765,6003201149542381628),(2767,2180107442029887248908),(2770,2310249382205471252)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29643,get4 s29643 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29643 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x47283da81c86860ada5427bf853614084e2881a14280b8daa945468713a83da81c91caa0684e27bf89a206744e3057816e14d8d3652544bb071802a14682d6027a7520b284ba6c144af2358959071c2d6146802a04ac29e0b39fe500ac06a0b5851a400802a00782ca0468ea20a887367f8402b222829e071802a0b2812a0468ea25439fe21d18e7e0e29b120dc8d72235a33e6659fce6ff88a66b4412b04a802b13a83da400801e1f3829e071900212b801e13a83da9158e021a182b6950802a13a83da1a5402b13a82b6950a8f6892a5162d5802a9ef9a6e36f864e0dc8d9512bc01e13a83da31388d60bda33e8048d5e12b83d6081819ea3d84e269b41c7071a77904ac2ca0a7809e3a88129071c29e13a83da1df801e07187cd0d0df867f7853679841c7071801e13a83da2f5a9aa9158e021a182b60d0a5429b388f61a5e02e29d8695071c01e13a83da07184ae1f3c2060678697255a7bd12bce0200784ea0f68bd6a6a86861a582b6950a8f6138a51669b41c72f59eca313a62e88e83da0c888ca6cd9ade8eda5361f187ce0f582f24b090b2396804a1e081c647584ad1a1cbd6a068a767e19fde265851e14d85067ec9e6289e9fa1146c2d601a84ea027851a1a18242215877e8cf837262f46870b5806a1a1851a13a886a04682a230f8bc6219837223ba33e35c98ce2fa98d123bc11a0a889026d48c3e23b49036d8893e6d7468701a84ea21a851a24082d5146c2d601a829e26f8ace2dc89521a1811a0b283721dd89362539fc6146995622fa7720f19891146c4ea8dfa4220c28c2a9069f8e0f1851a18d99c91a1c68626f4b732b389be0b5829e01a84ea21989528cfa7520b28ea28068b1f0dc8d7108fc37208f4afba818cfd2b3cace26f4ae350aa53a5094acf1a1a77926fc2d601a877e2b384ea215a33e02789be28288be2be49bf13a886a2f5a3c22b884ea21a8c562158f123da83d68bf80360a186ba8a3a9da26f4afb0dc99152b8c70213aa33e2154acf13a8856027a33e0dc991d1c0c3721c04aa313a824221945ff13a85fd1bac3c61ba436722ca4750b5d6d601a84ea10783660b58c563ff8aa20908acea14961a046816e7bf819e8fa8cee5854acf2a886220b44aa30c38aa2a14811a5aa86b25b34aa3188a7310d9c2d63ff8c560d9962655c82423ad94628f3a852024a4fa5838b9a0b2866a7f995e623983368f48a160d89efe2c68a825d043670b5a852046a6d65b342d70b5836528bd6d237396a9264e4d27dd4367588811a30f82ae0d9479b3a0a6525b643675b483665b342d71e684ea081801e394819e2f58c4e5b496aa37382d51e6d6225b496ce915879a5a548137158dce70c46ff709897270c45ff9efa6d2a81a2a90eacda237f413b2f58c56171813a3d683d50b5e6627bc406b01a837201a82d63cb89cea7e884e3ffa85201996210b5c06a17fa9fa0b5962a5898c4a3be8eb61bf83aa04646ff00782d10b5e9fa0b59a625768c4a3be8e7a3d2922a45ea472046801e9bc42d70dd86fe0468ea20b282ae0b596da994a4727f8916a20ca36a8a096690b5c2ae30fa3523a0950e0d98b720b5883259946ff3138bd600793d64f6881221b88aa22e88b64f093b64ef883219184c21f186aa9b786fe9ca857517fdb5617f80691abd522549ab4a53645ffa7e96de5b895e20dd93de007811a3a882ca17f950ead2883259b42839d48a0901ac06a0a086ae3cb8ffe273884ea1487691abc09e6c282821ab80691b7cc3e2c88d7a4638b4a28ba5b91abc6de1df89928cf86ad264c09e1df8c568cf8992a17a28e665a9da7169c520278eb6281dbce7099c3270f9a9e3c08a05264c09e2a646af282899266586ae19d4993027899222f84bd2a6c38a5374a9302784bd284dc3e3869a9d26fce020878ca24314993027838a53a4703027838a507428301a82821c0480748f90da46d476b04682ca12ec2a27f9428312e876a63298ce6348c4a0a0811a0a883650a0c01e0a0476b12e876a658996a22f811a007838a50a476b0a784ba1da811a0b28ea235c88051dac4ba007823e94e838a50b44bb1da84ba6d4493f6b9a45d240c01e222c38a52646970078c4e8bf83d60ad83429e198a280444bb312876a1a5a33e0e284ba04682a222288ef0d99b4d222db5ead29af912ec8d6804a4228cf801e0f5949e51694a65238e6612184ba22994751a5c76a1a58c4a0e2888a0468bc60a887362fa488b00794991a5db5e6b9a45e046801e1a5476b1da888923ac4c2051488b0e29ce6222811a73788bf3ad95d1222c01e54547af52e916253547733be87711dac38a1eb829e1da811a0b28ea23a0880724f950d1ebcefa94e880a046801e54447733bf9c151dac01e546470301a870202798be646991e94e99151c0c09e1dfa96628282ca6c38ea20a89fe28cf885d12fc38a538406b01a8f2e12f89cd1b7c09e64446af0279c526a79bce6c28eb6982a37291c46770279c5912fc4be1078ffe21386461568676a0c8805) (ReplayFast.packedGroup 6 0x19ed94619ea4f5362c1dea8c48f738696b50a2c91e33b8fd60a280f22ed8d663da8f723fc891e1f78976027985e3ad98262f497e20e5887e9168f02501923e4929232a17a28e4369112a1f9836604893294486165dd999645382e6aad88f610381fe611497720f82b90a2c09e2478fd61f78d663da8ff2360828a20f8852273a456a76a9fa95e9706a1787cb2ed809e604985e61198365f88c6a3ad8b2226c887e916923e492918644482e624c914e18799965dd428b2c4820e293809e915a9da0b2a57a2ed979e604985e6118eb639f82a60a29daa80089761f24d830278d7f2ed8d770e59405359c09e6164d3734d955d357cc367b84d5b399870a8bf4d370e5940d346d66e5a895e25b28d13264a8a5343cc427254beb2f08e7630e8be904ac2a204a4d0b22e9011340cc3aa57456b2f497f615aa8e12b7c09e5048d025034adb2b68add340c3ca5424adb2b68b929354cff33f80e203a969933fd4f603b93d527ed44e56b42d730e8e762f089f9010cbc20b5403b00e804133dc09e6044cef714809e6154ceb2829845334e12e7e88b4284f426f054826d32ddfda2d0a1f9325c96625a8d010cbde627ba8b427be4043010832d05dc00205d9d01140e06a7bb850284c45632a0856131dce56a2449db27699592cce7ea236e7ee2368b3129cca728139df2118a171317cf0669a4c275dd809e6a745b3501809e53740bb02e85b1084c212790821a75f4c23303a56105cc1725844bb70279555277d9ae0279729069c9dea2c81a6a2c8bb510cccce25a860a10c472344b87224ed4c07301a1f1141e12a819850687442130848226764442f10b842a327801210045bb3f085baaac4c0781a850684c4bef7d085067d54bb736e8fc92ece7523a84ba77299c867358cf673045935cc85925df4b8b60a98323f6982d164c4125f24153009801604740af05480ae1644b7f615985a167cfda617459713a84d9163cd1235440bb02e9f561639f4902ec596167405707e80ba8b4400b015800a7ff8fe67394b73834a0ce2d09f91168c5a24c14b5760198023f6980902ec0ba07e4acf75a9d5e2d09d11236c8da16685967dc4a93147a1f129cca7276f846681a4a73117845a7814a4350186265dd4433259843118ad4065dd862a5ff4a2714f85d619b49df1758db6150a601158c266158819d26fcd1a95c497f059982524fc3865c1493750198120399555240cb427f948f72ef8b891d3cd7a1d348ef3738d4d22fcac6967488b5da976e2ba97651a5c696554471f5d8871e5f447cf01ca8f11eac1de243a6e11e2cc12303890e8f5476b2f78a251d1d4c603b94391c8d47e03b94311c7c4b668847035cb8aa65cc46df60c981e2ba98411a5d55a5588aa6557467b64e8ba6653465332598f1176c9725f545cb1409efd16bcdaaa4785938a884e515bce82883456b6008e7632c45130df9559138c4e25be93e20e59529138d1b24ff83824e944bf5d284bb6098dce61644a75019556124c37e5c143d7503970e0df955d0eae15e871a21a16ba0ed0e9c15e05b94fd0d1c7221c7aa510d0c376562432b0dd958d0b5ceb63be9cf50a1c09e6f383120a142cf0278c463129c390a1c09e6f3828648e906e9d59c310a7cc6a0279bce3c082860c481c648e42878cd914d071c2a230f906ea8386dd04ec5da15a84ee15b412b30fa43245fa34241e92260d18bfea5740a30c48c4a8cd889e48e906e902a3560e9834501ac06a0b380a201a851a0b59fe60a8a752027876a6c140a301a851a04a82d501ac02a01a8ffe0279b0901ac06a0b5851a00a80a204e416b29091ba53b89f5028c4ea3158ffe02882ca0ad828605a83aaa76a39505ac2ca05a8266380416b13a82ca0f682b613a9a6e027878a1df8652135a33e0dc9911028cffe315829e02780a27ec816a28284ba13a9fde147852a13e9f86a1d9fa2021859204fa252a21416b13a83da8bf9f863d9851e7f740a33ff8c56083829e13a809e0718a0a05aa876028816e3d78f667f88e7e70d8b123769fd60ca9216124a7367f48a1e76889de70a432b74484ea7e185021e29fa2194832905ac29e0278266097a28e7f59da21e2867612988be7f689e670a40a313aa8760d0851205a816e48584929cd85ca7f49fda7689f922788cea028845640a41c713a83daa0681c66e88e0104ec2d600a851a04e80690eac4ea1b3a7beaa28f1236e413b0a7809e3ff813a0b28a0a1c083aa7ec83d67f784bb3d99fe239f9c510f5c4ea147852a13e9f86a1da29a7e843ab3ff84ea19e867204e8a0a0b2829e02783aa3d99fe239f84bd0eac58a0b2829e13a9fde0ea9216124846a9cd9fd27f69f9225f9da10eac2ca0a79fde2829f861419fa21748a9292888be1ea413b3ff829e13a83da04e81c60a1870212ea7bd0a1cbd62cb8c563d78f66a81a02e0f5828629c83a912ecffe13a813a1df8ffe13a86720f69a6e174a4a1071e2fe3d9834100ac1c612e82d600a851a1da806a00784e11a1c0729488191138c4ea)) (q (ReplayFast.packedGroup 6 0x7cca8ea8c24e6b027985d343c4be3434dbb0f484175a083d21054d8f6f386da70f4d670c48ce1356cdce0819f31343c2068d64b57027982e60a98320f29c952cecfe62184a9b3f8985d0cac0d66a68329264cc6605048ef3f98b55218cd6671546af655995a3f6995d128cbfe3d4432b31480d612886ae5b3832a1ab93d10cac0d69d48329123c06ea3ba77911ecc52a26432b11e832a6ce848e1ab887d0cac47a04686ae12387de218851a264832a3f68ac90cac7de146899223b88360ca499331480d63208b9a8ed88ef23b89775b48fda5b548ef1f7884e2e0824205786360c49661218c48e11e86ae212886121fc376561486321896d1121cfda1214863046921e5b546af11e848e1ab838a6ce87630dc94211abc6ae1d895111abc48e11e80d61f786ae212884e1468b829d48242046a7720f1838a0d394491abc6ae12347630e2848d1c9dcba3f69cbd1abc0d69d4847a0e287de04682a29c1806a20b86ae2fa9515192cdee453448f555985611e8c52035a2561238f2e20d884a2138692273a3c29d48b962e6811a604a70e60d94060df80e631982a639f985e5c197e23ad81b605088e60b98362453877630aa41a5ca8122364a87e770448f11e848e15ed4066ce8491123c47a61680d61f7a7520468b7e0b5985d06dceb606d447b36084775a085b236084170e297fd0f4c09e36e43472d5857a60042bb30e8d0d094cbd230e82510a2c99235042530a983d245b85a9071cdce64d41075f388ee614410302783ca5ef977211e97463d5861e8cb40f32f48eb616a8e7e10540d7071809e25480f204080d625d9859035c10203ca33e03c8102254848e3cb900223f81c602795562f480d64538eba041979e4d991fa0e58d7a27094060f482563809845041d14e03c81022548f2e40088fe3c783221e381c6027955603587de20e974a0e5940693c825211d9775040c0f2071809e555848e2f492ee4b980d60348fd65f8828a6168f623dc8ff26178eb621fa45a3c0839648c923e501905aa17a28e60d9812a1f89b204081060ae914e0bd99968dd97760128e1a2ce831a0d7864a30b42bb0b9a63637b83065e78b220a5aa2e611428b071809e5f880f255589523cb900221788620ae914e0a28d8d0aec9521238f2e40080f2071809e5558eba35298460e58e025018b120d140f303c81c725482ba33b8fd61f79c565ff8f6e3dc8ff201a9c5a20f88523ad9bce68883123c0863a30996820dc99120718a0aa8b82961c99c329d5906a8daa33645399962a647271f789525ff8fd60ae9c563fc806a33b8f6e3dc9c5a2149a2220f9bce0c48f023ad863a30996820dc9912071872628241c73ad8b2230f82a20719c329d5906a41ca36a338a3423e69c3e2d28e0e07ca2621bf41c731a81c648e8f9e21b87622a642bb25482ba5ff457b60283af0b58cb10aec57a2548e6a0ae895215e848e39a8e963cb90025a08bd23128fd61f783ae20e914e6888eba204a45e6af8d5a2824e972548f2e40096822958a9939ac9525a08f2e123900215e8fd621788626f39aae2828e6a0d18a9939ac952398d6821c9e9da2a6457b2549912254a9f90d1e85e03f80d62cb8bd631391d6a698e020d1aa62098826a1c9a02e0879b8e3288cae15e8b7a9308fb202b4dd739d8dd5397d41e02793e1396d90602796fd395c38a5b54e530e296d1393d5e26ab9a1d38bc37264a467b19e993938ac38a5b84e1f504837e5c4470f055870d37bcc6a6934de30dc99692bed6de34696b12bdd302547451350285125c24acb0dd959108ec23a502470f2bd955d08ec37e5c242330dc9425088c22275e9a85088c23a088823275c43b703b93090a7cb2e2be42870ed9589035c95203597fe3f580d60a189521f7851a3fc885ea7e82ba644428703589525ff8aca25480d60a19c5620f9bcd0a1cde2123870e1c2a2fe2828aca25480d63f587de1e39c563db8f723fc88525a09c5a68883720a88eb619a991230999960a78285378c9520358dda5374c9332489c1376c38a5a04d8b0e2964d2b2c95212380d63f58f2e4008aca1c3870a8bf8d8a282968291783723ae99120a2914d375e84e90b4d8b03589525ff4acb254848e3cb90020358fd65ff870e1c2a2fe28296823cba45e6ab8eba0e293c653083ae52b4567804856517dc9062c6448f2548ced10dcb12ab644230e296cd0edd6de22a9665035c0d603c4393a7e97050a2e85e03fa33e66583920bd890a6a388620ed8d56123842217da01238f865e0f7a85a10d40d70a28f2e2478dd60279856360828a3cb891e4008fd61f780d62c48a56a7688625f898460628d42362827a48b9776185911221d8931035c09e6159556360828a3cb891e4008fd660980d64538dda6118b2e3138aca5f88de2981a981378c70a3714ddb3ae8f2e02787de3528d4e5f8883a12f40d7027a85e60d8a323108c668cf80d695997e2611830a4654dd70ae885d372ceba9374dc73998e768bf984536ec3965554db32478d8f0e585b1) (ReplayFast.packedGroup 6 0x3c0aa1630042bb0ae800a5b342bb0b5828a0408162007811a2c8832a03080d600283ae7378422776837245a9956a1782ba1dc9cb63599c050ebc2d60ca81020a2816200780c204680d66ba800a1f7882e21183ae69743c70c48cdaa179bf50ebc16e0a883ae25c83a69a78bfa0c49176704914a3738a650ebc2a22c89c867229be23be83120dca756649906aa1783c50b5c32a0029c99058c00a05895110a2c1021f6800b040832a03587de0b5800a315828a20d884e0248b829d4a4fa2b9824204680c291c917645283ae05b86b22fe8312a638a5d0ebc11a0ab8e7e91c917e43386ea0d399c10a2c102035828200283ae0b58102027832a19d9c5a30f8b220358c568fa809e0ca968270986fe2d2916a1288372644a85e0a28d8d128c09e1f7883e21486926f341732cf809e0a88171107c09e59c837239643af05885b1002c41e5b5800a04083ae007811a1b687de0ca80d66ba841e0b59ca20308ac27dda3424899176452916a454897239d82a21288b8221186623a882ca7fe899e946827a2bc8b061c944a337384a20e946db107832a040800a0eb801e030811a0359aea0b59cae72396e225c82a22d2916a45d915245286da3a89b620b28e7e0dc9ffa65a894e946a85e2bc9cc51b6c7de20b884670686932e085370c483a5107c10200283ae00782d610785363f68eb604680d66ba9c7e6d4a40e0d38d6e67345373f6801e046832a03080d66ba87de20b884614d8b81107c32a3b143af058a7060b5400b00282d71f7810201a82d62148f2e273883e21281620ca80d60eb86760a08c568fa841e02786920e983126f346930279c2519dc09e70c43af21285b10e9c97216742d71f7810201a832a03583a60b583ae20b88466ba801e04686761a48d1a3938dce3754693007811a6ba9bee6ab8af919dc01e0469aea2739c8e72b9c1a25c83125b8859f0a88b4a15ae26e9d543af0b5867604042d70e987de0eb801e04682d60ca81020e983ae03587de01a884620b89ce00780c20469aea727853715aa85e14d96d115adc7e5b48b220a8a69e45a9c0a1b69cb914dc2a238ba69e0dc917e63f907a0c4a7550ebc3a61f781020ca80d60eb8536035828114dcefa0b38beaa5782a248a917a02796767dd9aea59c43af040809e71543a71f7810201a81620ca80d60eb884606783a65499472540816e35643a705880d634c87de0b5816204087de01a83ae21189ce0ca83a606780d64f682a21c29e790ebc7de040809e05880d653a8d3202782d6539410304098550d1c9b246f410304081620ca80d61f783463cb884e315a3ce0248692273a4fa9d48bba2b9811a501a73e39f98266049836555897228ca50a0a9935e14da6b10e4ceb616a4347617a5d6035a75204087de617839261642bb9d49979040c1020ca80d69d4985e2a697fe3ad8bb6609979e9a898450a2e3c22e6a3763158c869d483223c4a0b6431a39e3698f79040d856058832a03587de040828a247884a20b884661683466ba801e0ae8cb239d83ae2e28fda2e08dce5fb981e0f2cefe99c9f750ebc91e32c839260c97ee5d48d12607439324783ad0d1d4024f894124fa93fa3f687baa29428b0e48103035a7520ca87ca0ae8102247882e32c81620ca80d61f7828a6ba859e39d83460b597ee607a4fe934a9910d1c2d660c428b1f79412041cfda0b541031f28f2e058832a03587de2d58ade6ba81020d181065fb98520a2981d041c3ca61141031f781621f28f2e2b7a85e0ca8b56041883a93ca33e04041073cb88ed040c1020419751040c102551856a5d84adf2b793fd2d5cb565fc47cb1f2884a61647cb0588d0e218885227387ca2a6ca9a5ff47cb16c80d66baa57aa1787de1f297fd343c83e21847370ca9825058c0d69d48161108cf2e1cd43c73389c6d058c3c605884210f1d856058cdba083832a03587de0f181623cb8836212884e315a3ce02482ca06789ce046a4fa2ee8ae6090816630d866a555a47218d91762fe8312452873e297466b0908e7e1f782a69ac9e7625383c23dda17d058c16225d838a34341630f18d0e2828dba083832a1f7806a20b8846067816238a8e763a58e4d058c32a0838d0e36e87de01a884606783c60588a0a0308e9e3ad832a0838dba1f7806a211819e20b80d6273838a59a866a0dd958e2399f0e227876e5914d0f617a5d636e811a0f18eb636e87de34382d65e9a6a25574d0f30d820e0ca80d61f788460678d0e3a7cefa39d8f4a48a917a7dd9a2e3a5c32a03581663a54d0f083819e34389cd0f1cdba0ca87de72583c63a78836212884e1468b82090815e0e286360c496553a7c3c60ca8e9e0e296b13a7c32a0f19c963b38fda3a74ecf0ca87de0b58e9f0e296ad0f1c32a7258dba08380d63a78f2e212884e315869227382ca93e8e7e553983260382a631a8eb603981420b982de5ed97028df8c2a1dd972690681220f19d953a7c32a3a798313b1cfda7274eab2c68c853a7c32a72587de2e282d660b4e973739f36))) (q (q (ReplayFast.packedGroup 6 0x9caa8622714857007885221596f654f837e4fd48570f58e7a3be95562f4a35e40488b25bb48533879561212c34ea149a42196883274688324c8877a1dd834e88e87c613084ce20f802a207801e211d6d20e2951520fcbd67b28c4e20caa1e1968f1e3fe883e3f2a54e96d8e3e31da3ee313801e9d8aa06271483f9b7909e9aa483ba6e82c120dc1f66eb443300288c61309e9ea5586fa1bd86f22d68b6a15d85722f6848d0c9ea1e0c941e703f81e610c482f35b9bdd131c58615f83f2131482b1de8d950f3c00a0f3443332a84311f7c00a20a47cf686a42e57147cb13a819d1eed4a6527921e52847b72378565121d48a52e94b612194bd1ebd4ba52d8e0a52f440701e84051e6ce4a0a4478b970a9523df477330a8c1290697da9d689523e2472f1cb94a2200948d1cbc81e1cb47370ce833e79e472f1eb9525120cb963b0a3050bbea1e0c882ee47684ca12046b30e886b1121ce7a12147275b8881e58b471f22c889659b470ba5d84d11bac00aa7d46db304a3ad176c8fe17646bb02788221ae40bb23680b91aec7fa6f546b358095b24f6a466591469310488b282c45c3170952119dd6de227964119ad13a2cc45db4508c9288245c3534a33652d459f25d96cd0d2caea0d2416b2918169156cb3e1e645373c08885146c91e2ce43472ba8345138cfda2fa40b315080b1136c00a156418f002818d091c2461f344d3002872d123ca8a26f441f002aab90f2c836260405f170805d07ac1f203f81e90efcf2613443af0c487fa18e43a39fa842a0bca4510cace425b595fa56a96b63868d99053cc6246ea8d213684d6a03814e2a78ca200586ba26942d748ea54909beaea135a80e09b42bb22c9631090c89e22995e906cc09e5c141a72ed968105cc6be6b1414b7efa1922d0a1a104fc3be0ee8b264cf413b9819235040cdce3108f51035ce6639d814a04640b304f81a5002c17202c800a0ca80d60ae801e04681023158f062128836213a7da0e881b2043a73e93282ca090a7663de82ae04ea39e349a6ca38f410300281720ae81020b541333ae8131040c17202c800a6ce807e0eb8172211882e02c82ba0ca80d600287de007811a0309aea6ce81022768dce0f2837263d853664843cb39d96620f296950a2ceba0a243af05c80b20029b3a0ca99360dc96a90c7c97271f42bb05c80b200282836ce81af0a081ae56142830dd82370dc93d106bc38a508417308d80b200282820ca80d60c7a75228281ae0ae877e315a3ea107817201b809ea5a8e0e6808c862c1990e0dc967908dc282217800a03582350a0c2821f680b10a0c0b20a0809e0e1c3725a0428302c80d60a080b2027831e64480d66ba800a1eaab32a1780b20ca87de0e18f2e3158f06214a3c604389ce2e6a4ca8dd8f7a2928e6682d830a0eb809e5a086fe16743af02796766de9c2e0de9c1d0e1c09e71596824539c3e7098e760dec2a23ae82e6264431f16c80b20278dd906bc06e924877d040c9ce39d8b8268b9f768d0922648d989d02cc1ae02c810200282d7007848d02cd7fe035800a040877eacc80b108de42a1df41af6158236040800a01b82d66cea8ee06c831e06b940e4fe93f24f89b5a4fd41b33cb884e27341af040800a01b82d6a3b9b3a035831e4538eba0de97e25c18c166d081ae06c977e18f983d0dec1025e7431f04082d608d832a03588325ce89ce2e08e7a08184be2eca2310b5c00a04082d6217831e13842d700280d60b593fea6591ae39742d7035800a46b893e5ff423761587360ca84ea0678102002806e08d9b3aa3b82d62198aa29f6837a68381664a293e24fd84b61e8437b04080d69d482ca315a4fa95e891e32c866a55542d708d87360ca84ea0679406035800aa2c8e0e0ca84eaa3284be56588ce040806ea3b9b3a0599f065c1914e0b588ae28697750b5c37a616983606c82d50decaee60d423716c97fe0e180d600284ea04088560ca886a31582365c1434b25c8bbe26c8379040c3ae040884aa7e434725c8c360d14103035834a6baa7521cd800a0ca87de146882e211811a12f985a040a73e2c18c0e3228b9699541036158e7660498365f8897228c8aea3bf81010d2c3ae0d284a5146d7fea6583ad128cc6e612955a60e98162c88c362f182de25c82890ebd706035800a0eb8c5632184a22c18f06214810e0caa34a932a4e9128c0d60eba3c22e3883e0028f062148c5604387b621287360ca84e20678f2e273a34a19c862a35f93fe1c781667a843af035873600284a25c19aea9d49b3a46bab325ff8cee61698460eb8eba45344a35c1800a6ce8d825ff4423243878a2d48c810f1c2e63ae8b650ebcfe64e28d4a17642d740f895e2ac42bb027990a0dc96750a2ca3226c8aea460913e29641632ef8d5d040cc42acd8a59002c32a03587de040800a0a281626ba801e04680c22c882d60ae8c56212883621380929cf851a2e08ae6090816e0ab83ae25ca69e45d917e452907a89a83c6a9943af7229c6e6f88c6a28c8312) (ReplayFast.packedGroup 6 0x264406301780066ce8062548838a619406320c814600188ca6cda33e0e8a3b62e682f2256878206f805e3f58bae6ce83563028c4e31ca68604688ea39d80620708ad28af838a815981e35489b90d5c05e20c814600188ca6cda33e0e8a3b62e682f2256878206f8fd66ce83220be811a070830f0e2985d070d4129a9a45d018d8329859b95017c0068cf814623283a26ce8062a17805d018c06200188ca20c895a3f5a3b60b681468cf83a26ce886a08681c257f869259041c301880062328832256a3b60bc8bae6cd81c23028c4e31ca68604688ea39d8bc2a2b8ad1070c83205180062329b368cf83a28ed8b9a0bc878206f80620c882fa04681c257e42fb0c98d0627141c31278aa506fe9aa91588eaa9f87c61bd83f1018c0066ce96d5003ceb63f6a659001c14620c878e0018662124800e007811a009806212a811a0dc99ca4879891018d5b200780621db86ae5664063007811a01882f9009d716009400f00388320018662124801e04681be230876e2568fd6070830e37895de0a88c3e3ad8b1e95d430f04686ae0aa829a4cb42ab0dc98d1070cea261682ca30e985e07096f20e49709070c1c25e8977a0a98e8222e9fed070cc3a3ad8aa616a86e106fc006007811a0038832198849206f843a0a88bc62c881c231a83720a68be263798ba3afa0c222190d64378fd635e906244a9aea2d2830627499250a6ceb66f941c30dc98e66599b263aea45e35b8fd66ba992d06fd85a007811a06f81c25bd96ee2179709070c01e04698563be8e763f68aa68d7885506fd8665e097125f3aaaa43491f6082400f001801e046883219884921a58c3e00388c21db895a3f5802a1c984ce06e962a5b6855a0ab8eb695d41bb04686ae579854a589400f00188321988492007811a0f5800620c86621248696007811a2c88c6e0c3800e58096e259196daa7988aeaaaa6ba2f090de436908244a923e0d589ae06a81c25ae8b062b68ad63838c0a8d18fa1003c00620c86621248696007811a003921e59095fe1678805003c30e31b8b225b796064ad92b2592a68a39d8bc222ba4620ba90d643790d2438918a35e908247da4320d59f4e9f082aa0a681c206f81ba35a800d1a5c01e54a953655888ba1a5454b22e8aa5124c8ce3fe8959001c54a124838a124854a001a3221db837250b8ae2506449315280068c8876e12493f250294124f8940e20f93ed152c0068c8876e55584ca167854a00a46af04682ca97244cb4f793da4f584ca153cfda01a454b0dd84cf55c881e56344cb4ee881e4f643d75648866055432b4f6894e4f542fb56b95b62a995b1086c62657e420b6da8b7e984419729d82f9017c32a4534007051800621b88ce251a752046805e014838a251a752046886e0dd8157564958e2a99589017c696009805e0f5837e5c48aa65c2405f50393f64fb940a2179411014c0520dc815650b921e50940534f793da2a993d5013d7a65e88aa65ea40271c09735001c14620c895e2148956113a75200980061bda79e90d87c693ea89a32184ca1508122364820a12984ce266833e7629e4a0868981009c6f214f87c5001c04e2148956113814620c80069fba80610aa8b2004802612984ce2668736065a25601440070138852255a752046844e051883201784a600184cf1ab83721674007014a25693e80069a1899a1508735014cd929c68d960dd8981001e75213aa4e2364876a93e8bde080a68632285420148005017c04e2148956113895e1b0814620c878e13a891e3e48f1ea26a54e3f287de314a4369a18b963b2a2fa150a94232288be89d8c8e364805e152854e08484ce20990fa46a8fed153cd921e6823620a454b364940608483d6133cf363cea08a889846278b405f4ce899a80a8f3e1cd83d5013c852255a752046895e20caa1e05184ea11181129f795a6895876a93e8bde56080fe303a4369a18c8a1f7a2fa1bc84cea50a9320138d2e15280061ab859e0dc837e9c19409001c05e00194861cd8901001c0060f5454b8fba54d0fce4563148d9244587161bc83ee0fca2fe27d87c6269854e1528a9d214c832051895a3fe846e3f5898221489bf0e2887d214d8562148993555985a5dd885e453498345393d252095162219519257c1461e0405f83da01a7dea21e0179f35254cca61ad486b4ef93de4ed88b221a91b5253d3be4f793b654288b22a9493f19184c220c82ee1bc811a15d8c3a37088d923bceb64dd48db3ad8efa3f68e7651748b70ba88b68eaa401221e0c222c886b997a475201c2ea201a401219d57622c956d217e0c222c90da48fa4bd215c8ba5d6484b207802920fcbd234243271c487161bca4362d6403700f802600580360c94433072a802a5b43f707581cea1683f6a7842ef1918431051c34e2f5a3ce0d39336690834e380801e21293221de877620ca23a1f184c2133883e0518856144414720ca23a1f184c2133883e27d8bd67b2801e313865a0c89b364b1a3b66b78f220bc82ee9c4a3a605183e2)) (q (ReplayFast.packedGroup 6 0x709855078d23e1148739070c76e129914e227a3362a9923e04691924368c4e62aa58e25881c2993a64a3728dc61c4a789070d286552898e1ed41bf22a889e5bd41373fe89461db843e29081c206f81d6078977e1648135078c76e07897c65de888655641e31db8991075c036229975906fc43e5f381be5e0404f00181d600281e2a0c84da002a752256811a3a8886e238804e07a97ea61897ca224970d07ad7e21fd856d078d85a00181d63fe97e261798565e787f60028e7a041811a2f58c4e7b2a62e50195560df88ee5c191fa1eda356990a70a076e8c23d141d70028a42075a1820739859075c9463fe985a290800a5f881ce85a985e2299775073d7e21fd979d072c0365d688a65f341c310f975e5eb81bf00d8145065cf3a78b4147104813782c913a9fba7ea83fa18616f9f61030d7ca5eb87f65e1402744ea7ee9fa8026844403700d889622c97ed00dd75e2279781009e1aa16f9f65001c006009866220c8036230805500dc03604d80063c4814620c87821bea3f2622972900dc136399800600986620838f12a328f2e05188321e384ea24787821b08e921c686fa1c5811a7a7803652c8dd2315a28e9cfab1e256a3ce3218d923708dde21b8b8e2ee8ae602b8572098911629c840e20990f643e908646a8196030833a2d3916a45d8d7a434914a47e81be0708fea19e837257f96429aea461070d14e372a7c25a541bf9c69f8e1179fc5065c39a0e781966daa87e03e8eea47b8dc9065d7c660a98663af84a104dc00604d89469cb413700180261988832015cffe25640270018f1220c80561db813625089561f794b2009a2fa3a387c6a0895f504dc0561db800605188323158ffe51894b28e8871a1be87167a7a3ce321a4fa283844611baa7229c842a9fa81ca0889406017c33e0ce8e4a796846675d4057001883225788c201589560098c56a14ab1e37a85463a986aa1f1405725788c220c895a00dcffe001402720ca3a2a428f7d001c83200188c626a855e13086461f181be001864620c84c223187c600d86f215c814626a80261db857601781361a88056367819607a81f2063a8fe38d4197051846e20c800623184c21f1864615789aa06581bf12498da06f86a21bc8cf20cc857215daa3aa168d9e35581da38d41bf20c8006191849223184c263687c626a814625793961a987521819f5207583f6073a85aaa1a9e29f3840610d419720c800623184c21f18646051802600d876e1a886f215c8576017813609180562e1a895015c4c223ca8b6a3f818e109403700d802620c800623184c21f1864605187828cf93961d6875238386067d48056046819625640cb16780c9065cfd6032810a2bd80f299f410b3789869032d55e5b696e29b5962900dc0260018646130883226a88c605180368cf83226cd87820ef9ade9bf81ea330818ea3f8e3623c40776d586ae617406358b86ae5584037009883200188c613087c619181462568fd600d876e4e5875a1d48e0e1819f52015806201d823a1aba67901dc11a01d8e1e1ab82a9018c11a018807655686ae58940772f09299015cb2e2f58e022b18055018d5621c9802900dc006231864620c895a3f5802613087c619f81461e080360188a0208f970a22d97c5018c2ee046883223184c21f186462568fd624f81c20df838a5c4405f18386063558d9e032a80238da27e07240370518782231864620c895a3f584c21f1867e00d958a5b788b6590403720c88c613087c624f95924f78376558402700188c620c84c219189aa0519b3a3c78ffa155863e8c8a54e3f280361e080fe3b08e2618283ce10ca365001c0068ed82f26b78832232aa1e6cea33e051878e017844e2568fd61e0806200781e2a16a4c204683ee009858630f8dc201d99ce672999a917407756c95ae23695b5018c006017844e6ce81461e395aa01d811a00999ca11f844e01d811a487806101de33e05188ca20c87828ed8b9a0c88e0262a832606582f9018c1466ce8449017c0068ed82f22e69b3623281468cf83a26ce88320178956198a7523208c8a046a4369a1a3a60a3854214f88ea2c081221e08d921bd9dca018807604281be3e58af69c19aca49e80e277541bf8fe899a1cd97ca22c977d042d5260e2986901dd2f2046835639da8d60c3a705018cd9216796ce26680621cd955d018ce7625d8d9280a405f001a3b60bc8b9a6cd81aa6b78832232aa1e051a33e0e89b3a2568fd61e0805e018801ea1781e2a16a3b293083ee161a2dea2f9116034810a01d8ba61349e4e19f97ca164955ea1fa815018c05e001a33e05188ca20c895a3f59b3a01886b2260838a61640635498e2a61a405f001a33e05188ca20c895a1e08fd68ed82f22e69adea8783a26cd9b3a0178062007a85e078a85a8eca4c20fb85868b79116095810a01d92de793888a1b788860d597c5018c05e001a33e05188ca20c895a1e08fd68ed82f22e69b360e8832206f80620be83564c488863b597c50becc4e0be4357046829a) (ReplayFast.packedGroup 6 0x8d583e299081d9017c0520d3a852014834e3808c4e2f59a424c8877a1dd800a001a23a7b2a62e5f8805e01893361a0a63661a98661fd8e7a9bd8bd23ae8b6e86b971298f91fa00d8c42430856660ca34e0a58995018cbd6313a62e7b28b2e0029b3a3fe806e3f18fca12082b6abf8c2e36b8abe29aa3ee29b83e6999405f1a0800a556955e6d687f654aa1ae6cea7fd014d72a009c062009805201781360e296ce1db914e3ff8c5610f81562278376561a3ce024a4fa28384465a58d6e03a8065055c00659841375448026014876e018805e45393d22f48eb63ff8c5610f82e68f38092a14a4fa2b98a0e046844653c8d6e03ba48a4b594fa2bf9505017c026014806204d838a009805201796d504dc05e54640630098052001806250195565f898560388ffe315876e10f837e4539706227a3ce024a4fa2838446a1f80677868942239862677d40630098052617805f3ff8c561db843e90ea7da681841e250a4fa1c5aa71014c052009884e10f800601789422558646315a3ce024a85293e8a0e04682ca048806233f985670180669869625019c7f20ab9da1018c43e048806201981360498f8e69f8cbe2299fe9049c2ae04941373069b56049c7f29dc9da21189fd9019c0663ad882e9039af1019c156536406310f8122a1f95565e7940603882a6769405f00980620178ffe10f878208e80660dd838a56240673ff843e1e0823a50983724f5405f10f87820098ffe08e8062213800601780660b48215019c43e1e087f23ff8c5610fa852256a4fa046875e9dc83c2a9c405f3ff8c5610f87828f38092a14895a93e8a0e04682ca1d78122a9c83c21e2805e9dc9af1018c43e1e080263ff823a12940530098ff604d402710f8006009805225089561918126019876e1c39b3a34f8062545838a5b89646580859e090a215019e75204d811a0029c0a032838a54794a29c187f201941270098052255a7520468646250800a00181261db81ae6ce81ce07a838a200859e87786769a29ab507ac32a546829a54441cf08f838a59b821a0ae95ed051c7624f4412710f802601481260018956051880201aa752046800a1ab859e0e287b9051e752046800a06e86ae0a89af60039af9049c956013406301894d5014c0260148845018c38a59a40530888026002800601880521db88d204981462009d1a01a4147234800a051895906ee62a212960d051c76e3f5802a207838a58341271328146200806a3f5823a08c4053018802608880520738126136838a2b288029d4811a0418341049c05207a96ce009822201880060498052073880207a894621f96d604192a64aa811a06e856507ac38a00941e3227a169073c052001802601881ce13681e9073c052009838a00180260888062049805207a815625196664a3929215981ba487811906ec3ee005800a2f58c4e07341570e2966d014c026088806205584da002a752256811a21b8051055c0060098222018812653388020028fd6251815608d942206e93d652d927249d85c222782e6159923e85a83ee436a066110aab506ec026200800a041811a2f58c4e62a89624f481ba495856600583ee073c90620e41bb227a3360b9a64a078a169055d52252f927e4a093de3aea45e04e811a399a2fe0af8372159942d049cc4a0028126055880201a8fd69d484da256811a21b81ba2a9837663798ca35c9cda98982ae2dda6e906ec37663998d24329965055c00a073a752136895a046886e0558aa60dd98f9055c37664041270028146200806a3f5a752256811a3a89b1221b84861ee8682971812686e414752394da534881e1534063009822200181461db820e200806a3f5823a091838a200806a3f5800a095886e9d4811a01881ba05542570a08fda0a1825657f428356496062288257189a169091c232132423b00284ad08cc23a3f6823108ec37250b420f00281ce9d4895a04686ae21b9afa2a99af5073cfd608e8029051c222009800a10f800605181ce0918802083886e244a752189866a046a0ae0e284125928e0a5904247083886e9d4811a0e2821b59b8aa659941cf05181ce002843e08f8802083886e244a75219a811a0ca82a21eb841282b9f921c4a79e808845a91f9dd1051c00a3f589460518802260914e0e2821a85a82421c79605051c94608f81460e29631051c23e0e2843e57b966e08688b2051423f4f094aa53694d2217947908ec81e6bc42230a0802507ac38a0dd9579073c43e1e040270018026250895619181c22df9856070a752046843e12981ce1db81ea34f81ca83782225e084125f341cf9d4800a10f8ea20b2a77a908a4fa3648122a1f9e2a803a1fe88b8302073a8a9009c0260708b7d04dc43e013c9ea1e0402704d8026136820e21b88e2617a75204685122a99859009c136013876e10f800629081c2083886e244a752009811a82f84125f197ce088caa6164420f002895907ad7e655097ea5fb975e21797ad070db3a129413701380062518ffa04d97e2617985a)))) (q (q (q (ReplayFast.packedGroup 6 0x76d7e21fb979d073e062a039ed1072e7bea03884106fe7be8c6884106be29e1ca418f48585e5042c5d61748d3900dc1ca00d97ad032d14e98d97e1030e28e30281d902ac31e72740a323d95f901dcc56024a4fa2c640630dc962100bc02e07d8b0d017cfd63fe8029009e70654440070098006007834d001c05e672805e009801e046800a198800656a972a0a880623158ffe01586228a3a73e0dc80666ce823a239999a67099b69a7916a8da99c695299d1019d88261f8d961a79885018c02601780065ca95aa0dc801e04680626ba8066673829a67440676ce84726238d9606b40633f59aae67340070178006669405f009801e046805e01d806203282a201983121db800a19880a23158ffe0158622030a28e9cf8372726914e0b983b66499c8a71b88e63c08ebe1b582d5028c0ca2f182a201983121db800a198818e02a81be028895a0dc9c9a0739bb673a8ebe04241cf0a8831230f8b223bf9c7a0eda69e2f882e645aa85e3389b9d028c76e1988fd62519cde00280a106fdb3a0dc9955063c2a20c4876e007800a1989aea8a3a4563f589463fe8c0a076818e0289bb673a81ce73040a30a89ce2028914d063dca66e49caa028cefe200889e02887127f340cb5b380670c4876e2c88bc20198c563ff862202480c28a3a73e2b9811e0dc80ca0638d6e922418f4538b222f080ca3ff8c569cfa28e0028662015818e3c09c6a64886d623990d6830418f315a28e72040cb315a28e1889c6245380ee1888c568a3a9ae8f380922838ae62e68ffe9cf800a19880560018eba0b980ca27c84da64c411f30f96aa5a5838e5ad410b2c882e604283b6723992a3c0a85e2399c7283086d6435410b719993e03ba85e0c19c926c79051019c10a0a8876e19881be075806602a914e0b99c9e0ed9c7d02ac00a2c4818a09c827a02a9ea604783ee06398a679340670a6806606b41d70079aea8a3a4563f58c0a076914e6ab81d672741db2c59dde122a5a1075daae0c49ce672e81cf3c084b106fc2a26ce8ffa6ba9a9a0dc8d9606b98e264f992a06ec2e60ed41af6c9914d042c76e042859e9a29ab65b4410b3fe9aea6a696d24538e765a580525aa406361580761db805e009801e0468b222f080623158ffe024a28e9cf8ae6a1f95560309b6a45382e660480ee03ec9f260d40cb21b891a2448e428dd84121d290d247d8eea3998f7e1b68dde0d784e69faa0a2839859a82e40c38f380922838b8e3ff8c561db800a19880069f68f061079a06a43871616b91160988571014c0527dd406361695560188b7e6da801e0468c3a39d8efe082938a47e896e8d58f4237080c2a1f8a966178aa699381bea1780f9030d556007811a8a38c126178aa60d59ae206f4063007811a3fe9aea6a6a87e6168e764539826604806297640770178026007811a198878211c80c201d80ca3158ffe18880928a3823a2b996ce0dc8d96649a48a64e40cb04680ca6d3800a1fc86ae00a83723f5823a658407706b80c21e0847200782ca046800a01d8ffe8f3809208e8a0e0dc810a6314077007811a0a882ca0028ea206e9b52046829a01d41bb1fc8e7e7f841af030801e046878211c82ca00280ca8f380922839622042c7f20aba7727ec845e7f640cb16780ca2008069030d8561e0801e0b29556007811a11c800a0308c563ff8056188a3ce024a28e9cf9dce234875e283a87e390810a0a9979d042dfba7fd9f96168a005030c472007811a3a88b7e0428d92a1f80c25e98e7e0a9a009042c4722df801e0469aea8a3894630ca42203097a60e48109030cefe5e787f6202406735b9c81018c74e47e405f009801e046800601797e27018c3e1db801e00180623158ffe188a3ce024a28e9cf8a0e20b806659882a20dc80c2399a72693140c33ff8c569cf80fe8f380922838b9a2e58b9200286620018f7e1b68f823c298f6136835e390a7ea0938d62a45a245019c00a3ff9dce3158bc230f876e2c8ab0e107a90e1c68dc201982a203040631db80060188157055882e06b914e6c99c0906bd66e4879669055daea3f596620a8914e9bb9c09018c76e0019b3a3fe9aea01840c355e9632595873e594965a31b82ea0a2406320b96620dc98fe6c998d5017c026007811a002866200180621e082ca11c805e3158ffe188a3ce024a28e08e9dce28380c2019882e9eb8d95030c5a617740677fd873e0dc8651017c01e002805e70486ae6bd405f007805e0029c0a04686ae0a69af9018c0065f84053907a7c1009c0260d3a852009834e3809a424c8877a1dd8066014800601880c21fc933600a413759196423f69649030db7658c9b7294e9b6d019c0260d3a852009834e3809a424c8877a014800601880661fc933601a40671cc805e9d48fd600a838a1cb405f06e9669009c05200995aa0e29449014c0520d3877601793f6a14877654f97c62f492ca00197ae4b3834e3808c4e2f59a4219693221de800a5f280c20188e7a5f39b6a0df90123f693765bd81d647e8566) (ReplayFast.packedGroup 6 0x71e9c9a0a881b905cc01e0d382861db800600a882204199ca001802a208810645396ce0dc888605c99550b1d6d64539ce69859ce10aec2ba82084fe85542bb14c850e81042b705ba6950abc82e70142ab0aaa06a2a4a1710aac2aa145853286642ab8208526816429b10fa87e615428f13c9db50a2c0061d540bf9f780bd0a1c00600a882201a41cb00181ca00a402f1b0802d0a0c6c2205805d09ec27a13f85c909ee0721429e99071c1c665642578709be9088d3ca057897d079c00a8e241c315d884200a4167001802a33283ba0ec8cae37e8841031c062059979d018c0c65888062631800600aa7526cf81c23158092518a4fa6bc9b225e787fa0c483a60e29b19070c00600a9b526cf96220649b565e786c620884e26d3419301898c66ce80c5018c0625e741670279b0a001802a3ff805e2089b51045cc9e6cc410b00288fe8d840ff00883ba98340bf10a893a10b80be24988422a08275034c52e81040c76c2809e5e740af6158bd6241955600894064b9857a617837e5c1a9aa91587b660d981206d977500fc03e99381c2617403f61682e62f48e6639e8e765e79846002803e5ff800600a87fe0078dc65018296011982626189360c19022483a4961dea87d011ca4e0598dce081819e7bc403f39d984639982e62f4891e371a02e0a5896e0e5803e38094060c18b062c48b1641798366099a5a604403f00897fea6597060e59406a17983600288723ae87324b980d200f88621bb8d4a5e798462cb8bd6a76a9a63138e029d4982625e98124008c4203b972a34a80463998dc680b91f20afa5de3278ca29308fba3ec80c602b81fe099806d011d10a2db403f3cb8c568a3981200f985e3fc810e107a7526a68e0e39998462d1982500fc9b203b80da0b98bd28cda632992a64e37b923e4908ce62798b222fc8b2a436915e3a18aaa37291e6386a2b6351403322782e63aea33648f90da1d0867e98c979e002924a444a64e39987320a584d200c87865ff870a125802a1f8863250183028bf8dc66168e6e3159e028a3904d00ce64e0b9a6325e7a64a1dea87e3718bde8f39859008c032008402f2058069008dace00880063318caa381a79a00b89620029a960424023001802e008803e011801e064404700b8cc632a8c5a09e40336ea802f6b0802e00c939100bc046045802e4da803203f8cc632a8c524e88afe37e8006106402f00b81e60458cce32a80323a68cc64d18df60018ffa4c3a231079c116079936a00bc0322a3802e6ce9351079c0323318caa07982220018dfa4e842234dc936d079cfd24d541174d48caa00c8a4e3318df60028cce3a680fe008896a259803e001802a4c3a20204584de85784f2142a1a27cba7a6066411732a80322938cc637d8cd604581e663641170018a4e0028caa008ab0a0a08109011c032787938d00cd2ee00c80fe0118afe09598da0a1925e3ff828900cc37600c92fd011c256636803220d8116325885a17e85ee0119db24be809e4af4047002802200f800600a8ffe064827d00cdace001802a095811603f8022331804600f8cba32a80320028c563ffa73e5188c8628582c6064a8122bf931a38e827e37f866e088846a16d87364bb427f09f8b3500bc0fe3338cd62598caa28fa27e182802d095d2ee0958c5641542570279351045c1164da8c62008803e4bb809e4d4800641598da06482550a2c0fe315800a29380223318cce00f8caa001a73e37f819a3dfa11604241172938fd603f8962008803e00c93863158c7a4d889724bb809e4d4800600aa73e066816e49b811668f92a90a1d25202792590a0c92e102427f21eaa767b7427b37e99b9042c02a331803e01ba7be04284dd09cc6ce15f8029095c0fe258896aa6d423308c9ab2844850e869423f06f802901bc58269b802b5d28b82095a0f2698802a21299e500ae0f200a82565d2809e688aace0279a223fe800a6988b823a8827e883837220795bd00ae0f2095974a2e09a6201b802a212827a20098968cf99dd01bc23e095974a0279a2201b8272a3b989909cd74a0279b3a688423f095974a0279a221cca0f209e827283c974a0279a22095873209e82822e0813208f42836ce989509eda622e0802a21288020a099e9095c2565d29a5e09e82830279a220a095c267c82863ac8eb66828ffaa284287273823e2e0a45d0a0c23e2738e762f08b823ae8ee60a08eba027823e68b8bc22c889ce6888b8247d91fa8da8d7a9009bba7dd87ce90b956a38395ca8eda8620b69b1e5734283027823e68b89ce688828247e8d7a7dd87ce90b95ca11e95e10a0ceba273823e39d8bc22e08ee509ec23e2cf89ce2e0a4aaad242736ce98ad095d74a027876e68842470028491090cffa6a6423f08f82420079bb1090d46a575838a5d2423f08f809e5d1423f0469a2108cdab213c85268584223ac98222823850e812422313f8532858421b6f4809e5f942174d3809e4b9420f1439f3d082c4f207dde562d09eb107ac5221429f9a2d0a101)) (q (ReplayFast.packedGroup 6 0xd82261e486564fe41cf851a11a1e497e1038c11a07d80e279a9f0276081bb0ce83021e59541038c11a0018b4279e9e5e75d9e661e481ba79b8eda27899ca5999be20388a1e2c594d106ecd928ba819b8958dfd059c00600293268a78f2e00a894625099ee1c187161bc801602186023df811a059a91a058c6d2058817307a820a7b3416700188c68db83c9058c6d285b832e86c84f67e8a12e0cd8e6d055e12214381561e4a11e115a095055c156115a09d055e212852850e8734137143a105044c262044819904bc76e00280063ff99ed04ae16e0cb852a7f7a1e62d0a201047c2a2138402300884c5041c0221ed40fb0088565030c02204b40bf0088d2902ac0222e840a3008a5f501fc022476407b008911d019c02293040630088a29014c022388404b008a3ed010c022012400f007800a04680521958666018800e02a804201782a201e806671a9cbe67180ee3649cb61388d6e72e9e0609a8091019c052199807e67480aa720807a018801e0468656003804201782a20028d920199ce23cb8e7635ba1fa3ab9fd901fc07a018801e0468052195800e010805e0a88e1a01984e26b1407b001802a01887fa208801e0468052195800e010805e0a880aa30f86660199c6a72f9cba72d99c66fc8d6e3158ffe3ada3a2399a4c5019c062007811a0148656003804201782a202a86660198e1a72099d27399ce235b86221a79ca1019daa26b1997e6b28d6e188869e6aa405f02896d5010c0aa01486560038e420188666007811a001802a0178822364806656a96d25b396960248d6e0998041019c666364800600a8822007800a01e80921888ffe7738266019804101ecd926739c7e04080ee010825e789405f02a8052195800e3908062199801e046800a364a1f601e805e7bd8266097a1ee78389e6720969671f9c7a3f68129017c00a1998d9287d800600a816e017a69501ec00a1998d9287d800600a809218882660ad9ef5019c00600a87fa0cfa6960dc9f1625c8d965189bdd010c33e7c8400f0148666007800e91580c1003e85e018806600180522c180920078666a178062046802a622807e00399220dc9695003cc3e35b800e5b489762088041003c2a20038439018c0521998656001985e02a80be018807a2c1a85e0248d920a68b7e12f820688a894a884970622e977501ec06202f80aa61780521998656007811a002800600a80fa0248ffe364829a09997760419856604982601e9835041df2687f853a04140fb014865601880be02a985e199800612f820603e4107604982660d8e1a0d140fb3908d920a6a2229f9977502fc052199972902ac0522559ae9018c052017c9566a64053014985e014801e0d3972a014801e04680060179aea8a3a4563ff8c3212f98562369859017c0520a6801e0d38d92018811a2c8800a001802a6159556a3998123ad80ee02a80921888b06017982660d82fe1a740ab6158b7e616825230e8e76236979e8678dc21c582a9018c0520a6801e0d3811a2c8800600a861a5dd9856555a8e660486be3ad80ee5c182de01780922df985a30e804214988d9017cae62c180f9014c01e0d3811a002800600a80528f3809218880562f78ae62c1805e02a8372018861a239992264d8d9692240630028052015801e04686223ffa3ce2f7834e36480922c1805e02a83720a8800600a80be0189936a6b94621af9fba4c981cd018c11a0dc82a2001802a05b817220587fa018876e45382e60ed9bde232992102fdc9a71e9cb605b80ee05840ab04796cd019d6d60dc995d017c00a01480560078ffe8f38bde18880922c1834e046800600a95aa0a8837201994621af823a239826e02f99c267499b69a7916a439915214d8aae6684053014805e007834e673405f014805e5b4407b3868349017c05e6ba800a007811a0a8807a014834e02a405f007811a01e805e014801e0d3810600282a202a800600a82822519cde6d4876e45381d60dc8156656a4f234f86926b24107001802a1869aca1af843902ac006081802a36481020aaa29e4c980aa7fd41037378d6e71f407b01496d20089a9a251801e0d3a4560028166040813605481062c4800a001802a061898a951807a9b49e4e17ca36d04dc02210d81079308439040c0226a68946007834e9158d922c4800a059800600a93260b2a79e1bd9ea61db843629c8276445a4c20dc87fa42c87c663f405f7398053007811a001802a208810604d805e06e8e760408c1a0a8876e59296b23738d4e3f59aea01496a1040ce76001802a90c917e8d0907a489810272841bb007834e046800a001802a5b79caa0a8837205b99661af9ad618681737ec9a3a7b1405f6a68fd6017876e0b14137007834e6744103208a7562ff8101041c00600a8822007834e0468106672801e04681723f5800a001802a208810604d876e08e86ae4cb962504dcfd66a69aea001802a208810606e81366e49b8a0dc80ee05b98de058a85e6e741bb3f59a9a6ba800600a882204196ce) (ReplayFast.packedGroup 6 0xbc02633ba9fa315a28e031805e6449c5a5ff9c26a178eb601a802e70f87f200a9bce899a33e3098a1245388b23e881324908cea457a9da9649c31017c09e61797066048eb6a179836555805e33aa9da6098d225dda4f266580c9017e85e60d8eb631a8e7e03c82a60508e1a0b99776665914d00fc026218900216c8cee00f804739a9c5900fc1a63ad9aea6a6803200fa45e5ff403f02798268e0981100ce75233a402700c8fd600f8026011838a003800600a805e20887fa54594ce5188761017c006067802a088800a017a852001802a08894fa002819e017807604682a2798a6be7ba89724c594f101dcc56001802a0028f7e1e78e665338312a14811a0a8856a776405f53e8206acf9515011c00e0018026067802a088803e3f5800a4f496aa9d4811a0118c560dd9586518a4fa598969677387fa2ae40474f496d22088045009c026167a8523f58c52320803e28280261678b9a01796b62bf8091017c02600393d2167803e001802a01787fa01d405f00380264f4803e167805e01dd662518887d017c03e001802a0038fd600993d205796ce89596965b5859e314800a0c481b618d95fa031876e4538376227958623984da0d88c867b985625d040273f5a256314803e003800600a800a0dc838a3208c869d49422498951a49a802653c95122ee8afe282946254194ce1fe805e453876e03182ca1dd8a0e5128122049405f3c0831226c82a230f8b223ad8c6a0b98b5e227912a466905245aa41605083064918a3628e8b4a1a3868a33e80de036900a3e9403f00394066178fd600298562df803e8958936129a3ce518a85202497e2075977623989d613685d20d38a0ea1f812277a9e1a1e59e0500fc00e129800e001819e00a82226098b7e3158fd6247800a518a85293e80765f88a526049dce28589725dd86e68094033003805e617803203595566168efa31a9406001802a002985600f80c6206880a23b8e7a011984647d91fa6098bd6380a356915a9aa2b98f4a60498362f9876626c972a2d78776453403f6168efa501800600a80ea48f914648980ae5f8876e453803e0d992065dda29293b877a60d972a40f808903aceb66169406001802a002919244d803e453a33e8dfa7c65f8830a1ff90ea5dd877607c80465ca9836022d82691a808902bd85a001802a1ffa8a6340982602b984500fceb661692e6001802a002803e2dba6125f88dc661188ca0c89b368ed9ade0af8bd6313829e96a82f203e80fe5dd88b29e540d700384a5022e4566044033003808a003985e00c80c6555800600a97e2076a63645384a63ff800600288d608ea37e9f1a01283286da8a982b100cd5563158ffe001891e3c38a526158bc602297e21dba4fa45389368cd82e600ca525022d462129405f001802a00b805e02280d6394946226f40d700395165188145022c0c6003800600a800a022951654694ce3ff8c563c383121fe93d25448a0a0a88eb67f9863a9e89482950813607aa141022c0c602283760358ffe39440d7001802a1fe815e003800a7bf819e895868678580d65b480e671f40d7001802a1fe800a003815e7bf819e89586867858c521718f0e1f08a0aa7fa1427f984b60a895fa5619696237877a1db80ea07d959d022c38a598405f001802a00b80c6041800e01793d253380d650895128ed8b9a0018322232800e546802a2088f2e047811a313a7520a7800600a800a255832662a823e022a7bd035c00e08d405f26f8e563be800e002800600a88223cb8046312838a4a996625aa88ca1db9b368eda45606a8b9a5b3a6ba5a5a9aa2f296b64d2805e03e877a035822a56a410704189be0038145041c00600a802e03181e21db914e0c4800600a88220039266546889e184a476520923a041a356a2987e654480d653e41e3001802a00b80c61db914e0c4882207888e61848e55078c00600a802e031877a00288221db914e07d89560e295aa5b5862e07841f7877838a22796d507ac00600a827e09e864e00441d72bf8b0a60d81b660441cf85b8cd213e9eae87941bb0d3817313a83d9059c12a08ca10e3b6850e86841634f095a203a965104de91a1ec412f33f89f904ac12a04da19904ac4f2149a155038c11a04a8162148852600ddf127cb8b4279c40171b4817285b832e13d9fa22d0a12d004c00647480060388012001812e0028016a468035058c14a14e9ecd04bc166002812e1bca4363ffa3a104bc16604b800a00183fe0fe8772329801a1ad9329004c16600280060048f121f187d21bc8771004c0060048016038cffe1c14013002801200dcffe3df4013001800a4c9a29e180811a059812e3cb802a347a75a5f084029fc86f20048036255816100dc602046a43a002800625686da00da1ca2b38c568f380920038da293e8b9a283836237f8afe07e82121a68d960a493e100dc00600a80360389ebe79d9f0a06e9d85038c33e1429fae77ba15284983021e4954100dc11a001802a038833e14281ce2d09fa67669f9e))) (q (q (ReplayFast.packedGroup 6 0x488a4e001800a056820a06781961bc81064f3846e0558b72016845687840570fa8afe2c48ca28958c5200481a66ce8006002805605c815a02181b60d380ea048876ea26895a08888e206582021c8812e02e816604a846611b4057328801200281c20a28959004c056001a256004841e07e8c526ce800a9d49a9a320a89a321834e2e38b962a0806a34781463f3895a05080d2365846e05f8299051c00625088e20518075004c05631480069d48c862a0815e3148c822e5a7520d3a89a6a68006002a1b69f681aa8b88011069c00a315a90d065c196040822d068c0067919e42149850e78f818a78e406b01a82123c68fc1062e8a200181423f388e207d416309987c9041c106058417f0dc801d041c74607baa9503cd2960e292d1025c09e501409313f9cf9015c00602b805636a81a2008401706987c62508015023c006041877a03c4057015800602b800a08d818a004c0762569a42004401701d80066b680960238016046405700187ca015826202480ad015c23a00180ae05f8552015417f08e800a001892a02b81d608c81e205fa2e508cc00608c801d08ec00602b856202442370018ffe02b423308e823608c83020a39db908ec23a08f8302245423f24884ee779423b7e1830276f423714584fe98e42337e084f27df422f7889e061439de9074c1d287c41af06b8505083df462fb85320839f45089c7ca00141d30749eb614ea155074c50e1429f1d072cc8a3218b96a8641bb3f381d23f2418b009800602b81ba90e40d314080d21428225003c006002800e08a895a23881ca02b8c56043a73e06241833458181035cb2e31380d506ec1ba043422713f9e9106ec0ae06085ea345841e815414705187be035418f0ae8c0505cc0062f58c4e05c877a063415b001871606e8225035c146056a2a203541fb07e8d8503ec24200340d30349eb5006c0ea03e801a25441af06b850e13fa07506be03e14ca14d028e3769e180a1042cf1e042410304099cd063c1ae0634057002805505ac16a001422b091800d068c1a2001417f05f800501de6d201d40ab00280a9022e7be02241a730387d5016c05a32d419708b81a60659e35069cf363cf9e31066c1a608a819a76e422b147852676f41a777e9dc61459e09066c53277c40cf29f91dd010c07e0338041064c6ba06497d21ff9805064c80e1f897e9007c01e561822a5b59b3a069401f069819a4f481925b4822a5b5800655588220028ffa0079a9a6ba96be5aa80ae28b969605b89727bc899e879419b0dd9555064c1a608a96d6043822a5b581920028c56a43841e3a28e8e90f914e0baa8ca598831690e886e3fd80064a98e0e3678182014819a18896b65a5907e4f4419308a96d606482324538bb65a08006a32a7da59895fa12d87a25b3423308a96d690f81a508acf92008419b13a8199089c4ea474422313a87a5044c4ea044421f13a85d9084c4ea8b6420b13aa77d06bc4ea06b418f13a818d06fc4ea06f402b4078029001c00600a42071ba8029053c4ea05341fb13a9d8d07dc4ea16e41f313a842d07acc5e00a416b13a8169078c4ea68e41db13a8b9d075c4ea1b241b713a849906ac4ea1b941a313a82e1067c4ea4c9418b13aa4c9060c4ea95f417f13a8f0d057c4ea717415b13aaab1051c4ea36f414313aa76904dc4ea9cd413313aa29d049cdde00a411f0fb8029041c4ea10240ff0f7802903ec4ea0ff40f313a840103ac4ea0fe40db13a866d035c4ea13540cb13a867102bc4ea08140a713a81a1022c58600a407715c802901ac4ea37e405f1978029011c17e00a403f060802900ccdf200a4023009802200c839606940330098416008c0260088fd600f85b201180322c88fd631a805e5ff9912a179aea6a69c3e70986fe70c89b233b834a0698a122d2999645a8b5e453405f3f88ced00fc04633b8fe20e197fd00bc5fe0b08029008c02616c803e31580268a38ceea7e802e01a991271697fe7098022a178c6a3ad8bca70f89b20228cea2c8805e3098a1201d9bce28183ae0628029022e9fa644a85e70f815a4d38c568a3800a2f5a9da3808e929909c322b9a02e0198c4625b848e21ba26a894913ea449bcd01ac6c2315a28e3cb800a02792e24ba985e5c198123ada85e555983626c806a2c88bf62fc8b2a33aa9da3808e92a8b98262b9a02e08782be348a56a9778cde5dd8e16384a2526658c9a5f8914e4798e86993406b0279812a17983626c8bca01a977693c999619297e101ac09e604a85e60d89b22f28eb631a888e3488eee4bd9826a1f923e492aa56461911200a82e6187914e24ca33e1f897e1008cceea7e8c568a3991271697fe709a85e31a8eb62f29c3e26c802233a8b2230f805e3098a1201a80778cf914e06982e622c912a4918fa101acc6a6f38a060c48f0298283ae2c4923a00a918e37c80a5017e4f26659bce4538dee5a04023a17934e315a28e0028bd6a768e92a8b897a80b821e0afa5de3278ca6019a25201b8a0617385fe0088029) (ReplayFast.packedGroup 6 0x39994de8e38b5aa17896e0a59c3e27ba4820c1402f2f580170bd890a005401b009800a398400f02080e6007400b0008086146801e002914e36c890a0bd801200b8086000a85e665ab326a3800e2ad81162f58e9a1fa809e33a977639d8876006402f027800261640170039a8d002c09e000985a0218eba004809e1bb8d4a031803a01b8042021808200b8eba441801200e806e1bb80c635287ea0278d82a17800a009977660d801631989b2017801e0018b5d00bc026004808600e806e1bb80c63ae8d4a1fa88720278932013862a002c026185809e00080121e3977661182161878b2e2f58c4e9d48e02a7680fe00b800a011935a00f8262018807e3ee804a1c681fd013c09e010c026108800261182162f580be01d403b009873210f878500dc026309400b0938009003c36a00d8361000c026940841e0038d163fc8c569368f06000a85e01687aa6a6aa2a8f1810e049a5b22e38b922e689b62ad8e3e8dd8ea63558a4a30b831a0d6803a028878500ee376010803e047871a0264003009803a3fca502107800e345a4da3c180121e394de01980c2014808a01e814e000804e845408b3fc8c563aa406700980f1014c41e0038d16936804e014810d013ce8a9de403b3fca75233a841e3fc80823998086027a4da007914e0b98eba35da85e6a698362d99825004c0124ec8065004c066004809e013803a34d40670228013009804e020801253780666f5a85e936841e3fc821a9d49a9a6f19b66399964e29483c66f040674ec8039004c02604f804e019808e00980125a2408f0e28026601801300480b5019c02636297d1013c04e019809601383d2019c02611d405700997fd013c08e3cb803b00988fe00e804ea178a5693ca33e01589c2450806600fa59e2ada8fe04282061e1408f0099bce022c09e5f840870098ced020ccf60099c2501dc0262f58e02400836e17d8b79004c8fa3fc800e1078d160044037307803500ac02621840133c78011002c00a00a402f002802d01cc00a05e404f002a20900ec00aa8740330029d21006c00a87640070029d59000c00a01c8de600180320218082006807600080ca02280223c1804e02a803a033408b0218b61006c0860068071020cc620218c860218072379803202080ca008821603040873fc8021001c006008408300280762a081c1000c00a00081761428091001c006002808207080762a08c622a140831dfaa3e020405b016810d020c03248480c901ecff200281ea008403300c8073008800f0028c56003406f00989dd005c00a12d858a1ff878e3cb806e02b807233b801633aa13639d8596a3aa20101cc00a02b858a035801684d406f33b806ea768ce901bc06e21d861e3508fe6391406f00797fe6a99aad01ac00a027881206480ae75882ce6f39c5670c9c3e0c48efe05b8a623388ae64868c8a3f5963d016c00a6a68c5607981820034057002821d013c00a23eaa1e01e404b8a380f631f4027001802500dcfb6a6640073fe8005006cc562a08c85005c81202784b9004e25a3f18d9e012400f3fca8b9001c006006800e05c834e015894206e805a16381620038172001834e0468472015894206e805a056801a00481a66ce800a00d8b066ba865601a811601381f236d808e1bca796005806e074a1220ea81020ab8e7667240370038172001834e067811a11c805625081ba016801a960815a00481a66ce800a0368a2638ca7962c68bde93e8c0e9a18fc62ea8a2204d86f201ba122532803501bc256453889a071406b0038172001834e016805625081ba00680120699b3a0029aea1958b0638f81163b281da01a81d228b81c60dc84b901ac012002805600189429e59b3a06e805a096800e05c834e00681a69a58d96040835237381a27d6850a7db405b01589420724057001800e05c834e067801a960815a004800a038800600381720d3819e006a5820568012069800a02181b6082805a1db86f23278ca20899aea25688e207c805602981522724057089800a001822a0889aea0448b06093819638f811a015a6960408dce01a814a40b997d01ac2ae1158466692405704a81ce856400f00680120028056022800e08940570048006002894206ea7520d3805601b818a1758b963b28c8a89d8b0603640579d4834e250801a0049b3a001800a02c81ae1f29aea0928d92020401b0049b3a006805601680ba01a807102ec01a015805a8958c520049b3a001800a25080b206ea7523208c8606b825a0d38a0e020c20e9ee818d01cc0fa00680560168012001800a06f406b8958006002818601c808206689a20d38d9204b82aaa1f817e365405b021808d006e2563148012001800a016808a09c8172413834e2a78c2205aa8ee1bc8019016cc520048006002894206ea752320a89a050834e2e5806e3f1813230840570fa8afe2c4a25631480120699b3a001800a29e805625080b206ea752320a89a09681160d38b8e2e58b9a16285e227f805a06381ae9ee820d016e2569d4834e)) (q (ReplayFast.packedGroup 3 0x6c01e0e08372015401306c8011005c02616c40130099911003e4e6002e28e0004007000890e0778b16a1a4003009800a5ff8026000800a715802600480060038cee2829aae007400f0098006282800a0208fd6007800e39d838a537ab32a17914e0de9c3d003c0261f640070098c4e2f580122008c4a3bf831200280021e380829d48fd6006802e00394dea1780160078cee70c9c3e01a914e2f380ee0378c6626c8a320b9813a3ae806e98f919a39c805e031800625e864200c400f003802f009801a9d48fd63138bd6004800a020801e33b9c322f3802e45382e604e838a) (ReplayFast.packedGroup 2 0x801e0e28396015400300580220008c560024003008802a006801200080263f5801e001800e8a3808600d914e31382e63ae8cea917a61201591f62208d4a43497e21d0867e01c4027008801a0049aea000400b0028012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z264:=zu 5 0 [1,13,21] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z317:=zu 6 0 [2,14,22] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z566:=zu 11 0 [10,9,15] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z730:=zu 14 0 [15,10,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z803:=zl 15 0 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3188:=zu 61 1 [60,63,29] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3200:=zu 61 1 [63,45,29] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3287:=zl 63 0 [62,61,59,47,31] (by decide)
  have Z3288:=zl 63 0 [62,61,55,47,31] (by decide)
  have Z3293:=zu 63 1 [62,61,47] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  intro h16 h56 h76 h78 h92 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u48 := (R u112 (m.sepC 47 (by decide)) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29643 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120) u124 124),(zp false [9,39,57] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z932,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z932,Z932⟩,⟨Z1529,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u124 124),Z1529,Z1529⟩,⟨(R u45 Z2312 45),(zp true [28,41,61] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z173,(m.conC 5 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),Z173⟩,⟨Z1101,(zp true [7,37,62] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1615,(zp true [14,28,62] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,29] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z350,(m.conC 8 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),Z350⟩,⟨Z1193,(R (zp true [11,22,61] [] 0 0 (by decide)) u76 76),Z1193,Z1193⟩,⟨Z1875,(R (R (zp true [21,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1875,Z1875⟩,⟨(R Z2784 u120 120),(zp false [3,29,33] [] 0 0 (by decide)),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [19,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1343,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1343,Z1343⟩,⟨(R u112 Z2080 112),(zp true [25,31,37] [] 0 0 (by decide)),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨bk45.2.2.2.2.1.2,(zp false [5,30,33] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 7 2 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z990,(zp true [7,19,35] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1554,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1554,Z1554⟩,⟨bk45.2.1.2.1.2.1,(R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u120 120),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 37 1 (by decide)),(zp false [20,29,63] [] 0 0 (by decide)),bk65.2.2.1.2.1.1⟩,⟨Z1124,(R (R (zp true [11,13,28] [] 0 0 (by decide)) u76 76) u78 78),Z1124,Z1124⟩,⟨(R u92 Z1656 92),(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨bk49.2.1.1.2.2.2,(zp false [20,39] [40] 1 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z376,(zb 62 3 (by decide)),Z376,Z376⟩,⟨(R Z1227 u56 56),(R (R (zp true [11,26,59] [] 0 0 (by decide)) u76 76) u124 124),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨bk109.1.1.2.2.1,(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R Z2837 u120 120),(zp false [5,6,29] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z688,(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),Z688,Z688⟩,⟨(R Z1383 u28 28),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2175,(R (zp true [25,41,59] [] 0 0 (by decide)) u124 124),Z2175,Z2175⟩,⟨Z3179,(zp false [6,17,29] [] 0 0 (by decide)),Z3179,Z3179⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 14 4 (by decide)),(zp false [17,51,53] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨(R u92 Z1024 92),(R (R (zp true [7,22,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1577,(zp true [14,19,37] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),(R (R (zp true [35,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩⟩,⟨⟨Z285,(zb 42 0 (by decide)),(zp false [23,29,63] [] 0 0 (by decide)),Z285⟩,⟨Z1146,(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),Z1146,Z1146⟩,⟨Z1756,(zp true [19,22,62] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨Z2670,(zp false [3,5,33] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [7,62] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1255,(R (R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u76 76) u120 120),Z1255,Z1255⟩,⟨Z1985,(R (zp true [22,25,59] [] 0 0 (by decide)) u124 124),Z1985,Z1985⟩,⟨Z2965,(zp false [5,17,23] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨(R u16 Z783 16),(R (R (zp true [41,55] [32] 0 0 (by decide)) u56 56) u120 120),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R u92 (R Z1463 u76 76) 92) u124 124),(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),(R (R u92 (R Z1463 u76 76) 92) u124 124),(R (R u92 (R Z1463 u76 76) 92) u124 124)⟩,⟨bk43.1.2.1.2.2.1,(zp true [26,31,62] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3207,(zp false [9,17,23] [] 0 0 (by decide)),Z3207,Z3207⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 25 1 (by decide)),(zp false [18,24,30] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1070,(zp true [7,28,31] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨Z1599,(zp true [14,25,41] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk113.1.2.1.1.1,(R (zp true [38,59,61] [] 0 0 (by decide)) u124 124),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z320,(zb 51 1 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),Z320⟩,⟨Z1165,(R (zp true [11,21,26] [] 0 0 (by decide)) u76 76),Z1165,Z1165⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [19,37,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2734,(zp false [3,17,51] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1307,(R (R (zp true [11,41,59] [] 0 0 (by decide)) u76 76) u124 124),Z1307,Z1307⟩,⟨Z2028,(zp true [22,41,61] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨bk107.2.2.2.1.1,(zp false [5,20,63] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z883,(R (zp true [7,11,28] [] 0 0 (by decide)) u76 76),Z883,Z883⟩,⟨Z1507,(R (R (R (zp true [13,26,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1507,Z1507⟩,⟨bk43.2.1.2.2.1.1,(zp true [28,31,37] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R Z3258 u111 111),(zp false [9,23,57] [] 0 0 (by decide)),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 0 5 (by decide)),(zp false [9,54,57] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z941,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z941,Z941⟩,⟨Z1535,(R (R (R (zp true [13,35,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1535,Z1535⟩,⟨bk109.1.2.2.1.2,(R (zp true [28,59,61] [] 0 0 (by decide)) u124 124),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨(R Z188 u76 76),(zb 31 5 (by decide)),(zp false [20,23,63] [] 0 0 (by decide)),(R Z188 u76 76)⟩,⟨Z1105,(R (R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1105,Z1105⟩,⟨Z1620,(R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1620,Z1620⟩,⟨bk113.1.2.1.2.2.1,(zp false [9,29] [40] 1 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z355 16),(m.conC 0 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),(R u16 Z355 16)⟩,⟨Z1199,(R (zp true [11,25,31] [] 0 0 (by decide)) u76 76),Z1199,Z1199⟩,⟨Z1882,(zp true [21,28,41] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2801,(zp false [3,29,57] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [21,59] [16] 1 0 (by decide)) u124 124),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u92 Z1347 92),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u112 Z2090 112),(zp true [25,31,61] [] 0 0 (by decide)),(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨bk109.2.2.1.2.2.2,(zp false [5,33,53] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 11 0 (by decide)),(zp false [17,23,30] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z996,(zp true [7,19,61] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1563,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1563,Z1563⟩,⟨(R u112 bk109.2.1.2.2.2.2 112),(R (R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),(R u112 bk109.2.1.2.2.2.2 112),(R u112 bk109.2.1.2.2.2.2 112)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 38 0 (by decide)),(zp false [20,30,57] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1131,(R (R (zp true [11,13,41] [] 0 0 (by decide)) u76 76) u78 78),Z1131,Z1131⟩,⟨(R u92 Z1664 92),(zp true [14,41,61] [] 0 0 (by decide)),(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨bk113.2.1.1.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z385,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z385,Z385⟩,⟨Z1233,(R (zp true [11,28,35] [] 0 0 (by decide)) u76 76),Z1233,Z1233⟩,⟨Z1956,(R (R (zp true [21,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1956,Z1956⟩,⟨Z2916,(zp false [5,9,18] [] 0 0 (by decide)),Z2916,Z2916⟩⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u92 Z1388 92),(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2179,(R (R (zp true [25,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z2179,Z2179⟩,⟨Z3183,(zp false [6,18,53] [] 0 0 (by decide)),Z3183,Z3183⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 17 3 (by decide)),(zp false [18,20,23] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1028,(zp true [7,25,35] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1582,(zp true [14,19,62] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk49.1.1.2.1.2.1,(zp true [37,38,61] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R Z294 u78 78),(zb 42 4 (by decide)),(zp false [23,33,53] [] 0 0 (by decide)),(R Z294 u78 78)⟩,⟨Z1150,(R (zp true [11,14,62] [] 0 0 (by decide)) u76 76),Z1150,Z1150⟩,⟨Z1774,(zp true [19,25,62] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨(R (R Z2679 u120 120) u124 124),(zp false [3,6,29] [] 0 0 (by decide)),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z455,(R (zp true [11,28] [32] 0 1 (by decide)) u76 76),Z455,Z455⟩,⟨Z1275,(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),Z1275,Z1275⟩,⟨Z1991,(zp true [22,26,61] [] 0 0 (by decide)),Z1991,Z1991⟩,⟨Z2991,(zp false [5,17,51] [] 0 0 (by decide)),Z2991,Z2991⟩⟩,⟨⟨(R u16 Z791 16),(R (R (zp true [55,61] [32] 0 1 (by decide)) u56 56) u120 120),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1467,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z1467,Z1467⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3211,(zp false [9,18,29] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,(zb 26 0 (by decide)),(zp false [18,29,57] [] 0 0 (by decide)),Z141⟩,⟨Z1083,(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),Z1083,Z1083⟩,⟨Z1603,(zp true [14,25,62] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z331,(zb 53 5 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),Z331⟩,⟨Z1177,(R (zp true [11,21,41] [] 0 0 (by decide)) u76 76),Z1177,Z1177⟩,⟨Z1841,(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1841,Z1841⟩,⟨(R Z2757 u56 56),(zp false [3,18,29] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1315,(R (R (R (zp true [11,55,61] [] 0 0 (by decide)) u56 56) u76 76) u120 120),Z1315,Z1315⟩,⟨(R Z2043 u111 111),(R (zp true [22,59,61] [] 0 0 (by decide)) u124 124),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z3047 u124 124),(zp false [5,23,51] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z906,(R (R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u76 76) u120 120),Z906,Z906⟩,⟨Z1516,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z1516,Z1516⟩,⟨bk43.2.2.1.1.1,(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R Z3263 u111 111),(zp false [9,29,33] [] 0 0 (by decide)),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 11 (by decide)),(zp false [17,18,29] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z970,(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),Z970,Z970⟩,⟨Z1539,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1539,Z1539⟩,⟨bk109.1.2.1.2.1,(zp true [31,35,41] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨(R Z192 u76 76),(zb 33 4 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),(R Z192 u76 76)⟩,⟨Z1109,(R (zp true [7,59,62] [] 0 0 (by decide)) u124 124),Z1109,Z1109⟩,⟨Z1627,(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1627,Z1627⟩,⟨bk113.2.1.1.1.1,(zp false [17,29] [40] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u16 Z361 16),(m.conC 7 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),(R u16 Z361 16)⟩,⟨Z1206,(R (R (R (zp true [11,25,55] [] 0 0 (by decide)) u56 56) u76 76) u120 120),Z1206,Z1206⟩,⟨Z1887,(R (R (zp true [21,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1887,Z1887⟩,⟨Z2827,(zp false [3,51,53] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [25,55] [16] 1 0 (by decide)) u56 56) u120 120),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1351,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1351,Z1351⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp true [25,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk109.2.2.1.2.2.1,(zp false [5,51,54] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 11 4 (by decide)),(zp false [17,24,29] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z1005,(zp true [7,21,28] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨(R Z1569 u78 78),(R (R (zp true [13,59,61] [] 0 0 (by decide)) u78 78) u124 124),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨bk109.2.1.2.1.2,(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩⟩,⟨⟨Z262,(zb 39 1 (by decide)),(zp false [20,53,63] [] 0 0 (by decide)),Z262⟩,⟨Z1137,(R (R (zp true [11,13,62] [] 0 0 (by decide)) u76 76) u78 78),Z1137,Z1137⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [14,59,61] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2626,(zp false [29,53] [40] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z392,(R (R (zp true [7,55] [16] 0 0 (by decide)) u56 56) u120 120),Z392,Z392⟩,⟨Z1241,(R (R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u76 76) u120 120),Z1241,Z1241⟩,⟨Z1967,(R (R (zp true [21,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1967,Z1967⟩,⟨bk113.2.2.2.2.2.2,(zp false [5,9,29] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R (zp true [35,55] [32] 0 1 (by decide)) u56 56) u120 120),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u92 Z1394 92),(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2204,(zp true [25,61,62] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨Z3188,(zp false [6,23,30] [] 0 0 (by decide)),Z3188,Z3188⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 18 1 (by decide)),(zp false [18,20,51] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨(R u92 Z1032 92),(zp true [7,25,61] [] 0 0 (by decide)),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1586,(zp true [14,21,35] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨(R Z298 u78 78),(zb 44 2 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),(R Z298 u78 78)⟩,⟨Z1155,(R (zp true [11,19,28] [] 0 0 (by decide)) u76 76),Z1155,Z1155⟩,⟨Z1780,(zp true [19,28,38] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,9,29] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z472,(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),Z472,Z472⟩,⟨Z1286,(R (zp true [11,35,62] [] 0 0 (by decide)) u76 76),Z1286,Z1286⟩,⟨Z1995,(R (R (zp true [22,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1995,Z1995⟩,⟨(R Z2995 u124 124),(zp false [5,20,23] [] 0 0 (by decide)),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [61,62] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1487,(R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u124 124),Z1487,Z1487⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3236,(zp false [9,20,29] [] 0 0 (by decide)),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z158,(zb 26 5 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),Z158⟩,⟨Z1093,(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),Z1093,Z1093⟩,⟨Z1607,(zp true [14,26,61] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk49.1.2.1.2.2.2,(R (R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120) u124 124),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z335,(zb 56 0 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),Z335⟩,⟨Z1181,(R (zp true [11,21,62] [] 0 0 (by decide)) u76 76),Z1181,Z1181⟩,⟨Z1853,(zp true [21,25,41] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2770,(zp false [3,20,23] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(R (R (R (zp true [13,55] [16] 0 0 (by decide)) u56 56) u78 78) u120 120),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1327,(R (zp true [11,61,62] [] 0 0 (by decide)) u76 76),Z1327,Z1327⟩,⟨(R Z2048 u111 111),(zp true [25,26,61] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R Z3074 u28 28),(zp false [5,24,29] [] 0 0 (by decide)),(R Z3074 u28 28),(R Z3074 u28 28)⟩⟩,⟨⟨Z921,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z921,Z921⟩,⟨Z1521,(R (R (R (zp true [13,28,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1521,Z1521⟩,⟨bk45.1.2.2.2.2.2,(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3271,(zp false [9,29,57] [] 0 0 (by decide)),Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 5 2 (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z985,(zp true [7,19,22] [] 0 0 (by decide)),Z985,Z985⟩,⟨Z1547,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z1547,Z1547⟩,⟨Z2329,(R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z2329,Z2329⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 35 1 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1113,(R (R (zp true [11,13,21] [] 0 0 (by decide)) u76 76) u78 78),Z1113,Z1113⟩,⟨(R Z1647 u28 28),(zp true [14,37,38] [] 0 0 (by decide)),(R Z1647 u28 28),(R Z1647 u28 28)⟩,⟨Z2575,(zp false [20,24] [40] 1 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R u16 Z367 16),(zb 62 0 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),(R u16 Z367 16)⟩,⟨Z1215,(R (zp true [11,26,28] [] 0 0 (by decide)) u76 76),Z1215,Z1215⟩,⟨bk45.1.1.2.2.1,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2833,(zp false [3,53,63] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨Z676,(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120),Z676,Z676⟩,⟨Z1360,(R (zp true [13,19,61] [] 0 0 (by decide)) u78 78),Z1360,Z1360⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp true [25,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3169,(zp false [5,53,63] [] 0 0 (by decide)),Z3169,Z3169⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 13 2 (by decide)),(zp false [17,29,63] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨(R u92 Z1020 92),(zp true [7,21,62] [] 0 0 (by decide)),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1573,(zp true [14,19,25] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R u112 Z2475 112),(zp true [35,38,61] [] 0 0 (by decide)),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z268,(zb 41 2 (by decide)),(zp false [23,29,51] [] 0 0 (by decide)),Z268⟩,⟨Z1142,(R (zp true [11,14,25] [] 0 0 (by decide)) u76 76),Z1142,Z1142⟩,⟨Z1742,(zp true [19,22,25] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨(R Z2651 u56 56),(zp false [3,5,6] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z403 u80 80),(R (zp true [7,59] [16] 1 0 (by decide)) u124 124),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1251 u120 120),(R (zp true [11,31,35] [] 0 0 (by decide)) u76 76),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1975,(zp true [22,25,35] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨Z2957,(zp false [5,9,53] [] 0 0 (by decide)),Z2957,Z2957⟩⟩,⟨⟨(R u16 Z778 16),(zp true [37,62] [32] 0 1 (by decide)),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u92 Z1441 92),(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨bk43.2.1.1.1.1,(zp true [26,28,61] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3200,(zp false [6,29,54] [] 0 0 (by decide)),Z3200,Z3200⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 23 0 (by decide)),(zp false [18,23,30] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1042,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1042,Z1042⟩,⟨Z1590,(zp true [14,22,25] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z309,(m.conC 10 (by decide)),(zp false [24,29,33] [] 0 0 (by decide)),Z309⟩,⟨Z1160,(R (zp true [11,19,61] [] 0 0 (by decide)) u76 76),Z1160,Z1160⟩,⟨bk43.1.1.2.1.2.2,(zp true [19,35,41] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,17,18] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z480,(R (zp true [11,62] [16] 0 0 (by decide)) u76 76),Z480,Z480⟩,⟨Z1302,(R (zp true [11,37,62] [] 0 0 (by decide)) u76 76),Z1302,Z1302⟩,⟨Z2020,(R (R (zp true [22,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z2020,Z2020⟩,⟨Z2999,(zp false [5,20,33] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,11,21] [] 0 0 (by decide)) u76 76),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1493,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1493,Z1493⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3241,(zp false [9,23,29] [] 0 0 (by decide)),Z3241,Z3241⟩⟩⟩,⟨⟨⟨Z162,(zb 28 5 (by decide)),(zp false [18,54,63] [] 0 0 (by decide)),Z162⟩,⟨Z1097,(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1097,Z1097⟩,⟨Z1611,(zp true [14,28,41] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk49.1.2.2.2.1,(zp false [3,20] [40] 1 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z346,(m.conC 2 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),Z346⟩,⟨Z1186,(R (zp true [11,22,31] [] 0 0 (by decide)) u76 76),Z1186,Z1186⟩,⟨Z1862,(zp true [21,26,28] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2780,(zp false [3,23,29] [] 0 0 (by decide)),Z2780,Z2780⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u92 Z1335 92),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2056,(R (R (zp true [25,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z2056,Z2056⟩,⟨(R Z3078 u28 28),(zp false [5,29,53] [] 0 0 (by decide)),(R Z3078 u28 28),(R Z3078 u28 28)⟩⟩,⟨⟨Z927,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z927,Z927⟩,⟨Z1525,(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),Z1525,Z1525⟩,⟨bk45.1.2.2.1.1,(R (R (zp true [28,38,55] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R u112 Z3293 112),(zp false [9,30,63] [] 0 0 (by decide)),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 2 (by decide)),(zp false [9,51,54] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z933,(R (R (R (zp true [7,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z933,Z933⟩,⟨Z1531,(R (zp true [13,31,61] [] 0 0 (by decide)) u78 78),Z1531,Z1531⟩,⟨bk109.1.2.2.2.2.1,(R (R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨Z179,(zb 31 0 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),Z179⟩,⟨Z1102,(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1102,Z1102⟩,⟨Z1616,(zp true [14,31,35] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk113.1.2.2.1.1,(zp false [5,54] [40] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z351,(zb 59 3 (by decide)),(zp false [29,53,63] [] 0 0 (by decide)),Z351⟩,⟨Z1195,(R (zp true [11,22,62] [] 0 0 (by decide)) u76 76),Z1195,Z1195⟩,⟨Z1876,(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),Z1876,Z1876⟩,⟨Z2785,(zp false [3,29,51] [] 0 0 (by decide)),Z2785,Z2785⟩⟩,⟨⟨(R Z589 u28 28),(zp true [21,22] [16] 1 0 (by decide)),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1344 92),(R (R (R (zp true [13,14,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u112 Z2084 112),(zp true [25,31,41] [] 0 0 (by decide)),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨bk109.2.2.2.1.2.2,(zp false [5,30,53] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 9 2 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z992,(zp true [7,19,41] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1556,(R (R (R (zp true [13,41,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1556,Z1556⟩,⟨bk45.2.1.2.1.1,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 37 2 (by decide)),(zp false [20,30,33] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1125,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u76 76) u78 78),Z1125,Z1125⟩,⟨(R u92 Z1658 92),(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨bk49.2.1.1.1.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z380,(zb 62 4 (by decide)),Z380,Z380⟩,⟨Z1229,(R (zp true [11,26,61] [] 0 0 (by decide)) u76 76),Z1229,Z1229⟩,⟨bk109.1.1.2.1.2,(R (R (zp true [21,38,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R Z2838 u120 120),(zp false [5,6,53] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z696,(zp true [31,37] [32] 0 1 (by decide)),Z696,Z696⟩,⟨(R Z1384 u28 28),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2176,(zp true [25,41,61] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z3180,(zp false [6,17,53] [] 0 0 (by decide)),Z3180,Z3180⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 15 4 (by decide)),(zp false [17,51,54] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨Z1025,(R (zp true [7,22,59] [] 0 0 (by decide)) u124 124),Z1025,Z1025⟩,⟨Z1578,(zp true [14,19,38] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),(R (zp true [35,59,61] [] 0 0 (by decide)) u124 124),(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩⟩,⟨⟨Z286,(zb 42 1 (by decide)),(zp false [23,30,54] [] 0 0 (by decide)),Z286⟩,⟨Z1147,(R (R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u76 76) u120 120),Z1147,Z1147⟩,⟨Z1768,(zp true [19,25,35] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨(R (R Z2675 u120 120) u124 124),(zp false [3,5,57] [] 0 0 (by decide)),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [11,13] [16] 1 0 (by decide)) u76 76) u78 78),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1258,(R (R (zp true [11,31,59] [] 0 0 (by decide)) u76 76) u124 124),Z1258,Z1258⟩,⟨Z1986,(zp true [22,26,28] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨Z2971,(zp false [5,17,24] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨(R u16 Z785 16),(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R (R u92 (R Z1464 u76 76) 92) u124 124),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R (R u92 (R Z1464 u76 76) 92) u124 124),(R (R u92 (R Z1464 u76 76) 92) u124 124)⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3208,(zp false [9,17,29] [] 0 0 (by decide)),Z3208,Z3208⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 25 2 (by decide)),(zp false [18,24,63] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1072,(zp true [7,28,35] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨Z1600,(R (R (zp true [14,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1600,Z1600⟩,⟨bk113.1.1.2.2.2.2,(zp true [38,61,62] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z321,(zb 51 4 (by decide)),(zp false [24,53,57] [] 0 0 (by decide)),Z321⟩,⟨Z1167,(R (zp true [11,21,28] [] 0 0 (by decide)) u76 76),Z1167,Z1167⟩,⟨Z1833,(R (R (zp true [19,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1833,Z1833⟩,⟨Z2742,(zp false [3,17,53] [] 0 0 (by decide)),Z2742,Z2742⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1312,(R (zp true [11,41,61] [] 0 0 (by decide)) u76 76),Z1312,Z1312⟩,⟨Z2032,(R (R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z2032,Z2032⟩,⟨bk107.2.2.1.2.2.2,(zp false [5,23,29] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z894,(R (zp true [7,11,31] [] 0 0 (by decide)) u76 76),Z894,Z894⟩,⟨Z1513,(R (R (zp true [13,26,59] [] 0 0 (by decide)) u78 78) u124 124),Z1513,Z1513⟩,⟨bk43.2.1.2.1.1,(zp true [28,31,38] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R Z3260 u111 111),(zp false [9,23,63] [] 0 0 (by decide)),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(m.conC 5 (by decide)),(zp false [9,54,63] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z959,(zp true [7,14,19] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1536,(R (R (zp true [13,35,59] [] 0 0 (by decide)) u78 78) u124 124),Z1536,Z1536⟩,⟨bk109.1.2.1.2.2.2,(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨(R Z189 u76 76),(m.conC 11 (by decide)),(zp false [20,24,29] [] 0 0 (by decide)),(R Z189 u76 76)⟩,⟨Z1106,(R (R (zp true [7,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1106,Z1106⟩,⟨Z1623,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1623,Z1623⟩,⟨bk113.1.2.2.2.2.1,(zp false [9,39] [46] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z356,(m.conC 1 (by decide)),(zp false [30,51,63] [] 0 0 (by decide)),Z356⟩,⟨Z1201,(R (zp true [11,25,35] [] 0 0 (by decide)) u76 76),Z1201,Z1201⟩,⟨Z1884,(R (R (zp true [21,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1884,Z1884⟩,⟨Z2804,(zp false [3,29,63] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [21,62] [16] 1 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u92 Z1348 92),(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u112 Z2093 112),(zp true [25,31,62] [] 0 0 (by decide)),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨bk109.2.2.2.2.2.2,(zp false [5,33,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 11 1 (by decide)),(zp false [17,23,39] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z999,(zp true [7,19,62] [] 0 0 (by decide)),Z999,Z999⟩,⟨(R Z1566 u78 78),(R (R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u56 56) u78 78) u120 120) u124 124),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u112 bk109.2.2.1.1.2 112),(R (R (zp true [31,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u112 bk109.2.2.1.1.2 112),(R u112 bk109.2.2.1.1.2 112)⟩⟩,⟨⟨Z244,(zb 38 1 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),Z244⟩,⟨Z1132,(R (R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u56 56) u76 76) u78 78) u120 120),Z1132,Z1132⟩,⟨(R u92 Z1669 92),(R (R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨bk113.2.1.1.1.2.2,(zp false [20,63] [40] 1 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z386,(zp true [7,26] [16] 1 0 (by decide)),Z386,Z386⟩,⟨Z1235,(R (zp true [11,28,37] [] 0 0 (by decide)) u76 76),Z1235,Z1235⟩,⟨Z1962,(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),Z1962,Z1962⟩,⟨bk113.2.2.2.1.2.2,(zp false [5,9,20] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z750,(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),Z750,Z750⟩,⟨(R u92 Z1389 92),(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2201,(R (R (zp true [25,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2201,Z2201⟩,⟨Z3184,(zp false [6,20,29] [] 0 0 (by decide)),Z3184,Z3184⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 17 4 (by decide)),(zp false [18,20,24] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨(R u92 Z1029 92),(zp true [7,25,37] [] 0 0 (by decide)),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1583,(zp true [14,21,25] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk49.1.1.2.2.2.2,(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨(R Z295 u78 78),(zb 42 5 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),(R Z295 u78 78)⟩,⟨Z1151,(R (zp true [11,19,22] [] 0 0 (by decide)) u76 76),Z1151,Z1151⟩,⟨Z1775,(R (R (zp true [19,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1775,Z1775⟩,⟨(R (R Z2680 u120 120) u124 124),(zp false [3,9,17] [] 0 0 (by decide)),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z459,(R (zp true [11,31] [16] 1 0 (by decide)) u76 76),Z459,Z459⟩,⟨Z1278,(R (R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u76 76) u120 120),Z1278,Z1278⟩,⟨Z1992,(R (R (zp true [22,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1992,Z1992⟩,⟨Z2992,(zp false [5,17,53] [] 0 0 (by decide)),Z2992,Z2992⟩⟩,⟨⟨(R u16 Z794 16),(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1468,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z1468,Z1468⟩,⟨bk107.2.1.1.1.1,(zp true [26,37,62] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3220,(zp false [9,18,51] [] 0 0 (by decide)),Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z148,(zb 26 1 (by decide)),(zp false [18,29,63] [] 0 0 (by decide)),Z148⟩,⟨Z1089,(zp true [7,28,61] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨Z1604,(zp true [14,26,28] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.1.1.1.1,(R (zp true [41,59,61] [] 0 0 (by decide)) u124 124),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z332,(zb 54 0 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),Z332⟩,⟨Z1178,(R (R (R (zp true [11,21,55] [] 0 0 (by decide)) u56 56) u76 76) u120 120),Z1178,Z1178⟩,⟨Z1847,(R (R (zp true [21,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1847,Z1847⟩,⟨(R Z2760 u56 56),(zp false [3,18,30] [] 0 0 (by decide)),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1317,(R (R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u76 76) u120 120),Z1317,Z1317⟩,⟨(R Z2044 u111 111),(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z3057,(zp false [5,23,53] [] 0 0 (by decide)),Z3057,Z3057⟩⟩,⟨⟨Z907,(R (R (zp true [7,11,59] [] 0 0 (by decide)) u76 76) u124 124),Z907,Z907⟩,⟨Z1517,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1517,Z1517⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(zp true [28,31,61] [] 0 0 (by decide)),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,⟨Z3264,(zp false [9,29,39] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 3 4 (by decide)),(zp false [17,18,39] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z981,(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),Z981,Z981⟩,⟨Z1541,(R (R (R (zp true [13,37,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1541,Z1541⟩,⟨bk109.1.2.1.1.2,(R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨(R Z193 u76 76),(zb 33 5 (by decide)),(zp false [20,24,57] [] 0 0 (by decide)),(R Z193 u76 76)⟩,⟨Z1110,(zp true [7,61,62] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨(R u16 Z1633 16),(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,29] [40] 1 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z364 16),(zb 61 2 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),(R u16 Z364 16)⟩,⟨Z1207,(R (R (zp true [11,25,59] [] 0 0 (by decide)) u76 76) u124 124),Z1207,Z1207⟩,⟨Z1888,(zp true [21,35,37] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2828,(zp false [3,51,54] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [25,55] [32] 0 1 (by decide)) u56 56) u120 120),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1352,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),Z1352,Z1352⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(zp true [25,35,62] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨bk109.2.2.1.2.1,(zp false [5,51,63] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 11 5 (by decide)),(zp false [17,29,30] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1008,(zp true [7,21,37] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨(R Z1570 u78 78),(R (R (zp true [13,59,62] [] 0 0 (by decide)) u78 78) u124 124),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [35,37,61] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z263,(zb 39 4 (by decide)),(zp false [23,24,30] [] 0 0 (by decide)),Z263⟩,⟨Z1138,(R (zp true [11,14,19] [] 0 0 (by decide)) u76 76),Z1138,Z1138⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2628,(zp false [29,54] [40] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z395,(R (R (zp true [7,55] [16] 1 0 (by decide)) u56 56) u120 120),Z395,Z395⟩,⟨Z1244,(R (R (zp true [11,28,59] [] 0 0 (by decide)) u76 76) u124 124),Z1244,Z1244⟩,⟨Z1968,(R (R (zp true [21,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1968,Z1968⟩,⟨Z2946,(zp false [5,9,30] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(zp true [35,61] [32] 0 1 (by decide)),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u92 Z1395 92),(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2205,(zp true [26,28,31] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨Z3195,(zp false [6,23,63] [] 0 0 (by decide)),Z3195,Z3195⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 18 4 (by decide)),(zp false [18,20,63] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨(R u92 Z1033 92),(zp true [7,25,62] [] 0 0 (by decide)),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1587,(zp true [14,21,41] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk113.1.1.1.2.2.2,(R (zp true [37,59,61] [] 0 0 (by decide)) u124 124),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨(R Z299 u78 78),(zb 44 4 (by decide)),(zp false [23,53,63] [] 0 0 (by decide)),(R Z299 u78 78)⟩,⟨Z1156,(R (zp true [11,19,41] [] 0 0 (by decide)) u76 76),Z1156,Z1156⟩,⟨Z1781,(R (R (zp true [19,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1781,Z1781⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,9,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z475,(R (R (R (zp true [11,55] [16] 1 0 (by decide)) u56 56) u76 76) u120 120),Z475,Z475⟩,⟨Z1292,(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),Z1292,Z1292⟩,⟨Z1996,(zp true [22,35,61] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R Z2996 u124 124),(zp false [5,20,24] [] 0 0 (by decide)),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [7,11,13] [] 0 0 (by decide)) u76 76) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1489,(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),Z1489,Z1489⟩,⟨bk107.1.2.2.1.1,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3237,(zp false [9,20,30] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z159,(zb 28 0 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),Z159⟩,⟨Z1094,(zp true [7,31,61] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨Z1608,(zp true [14,26,62] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk49.1.2.2.1.1,(R (R (zp true [55,61,62] [] 0 0 (by decide)) u56 56) u120 120),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z336,(zb 57 0 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),Z336⟩,⟨Z1182,(R (zp true [11,22,25] [] 0 0 (by decide)) u76 76),Z1182,Z1182⟩,⟨Z1856,(R (R (zp true [21,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1856,Z1856⟩,⟨Z2777,(zp false [3,20,29] [] 0 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (R (zp true [13,55] [16] 1 0 (by decide)) u56 56) u78 78) u120 120),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1330 u28 28),(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2049,(zp true [25,26,62] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R Z3075 u28 28),(zp false [5,29,30] [] 0 0 (by decide)),(R Z3075 u28 28),(R Z3075 u28 28)⟩⟩,⟨⟨Z922,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z922,Z922⟩,⟨Z1522,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u124 124),Z1522,Z1522⟩,⟨bk45.1.2.2.2.2.1,(zp true [28,35,62] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3277,(zp false [9,29,63] [] 0 0 (by decide)),Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 5 4 (by decide)),(zp false [17,20,24] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z986,(zp true [7,19,25] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1549,(R (R (R (zp true [13,38,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1549,Z1549⟩,⟨bk45.2.1.2.2.1,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 35 2 (by decide)),(zp false [20,29,53] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨Z1114,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u76 76) u78 78),Z1114,Z1114⟩,⟨(R u92 Z1652 92),(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨bk49.2.1.2.1.2.1,(zp false [20,29] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u16 Z368 16),(m.conC 6 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1222,(R (zp true [11,26,31] [] 0 0 (by decide)) u76 76),Z1222,Z1222⟩,⟨bk45.1.2.1.1.2.1,(zp true [21,35,62] [] 0 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R Z2834 u120 120),(zp false [3,57,63] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u16 Z682 16),(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1371,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1371,Z1371⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [25,38,59] [] 0 0 (by decide)) u124 124),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3171,(zp false [5,57,63] [] 0 0 (by decide)),Z3171,Z3171⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 13 4 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1021,(zp true [7,22,25] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1574,(zp true [14,19,26] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨(R u112 Z2478 112),(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z270,(zb 41 3 (by decide)),(zp false [23,29,53] [] 0 0 (by decide)),Z270⟩,⟨Z1143,(R (zp true [11,14,26] [] 0 0 (by decide)) u76 76),Z1143,Z1143⟩,⟨Z1745,(zp true [19,22,26] [] 0 0 (by decide)),Z1745,Z1745⟩,⟨(R Z2653 u56 56),(zp false [3,5,9] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R Z404 u80 80),(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1252 u120 120),(R (zp true [11,31,37] [] 0 0 (by decide)) u76 76),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1981,(zp true [22,25,37] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨Z2958,(zp false [5,9,57] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R u16 Z779 16),(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u92 Z1444 92),(R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨bk43.1.2.2.2.1.1,(zp true [26,28,62] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3202,(zp false [6,53,54] [] 0 0 (by decide)),Z3202,Z3202⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 23 1 (by decide)),(zp false [18,23,39] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1044,(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),Z1044,Z1044⟩,⟨Z1591,(R (R (zp true [14,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1591,Z1591⟩,⟨bk113.1.1.2.2.1,(R (R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z310,(zb 48 0 (by decide)),(zp false [24,29,53] [] 0 0 (by decide)),Z310⟩,⟨Z1161,(R (zp true [11,19,62] [] 0 0 (by decide)) u76 76),Z1161,Z1161⟩,⟨Z1807,(R (R (zp true [19,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1807,Z1807⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,17,20] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z484,(R (zp true [11,62] [32] 0 0 (by decide)) u76 76),Z484,Z484⟩,⟨Z1304,(R (R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u76 76) u120 120),Z1304,Z1304⟩,⟨Z2021,(zp true [22,38,61] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨bk43.2.2.2.2.1.2,(zp false [5,20,51] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,11,22] [] 0 0 (by decide)) u76 76),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1500,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1500,Z1500⟩,⟨(R (R u107 Z2241 107) u111 111),(R (zp true [26,59,61] [] 0 0 (by decide)) u124 124),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3242,(zp false [9,23,30] [] 0 0 (by decide)),Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z164,(zb 29 4 (by decide)),(zp false [18,57,63] [] 0 0 (by decide)),Z164⟩,⟨Z1098,(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),Z1098,Z1098⟩,⟨Z1612,(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1612,Z1612⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,51] [40] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z347,(zb 59 0 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),Z347⟩,⟨Z1187,(R (zp true [11,22,35] [] 0 0 (by decide)) u76 76),Z1187,Z1187⟩,⟨Z1863,(zp true [21,26,35] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨(R Z2781 u120 120),(zp false [3,23,51] [] 0 0 (by decide)),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u92 Z1336 92),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R (R Z2074 u48 48) u56 56),(R (zp true [25,28,59] [] 0 0 (by decide)) u124 124),(R (R Z2074 u48 48) u56 56),(R (R Z2074 u48 48) u56 56)⟩,⟨Z3105,(zp false [5,29,54] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z928,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z928,Z928⟩,⟨Z1526,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1526,Z1526⟩,⟨bk45.1.2.2.1.2.1,(R (zp true [28,38,59] [] 0 0 (by decide)) u124 124),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3294,(zp false [9,33,51] [] 0 0 (by decide)),Z3294,Z3294⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 0 4 (by decide)),(zp false [9,51,57] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z934,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u78 78) u124 124),Z934,Z934⟩,⟨Z1532,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1532,Z1532⟩,⟨bk109.1.2.2.2.1,(R (R (zp true [28,55,61] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨Z180,(zb 31 1 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),Z180⟩,⟨Z1103,(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1103,Z1103⟩,⟨Z1617,(zp true [14,31,37] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.1.2.2.1.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z352,(zb 59 4 (by decide)),(zp false [29,54,63] [] 0 0 (by decide)),Z352⟩,⟨Z1196,(R (zp true [11,25,26] [] 0 0 (by decide)) u76 76),Z1196,Z1196⟩,⟨Z1879,(zp true [21,26,62] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R Z2786 u120 120),(zp false [3,29,53] [] 0 0 (by decide)),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z618,(zp true [21,28] [16] 1 0 (by decide)),Z618,Z618⟩,⟨(R u92 Z1345 92),(R (R (zp true [13,14,59] [] 0 0 (by decide)) u78 78) u124 124),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u112 Z2086 112),(R (R (zp true [25,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨bk109.2.2.2.1.2.1,(zp false [5,30,57] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 9 3 (by decide)),(zp false [17,20,63] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z993,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z993,Z993⟩,⟨Z1558,(R (R (zp true [13,41,59] [] 0 0 (by decide)) u78 78) u124 124),Z1558,Z1558⟩,⟨bk45.2.2.1.2.1,(zp true [31,41,61] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 37 3 (by decide)),(zp false [20,30,51] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1127,(R (R (zp true [11,13,35] [] 0 0 (by decide)) u76 76) u78 78),Z1127,Z1127⟩,⟨Z1660,(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1660,Z1660⟩,⟨bk113.2.1.2.1.2.2,(zp false [20,53] [40] 1 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z382,(zb 62 5 (by decide)),Z382,Z382⟩,⟨Z1230,(R (zp true [11,26,62] [] 0 0 (by decide)) u76 76),Z1230,Z1230⟩,⟨Z1939,(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),Z1939,Z1939⟩,⟨Z2839,(zp false [5,6,63] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨Z724,(zp true [31,41] [32] 0 1 (by decide)),Z724,Z724⟩,⟨(R Z1385 u28 28),(R (R (R (zp true [13,21,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2177,(zp true [25,41,62] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z3181,(zp false [6,18,29] [] 0 0 (by decide)),Z3181,Z3181⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 17 0 (by decide)),(zp false [17,53,57] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨(R u92 Z1026 92),(zp true [7,25,26] [] 0 0 (by decide)),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1579,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z1579,Z1579⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨Z289,(zb 42 2 (by decide)),(zp false [23,30,57] [] 0 0 (by decide)),Z289⟩,⟨Z1148,(R (R (zp true [11,14,59] [] 0 0 (by decide)) u76 76) u124 124),Z1148,Z1148⟩,⟨Z1771,(zp true [19,25,41] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨(R (R Z2676 u120 120) u124 124),(zp false [3,5,63] [] 0 0 (by decide)),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [11,21] [16] 1 0 (by decide)) u76 76),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1266,(R (zp true [11,31,61] [] 0 0 (by decide)) u76 76),Z1266,Z1266⟩,⟨Z1988,(zp true [22,26,41] [] 0 0 (by decide)),Z1988,Z1988⟩,⟨Z2979,(zp false [5,17,29] [] 0 0 (by decide)),Z2979,Z2979⟩⟩,⟨⟨(R u16 Z788 16),(zp true [41,61] [32] 0 1 (by decide)),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R (R u92 (R Z1465 u76 76) 92) u124 124),(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),(R (R u92 (R Z1465 u76 76) 92) u124 124),(R (R u92 (R Z1465 u76 76) 92) u124 124)⟩,⟨(R u43 Z2225 43),(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3209,(zp false [9,17,53] [] 0 0 (by decide)),Z3209,Z3209⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 25 4 (by decide)),(zp false [18,29,30] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1076,(zp true [7,28,37] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1601,(R (zp true [14,25,59] [] 0 0 (by decide)) u124 124),Z1601,Z1601⟩,⟨bk113.1.1.2.2.2.1,(R (R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z328,(zb 51 5 (by decide)),(zp false [29,30,33] [] 0 0 (by decide)),Z328⟩,⟨Z1175,(R (zp true [11,21,37] [] 0 0 (by decide)) u76 76),Z1175,Z1175⟩,⟨Z1837,(R (R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1837,Z1837⟩,⟨Z2751,(zp false [3,17,54] [] 0 0 (by decide)),Z2751,Z2751⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1313,(R (zp true [11,41,62] [] 0 0 (by decide)) u76 76),Z1313,Z1313⟩,⟨Z2038,(R (R (zp true [22,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z2038,Z2038⟩,⟨bk107.2.2.2.2.2.2,(zp false [5,23,30] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z904,(R (zp true [7,11,37] [] 0 0 (by decide)) u76 76),Z904,Z904⟩,⟨Z1514,(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),Z1514,Z1514⟩,⟨bk43.2.1.1.2.2.2,(zp true [28,31,41] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R Z3261 u111 111),(zp false [9,24,29] [] 0 0 (by decide)),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 9 (by decide)),(zp false [9,57,63] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z960,(zp true [7,14,25] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1537,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),Z1537,Z1537⟩,⟨bk109.1.2.2.1.1,(zp true [28,61,62] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z190,(zb 33 0 (by decide)),(zp false [20,24,33] [] 0 0 (by decide)),Z190⟩,⟨Z1107,(R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1107,Z1107⟩,⟨Z1624,(zp true [14,31,61] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨bk113.1.2.2.2.1,(zp false [9,57] [46] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R u16 Z358 16),(zb 61 0 (by decide)),(zp false [30,53,57] [] 0 0 (by decide)),(R u16 Z358 16)⟩,⟨Z1202,(R (zp true [11,25,37] [] 0 0 (by decide)) u76 76),Z1202,Z1202⟩,⟨Z1885,(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),Z1885,Z1885⟩,⟨Z2807,(zp false [3,30,51] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [22,55] [32] 0 1 (by decide)) u56 56) u120 120),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u92 Z1349 92),(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R Z2098 u120 120),(zp true [25,35,37] [] 0 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨bk109.2.2.2.2.2.1,(zp false [5,33,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 11 2 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1001,(zp true [7,21,25] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1567,(R (R (R (zp true [13,55,61] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1567,Z1567⟩,⟨bk109.2.1.2.2.1,(R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z247,(zb 38 2 (by decide)),(zp false [20,51,57] [] 0 0 (by decide)),Z247⟩,⟨Z1133,(R (R (R (zp true [11,13,59] [] 0 0 (by decide)) u76 76) u78 78) u124 124),Z1133,Z1133⟩,⟨(R Z1675 u80 80),(R (R (zp true [14,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨bk113.2.1.1.2.2.2,(zp false [23,29] [40] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z389,(zp true [7,31] [32] 0 1 (by decide)),Z389,Z389⟩,⟨Z1238,(R (zp true [11,28,38] [] 0 0 (by decide)) u76 76),Z1238,Z1238⟩,⟨Z1964,(zp true [21,41,62] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.2.2.2.1.1,(zp false [5,9,23] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z764,(zp true [31,61] [32] 0 1 (by decide)),Z764,Z764⟩,⟨(R u92 Z1390 92),(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2202,(R (zp true [25,59,61] [] 0 0 (by decide)) u124 124),Z2202,Z2202⟩,⟨Z3185,(zp false [6,20,53] [] 0 0 (by decide)),Z3185,Z3185⟩⟩⟩,⟨⟨⟨Z87,(zb 17 5 (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),Z87⟩,⟨(R u92 Z1030 92),(R (R (zp true [7,25,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1584,(zp true [14,21,26] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨(R u49 Z2505 49),(R (R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z296,(zb 44 0 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),Z296⟩,⟨Z1152,(R (zp true [11,19,25] [] 0 0 (by decide)) u76 76),Z1152,Z1152⟩,⟨Z1778,(zp true [19,26,62] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk49.2.2.1.2.1,(zp false [3,9,20] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z466,(R (zp true [11,31] [32] 0 1 (by decide)) u76 76),Z466,Z466⟩,⟨Z1279,(R (R (zp true [11,35,59] [] 0 0 (by decide)) u76 76) u124 124),Z1279,Z1279⟩,⟨Z1993,(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),Z1993,Z1993⟩,⟨(R Z2993 u124 124),(zp false [5,17,63] [] 0 0 (by decide)),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R u16 Z801 16) u48 48),(R (zp true [59,61] [16] 1 0 (by decide)) u124 124),(R (R u16 Z801 16) u48 48),(R (R u16 Z801 16) u48 48)⟩,⟨Z1471,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1471,Z1471⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3232,(zp false [9,20,23] [] 0 0 (by decide)),Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z150,(zb 26 2 (by decide)),(zp false [18,30,54] [] 0 0 (by decide)),Z150⟩,⟨Z1090,(zp true [7,28,62] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨Z1605,(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1605,Z1605⟩,⟨(R u113 Z2521 113),(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z333,(m.conC 3 (by decide)),(zp false [29,30,57] [] 0 0 (by decide)),Z333⟩,⟨Z1179,(R (R (zp true [11,21,59] [] 0 0 (by decide)) u76 76) u124 124),Z1179,Z1179⟩,⟨Z1849,(zp true [21,22,62] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2768,(zp false [3,18,51] [] 0 0 (by decide)),Z2768,Z2768⟩⟩,⟨⟨Z512,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z512,Z512⟩,⟨Z1324,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u76 76) u124 124),Z1324,Z1324⟩,⟨(R Z2046 u111 111),(R (R (zp true [25,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z3063,(zp false [5,23,57] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨Z908,(R (zp true [7,11,61] [] 0 0 (by decide)) u76 76),Z908,Z908⟩,⟨Z1518,(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),Z1518,Z1518⟩,⟨bk107.2.1.2.1.2.1,(zp true [28,35,41] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3265,(zp false [9,29,51] [] 0 0 (by decide)),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 3 5 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z983,(zp true [7,14,61] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1545,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u124 124),Z1545,Z1545⟩,⟨bk109.2.1.2.1.1,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z194,(zb 34 5 (by decide)),(zp false [20,29,30] [] 0 0 (by decide)),Z194⟩,⟨Z1111,(R (R (zp true [11,13,14] [] 0 0 (by decide)) u76 76) u78 78),Z1111,Z1111⟩,⟨Z1634,(zp true [14,35,61] [] 0 0 (by decide)),Z1634,Z1634⟩,⟨bk113.1.2.1.2.1,(zp false [18,20] [40] 1 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z365,(zb 61 4 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),Z365⟩,⟨Z1209,(R (zp true [11,25,61] [] 0 0 (by decide)) u76 76),Z1209,Z1209⟩,⟨Z1889,(zp true [21,35,41] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2830,(zp false [3,51,63] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [25,59] [16] 1 0 (by decide)) u124 124),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1353,(R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1353,Z1353⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp true [25,37,41] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z3153,(zp false [5,53,54] [] 0 0 (by decide)),Z3153,Z3153⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 13 0 (by decide)),(zp false [17,29,51] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1016,(R (R (zp true [7,21,55] [] 0 0 (by decide)) u56 56) u120 120),Z1016,Z1016⟩,⟨(R Z1571 u78 78),(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z264,(zb 41 0 (by decide)),(zp false [23,29,30] [] 0 0 (by decide)),Z264⟩,⟨Z1139,(R (zp true [11,14,21] [] 0 0 (by decide)) u76 76),Z1139,Z1139⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [14,61,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2637,(zp false [29,57] [40] 1 0 (by decide)),Z2637,Z2637⟩⟩,⟨⟨Z398,(R (R (zp true [7,55] [32] 0 0 (by decide)) u56 56) u120 120),Z398,Z398⟩,⟨(R Z1249 u120 120),(R (zp true [11,28,61] [] 0 0 (by decide)) u76 76),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1972,(R (zp true [21,59,61] [] 0 0 (by decide)) u124 124),Z1972,Z1972⟩,⟨Z2947,(zp false [5,9,33] [] 0 0 (by decide)),Z2947,Z2947⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u120 120),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1412,(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),Z1412,Z1412⟩,⟨Z2206,(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z2206,Z2206⟩,⟨Z3197,(zp false [6,29,51] [] 0 0 (by decide)),Z3197,Z3197⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 18 5 (by decide)),(zp false [18,23,24] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨(R u92 Z1035 92),(zp true [7,26,28] [] 0 0 (by decide)),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1588,(R (R (zp true [14,21,55] [] 0 0 (by decide)) u56 56) u120 120),Z1588,Z1588⟩,⟨bk113.1.1.1.1.2.2,(R (zp true [37,59,62] [] 0 0 (by decide)) u124 124),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z300,(zb 44 5 (by decide)),(zp false [23,54,63] [] 0 0 (by decide)),Z300⟩,⟨Z1158,(R (R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u76 76) u120 120),Z1158,Z1158⟩,⟨Z1782,(zp true [19,31,35] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.2.2.1.1.1,(zp false [3,9,57] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z477,(R (R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u76 76) u120 120),Z477,Z477⟩,⟨Z1293,(R (R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u76 76) u120 120),Z1293,Z1293⟩,⟨Z2017,(R (R (zp true [22,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z2017,Z2017⟩,⟨Z2997,(zp false [5,20,29] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,11,14] [] 0 0 (by decide)) u76 76),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1490,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1490,Z1490⟩,⟨bk107.1.2.1.2.2.2,(R (R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3238,(zp false [9,20,53] [] 0 0 (by decide)),Z3238,Z3238⟩⟩⟩,⟨⟨⟨Z160,(zb 28 1 (by decide)),(zp false [18,53,54] [] 0 0 (by decide)),Z160⟩,⟨Z1095,(zp true [7,31,62] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1609,(zp true [14,28,35] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk49.1.2.1.2.2.1,(R (zp true [59,61,62] [] 0 0 (by decide)) u124 124),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z340,(zb 57 3 (by decide)),(zp false [29,33,63] [] 0 0 (by decide)),Z340⟩,⟨Z1183,(R (zp true [11,22,26] [] 0 0 (by decide)) u76 76),Z1183,Z1183⟩,⟨Z1858,(R (zp true [21,25,59] [] 0 0 (by decide)) u124 124),Z1858,Z1858⟩,⟨Z2778,(zp false [3,20,51] [] 0 0 (by decide)),Z2778,Z2778⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (R (zp true [13,55] [32] 0 0 (by decide)) u56 56) u78 78) u120 120),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1333 u28 28),(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2050,(zp true [25,28,35] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R Z3076 u28 28),(zp false [5,29,33] [] 0 0 (by decide)),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z923,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Z923,Z923⟩,⟨Z1523,(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),Z1523,Z1523⟩,⟨bk45.2.1.1.1.1,(R (R (zp true [28,37,55] [] 0 0 (by decide)) u56 56) u120 120),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R Z3287 u48 48),(zp false [9,30,51] [] 0 0 (by decide)),(R Z3287 u48 48),(R Z3287 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 5 5 (by decide)),(zp false [17,20,29] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z988,(zp true [7,19,28] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1550,(R (R (zp true [13,38,59] [] 0 0 (by decide)) u78 78) u124 124),Z1550,Z1550⟩,⟨bk45.2.1.2.2.2.1,(zp true [31,37,61] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 35 3 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨Z1115,(R (R (zp true [11,13,25] [] 0 0 (by decide)) u76 76) u78 78),Z1115,Z1115⟩,⟨Z1653,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1653,Z1653⟩,⟨bk49.2.1.2.1.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨(R u16 Z370 16),(zb 62 1 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1224 u56 56),(R (zp true [11,26,41] [] 0 0 (by decide)) u76 76),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨bk45.1.2.1.1.1,(zp true [21,37,38] [] 0 0 (by decide)),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨(R Z2835 u120 120),(zp false [5,6,20] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u16 Z683 16),(zp true [26,61] [32] 0 1 (by decide)),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R Z1381 u28 28),(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [25,38,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3173,(zp false [6,9,57] [] 0 0 (by decide)),Z3173,Z3173⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 13 5 (by decide)),(zp false [17,30,63] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1022,(zp true [7,22,28] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z1575,(zp true [14,19,31] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨(R u112 (R Z2482 u111 111) 112),(R (R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩⟩,⟨⟨Z273,(zb 41 4 (by decide)),(zp false [23,29,54] [] 0 0 (by decide)),Z273⟩,⟨Z1144,(R (zp true [11,14,28] [] 0 0 (by decide)) u76 76),Z1144,Z1144⟩,⟨Z1754,(zp true [19,22,35] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨(R Z2654 u56 56),(zp false [3,5,23] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R Z405 u80 80),(zp true [7,61] [32] 0 1 (by decide)),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1253 u120 120),(R (zp true [11,31,38] [] 0 0 (by decide)) u76 76),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1982,(zp true [22,25,41] [] 0 0 (by decide)),Z1982,Z1982⟩,⟨Z2959,(zp false [5,9,63] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨(R u16 Z780 16),(R (R (zp true [41,55] [16] 0 0 (by decide)) u56 56) u120 120),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u92 Z1450 92),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u124 124),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨bk43.1.2.2.1.2.2,(zp true [26,31,37] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z3205,(zp false [6,57,63] [] 0 0 (by decide)),Z3205,Z3205⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 23 2 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1064,(zp true [7,26,61] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1592,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1592,Z1592⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp true [38,55,61] [] 0 0 (by decide)) u56 56) u120 120),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z314,(zb 48 2 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),Z314⟩,⟨Z1163,(R (zp true [11,21,22] [] 0 0 (by decide)) u76 76),Z1163,Z1163⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z495,(R (zp true [11,62] [32] 0 1 (by decide)) u76 76),Z495,Z495⟩,⟨Z1305,(R (zp true [11,38,61] [] 0 0 (by decide)) u76 76),Z1305,Z1305⟩,⟨Z2022,(R (R (zp true [22,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z2022,Z2022⟩,⟨bk43.2.2.2.1.2.1,(zp false [5,20,53] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,11,25] [] 0 0 (by decide)) u76 76),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1501,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1501,Z1501⟩,⟨Z2242,(zp true [26,61,62] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3244,(zp false [9,23,51] [] 0 0 (by decide)),Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z166,(zb 29 5 (by decide)),(zp false [20,23,29] [] 0 0 (by decide)),Z166⟩,⟨Z1099,(R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1099,Z1099⟩,⟨Z1613,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1613,Z1613⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,17] [40] 1 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z348,(zb 59 1 (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),Z348⟩,⟨Z1190,(R (R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u76 76) u120 120),Z1190,Z1190⟩,⟨Z1867,(zp true [21,26,37] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨(R Z2782 u120 120),(zp false [3,23,53] [] 0 0 (by decide)),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z559 u76 76),(zp true [14,31] [32] 0 1 (by decide)),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u92 Z1337 92),(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R (R Z2075 u48 48) u56 56),(zp true [25,28,62] [] 0 0 (by decide)),(R (R Z2075 u48 48) u56 56),(R (R Z2075 u48 48) u56 56)⟩,⟨bk45.2.2.2.2.1.1,(zp false [5,29,57] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z930,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z930,Z930⟩,⟨Z1527,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1527,Z1527⟩,⟨bk45.1.2.1.2.1,(R (R (zp true [28,41,55] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R u112 Z3300 112),(zp false [9,33,57] [] 0 0 (by decide)),(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(m.conC 4 (by decide)),(zp false [9,51,63] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z936,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),Z936,Z936⟩,⟨Z1534,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1534,Z1534⟩,⟨bk109.2.1.1.1.1,(R (R (zp true [28,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨Z186,(zb 31 2 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),Z186⟩,⟨Z1104,(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),Z1104,Z1104⟩,⟨Z1618,(zp true [14,31,38] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk113.1.2.1.2.2.2,(zp false [9,20] [40] 1 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z353,(zb 59 5 (by decide)),(zp false [29,57,63] [] 0 0 (by decide)),Z353⟩,⟨Z1198,(R (zp true [11,25,28] [] 0 0 (by decide)) u76 76),Z1198,Z1198⟩,⟨Z1880,(zp true [21,28,37] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z2787,(zp false [3,29,54] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [21,55] [32] 0 1 (by decide)) u56 56) u120 120),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u92 Z1346 92),(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2088,(R (zp true [25,31,59] [] 0 0 (by decide)) u124 124),Z2088,Z2088⟩,⟨bk109.2.2.2.1.1,(zp false [5,30,63] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z35,(zb 9 4 (by decide)),(zp false [17,23,29] [] 0 0 (by decide)),Z35⟩,⟨Z995,(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),Z995,Z995⟩,⟨Z1560,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z1560,Z1560⟩,⟨(R u112 bk109.2.2.1.1.1 112),(zp true [31,41,62] [] 0 0 (by decide)),(R u112 bk109.2.2.1.1.1 112),(R u112 bk109.2.2.1.1.1 112)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 37 4 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1128,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u76 76) u78 78),Z1128,Z1128⟩,⟨(R u92 Z1662 92),(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨bk113.2.1.2.1.1,(zp false [20,54] [40] 1 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z383,(zb 63 5 (by decide)),Z383,Z383⟩,⟨Z1232,(R (zp true [11,28,31] [] 0 0 (by decide)) u76 76),Z1232,Z1232⟩,⟨Z1943,(zp true [21,38,62] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨bk49.2.2.2.1.1,(zp false [5,9,17] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z730 16),(R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u120 120),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨(R u92 Z1387 92),(R (R (zp true [13,21,59] [] 0 0 (by decide)) u78 78) u124 124),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2178,(R (R (R (zp true [25,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z2178,Z2178⟩,⟨Z3182,(zp false [6,18,30] [] 0 0 (by decide)),Z3182,Z3182⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 17 1 (by decide)),(zp false [17,53,63] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1027,(zp true [7,25,28] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1581,(zp true [14,19,61] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk49.1.1.1.1.2.2,(zp true [35,61,62] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z292,(zb 42 3 (by decide)),(zp false [23,30,63] [] 0 0 (by decide)),Z292⟩,⟨Z1149,(R (zp true [11,14,61] [] 0 0 (by decide)) u76 76),Z1149,Z1149⟩,⟨Z1772,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1772,Z1772⟩,⟨(R Z2677 u120 120),(zp false [3,6,23] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [11,28] [16] 1 0 (by decide)) u76 76),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1267,(R (zp true [11,31,62] [] 0 0 (by decide)) u76 76),Z1267,Z1267⟩,⟨Z1990,(R (R (zp true [22,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1990,Z1990⟩,⟨Z2990,(zp false [5,17,30] [] 0 0 (by decide)),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z789 16),(R (R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120) u124 124),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1466,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Z1466,Z1466⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3210,(zp false [9,17,63] [] 0 0 (by decide)),Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z139,(zb 25 5 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),Z139⟩,⟨Z1077,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1077,Z1077⟩,⟨Z1602,(zp true [14,25,61] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp true [41,55,61] [] 0 0 (by decide)) u56 56) u120 120),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z329,(zb 53 4 (by decide)),(zp false [29,30,51] [] 0 0 (by decide)),Z329⟩,⟨Z1176,(R (zp true [11,21,38] [] 0 0 (by decide)) u76 76),Z1176,Z1176⟩,⟨Z1840,(R (R (zp true [19,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1840,Z1840⟩,⟨Z2754,(zp false [3,18,23] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨(R Z509 u76 76),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1314,(R (R (R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u76 76) u120 120) u124 124),Z1314,Z1314⟩,⟨Z2041,(R (R (zp true [22,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2041,Z2041⟩,⟨bk107.2.2.2.2.2.1,(zp false [5,23,33] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z905,(R (zp true [7,11,41] [] 0 0 (by decide)) u76 76),Z905,Z905⟩,⟨Z1515,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1515,Z1515⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp true [28,31,55] [] 0 0 (by decide)) u56 56) u120 120),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R Z3262 u111 111),(zp false [9,29,30] [] 0 0 (by decide)),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(m.conC 10 (by decide)),(zp false [17,18,23] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z967,(zp true [7,14,31] [] 0 0 (by decide)),Z967,Z967⟩,⟨Z1538,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1538,Z1538⟩,⟨bk109.1.2.1.2.2.1,(zp true [31,35,37] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨(R Z191 u76 76),(zb 33 1 (by decide)),(zp false [20,24,51] [] 0 0 (by decide)),(R Z191 u76 76)⟩,⟨Z1108,(R (zp true [7,59,61] [] 0 0 (by decide)) u124 124),Z1108,Z1108⟩,⟨Z1625,(zp true [14,31,62] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,20] [40] 1 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z359,(zb 61 1 (by decide)),(zp false [30,57,63] [] 0 0 (by decide)),Z359⟩,⟨Z1203,(R (zp true [11,25,38] [] 0 0 (by decide)) u76 76),Z1203,Z1203⟩,⟨Z1886,(zp true [21,28,62] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R Z2809 u56 56),(zp false [3,30,63] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [22,61] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1350,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1350,Z1350⟩,⟨Z2102,(zp true [25,35,38] [] 0 0 (by decide)),Z2102,Z2102⟩,⟨bk109.2.2.2.2.1,(zp false [5,51,53] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 11 3 (by decide)),(zp false [17,23,53] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z1002,(zp true [7,21,26] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨(R Z1568 u78 78),(R (R (R (zp true [13,55,62] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨bk109.2.1.2.2.2.1,(R (zp true [31,59,61] [] 0 0 (by decide)) u124 124),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩⟩,⟨⟨Z261,(zb 38 3 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),Z261⟩,⟨Z1134,(R (R (zp true [11,13,61] [] 0 0 (by decide)) u76 76) u78 78),Z1134,Z1134⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.1.1.2.1,(zp false [29,33] [40] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z391,(zp true [7,37] [32] 0 1 (by decide)),Z391,Z391⟩,⟨Z1239,(R (zp true [11,28,41] [] 0 0 (by decide)) u76 76),Z1239,Z1239⟩,⟨Z1965,(R (R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1965,Z1965⟩,⟨bk113.2.2.2.1.2.1,(zp false [5,9,24] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(zp true [31,62] [32] 0 1 (by decide)),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u92 Z1391 92),(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2203,(R (zp true [25,59,62] [] 0 0 (by decide)) u124 124),Z2203,Z2203⟩,⟨Z3186,(zp false [6,23,29] [] 0 0 (by decide)),Z3186,Z3186⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 18 0 (by decide)),(zp false [18,20,30] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1031,(R (zp true [7,25,59] [] 0 0 (by decide)) u124 124),Z1031,Z1031⟩,⟨Z1585,(zp true [14,21,28] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk113.1.1.1.2.1,(R (R (zp true [37,55,61] [] 0 0 (by decide)) u56 56) u120 120),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨(R Z297 u78 78),(zb 44 1 (by decide)),(zp false [23,51,57] [] 0 0 (by decide)),(R Z297 u78 78)⟩,⟨Z1154,(R (zp true [11,19,26] [] 0 0 (by decide)) u76 76),Z1154,Z1154⟩,⟨Z1779,(zp true [19,28,35] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.2.2.1.2.1,(zp false [3,9,23] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z471,(R (zp true [11,41] [16] 1 0 (by decide)) u76 76),Z471,Z471⟩,⟨Z1281,(R (zp true [11,35,61] [] 0 0 (by decide)) u76 76),Z1281,Z1281⟩,⟨Z1994,(R (R (zp true [22,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1994,Z1994⟩,⟨(R Z2994 u124 124),(zp false [5,18,29] [] 0 0 (by decide)),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R u16 Z803 16) u48 48),(R (zp true [59,61] [32] 0 1 (by decide)) u124 124),(R (R u16 Z803 16) u48 48),(R (R u16 Z803 16) u48 48)⟩,⟨Z1477,(R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1477,Z1477⟩,⟨bk107.1.2.2.1.2.1,(R (zp true [26,38,59] [] 0 0 (by decide)) u124 124),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3234,(zp false [9,20,24] [] 0 0 (by decide)),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z156,(zb 26 4 (by decide)),(zp false [18,30,63] [] 0 0 (by decide)),Z156⟩,⟨Z1091,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1091,Z1091⟩,⟨Z1606,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1606,Z1606⟩,⟨Z2522,(R (R (R (zp true [55,59,61] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z2522,Z2522⟩⟩,⟨⟨Z334,(m.conC 9 (by decide)),(zp false [29,30,63] [] 0 0 (by decide)),Z334⟩,⟨Z1180,(R (zp true [11,21,61] [] 0 0 (by decide)) u76 76),Z1180,Z1180⟩,⟨Z1850,(zp true [21,25,28] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2769,(zp false [3,18,54] [] 0 0 (by decide)),Z2769,Z2769⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1325,(R (R (zp true [11,59,62] [] 0 0 (by decide)) u76 76) u124 124),Z1325,Z1325⟩,⟨(R Z2047 u111 111),(R (zp true [25,26,59] [] 0 0 (by decide)) u124 124),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z3073,(zp false [5,23,63] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨Z920,(R (zp true [7,11,62] [] 0 0 (by decide)) u76 76),Z920,Z920⟩,⟨Z1519,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1519,Z1519⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(R (R (zp true [28,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,⟨Z3268,(zp false [9,29,53] [] 0 0 (by decide)),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 5 0 (by decide)),(zp false [17,18,54] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z984,(zp true [7,14,62] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1546,(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),Z1546,Z1546⟩,⟨(R (R u109 Z2328 109) u111 111),(zp true [31,37,38] [] 0 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 35 0 (by decide)),(zp false [20,29,33] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1112,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u76 76) u78 78),Z1112,Z1112⟩,⟨(R u16 Z1639 16),(zp true [14,35,62] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2574,(zp false [20,23] [40] 1 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨Z366,(zb 61 5 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),Z366⟩,⟨Z1213,(R (zp true [11,25,62] [] 0 0 (by decide)) u76 76),Z1213,Z1213⟩,⟨Z1890,(R (R (zp true [21,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1890,Z1890⟩,⟨Z2831,(zp false [3,53,57] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [25,59] [32] 0 1 (by decide)) u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1358,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u124 124),Z1358,Z1358⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp true [25,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3158,(zp false [5,53,57] [] 0 0 (by decide)),Z3158,Z3158⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 13 1 (by decide)),(zp false [17,29,53] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨(R u92 Z1017 92),(R (zp true [7,21,59] [] 0 0 (by decide)) u124 124),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1572,(zp true [14,19,22] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z267,(zb 41 1 (by decide)),(zp false [23,29,33] [] 0 0 (by decide)),Z267⟩,⟨Z1140,(R (zp true [11,14,22] [] 0 0 (by decide)) u76 76),Z1140,Z1140⟩,⟨Z1731,(R (R (zp true [19,21,55] [] 0 0 (by decide)) u56 56) u120 120),Z1731,Z1731⟩,⟨Z2648,(zp false [54,63] [40] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨(R Z400 u80 80),(R (R (zp true [7,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1250 u120 120),(R (zp true [11,28,62] [] 0 0 (by decide)) u76 76),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1973,(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),Z1973,Z1973⟩,⟨Z2950,(zp false [5,9,51] [] 0 0 (by decide)),Z2950,Z2950⟩⟩,⟨⟨(R Z776 u111 111),(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u92 Z1440 92),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨bk43.1.2.2.2.2.2,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3199,(zp false [6,29,53] [] 0 0 (by decide)),Z3199,Z3199⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 20 1 (by decide)),(zp false [18,23,29] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1038,(zp true [7,26,31] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1589,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z1589,Z1589⟩,⟨bk113.1.1.1.1.2.1,(zp true [37,61,62] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z308,(m.conC 4 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),Z308⟩,⟨Z1159,(R (R (zp true [11,19,59] [] 0 0 (by decide)) u76 76) u124 124),Z1159,Z1159⟩,⟨Z1784,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1784,Z1784⟩,⟨bk113.2.2.2.1.1,(zp false [3,9,63] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z478,(R (zp true [11,61] [32] 0 1 (by decide)) u76 76),Z478,Z478⟩,⟨Z1301,(R (zp true [11,37,61] [] 0 0 (by decide)) u76 76),Z1301,Z1301⟩,⟨Z2018,(zp true [22,37,61] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R Z2998 u124 124),(zp false [5,20,30] [] 0 0 (by decide)),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,11,19] [] 0 0 (by decide)) u76 76),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1491,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1491,Z1491⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp true [26,55,61] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3239,(zp false [9,20,57] [] 0 0 (by decide)),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z161,(zb 28 2 (by decide)),(zp false [18,53,57] [] 0 0 (by decide)),Z161⟩,⟨Z1096,(zp true [7,35,41] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1610,(zp true [14,28,37] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk49.1.2.1.2.1,(zp false [20] [40,46] 1 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z343,(zb 57 4 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),Z343⟩,⟨Z1184,(R (zp true [11,22,28] [] 0 0 (by decide)) u76 76),Z1184,Z1184⟩,⟨Z1859,(zp true [21,25,62] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2779,(zp false [3,20,57] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (R (zp true [13,55] [32] 0 1 (by decide)) u56 56) u78 78) u120 120),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u92 Z1334 92),(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2053,(zp true [25,28,37] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨(R Z3077 u28 28),(zp false [5,29,51] [] 0 0 (by decide)),(R Z3077 u28 28),(R Z3077 u28 28)⟩⟩,⟨⟨Z926,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z926,Z926⟩,⟨Z1524,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1524,Z1524⟩,⟨bk45.1.2.2.1.2.2,(zp true [28,37,62] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R (R Z3288 u48 48) u56 56),(zp false [9,30,57] [] 0 0 (by decide)),(R (R Z3288 u48 48) u56 56),(R (R Z3288 u48 48) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 6 0 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z989,(zp true [7,19,31] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1552,(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),Z1552,Z1552⟩,⟨bk45.2.1.2.1.2.2,(R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u120 120),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 37 0 (by decide)),(zp false [20,29,57] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨Z1122,(R (R (zp true [11,13,26] [] 0 0 (by decide)) u76 76) u78 78),Z1122,Z1122⟩,⟨Z1655,(zp true [14,37,61] [] 0 0 (by decide)),Z1655,Z1655⟩,⟨bk49.2.1.2.1.1,(zp false [20,33] [40] 1 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨Z372,(zb 62 2 (by decide)),Z372,Z372⟩,⟨(R Z1225 u56 56),(R (R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u76 76) u120 120),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨bk109.1.1.2.1.1,(R (R (zp true [21,37,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2836 u120 120),(zp false [5,6,23] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u16 Z685 16),(zp true [28,31] [16] 1 0 (by decide)),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R Z1382 u28 28),(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2155,(R (R (zp true [25,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z2155,Z2155⟩,⟨Z3176,(zp false [6,17,20] [] 0 0 (by decide)),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 14 3 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨(R u92 Z1023 92),(zp true [7,22,35] [] 0 0 (by decide)),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1576,(zp true [14,19,35] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(R (R (zp true [35,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩⟩,⟨⟨Z276,(zb 41 5 (by decide)),(zp false [23,29,57] [] 0 0 (by decide)),Z276⟩,⟨Z1145,(R (zp true [11,14,31] [] 0 0 (by decide)) u76 76),Z1145,Z1145⟩,⟨Z1755,(R (R (zp true [19,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1755,Z1755⟩,⟨Z2664,(zp false [3,5,29] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,62] [16] 1 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1254,(R (zp true [11,31,41] [] 0 0 (by decide)) u76 76),Z1254,Z1254⟩,⟨Z1983,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1983,Z1983⟩,⟨Z2962,(zp false [5,17,20] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨(R u16 Z782 16),(R (R (zp true [41,55] [16] 1 0 (by decide)) u56 56) u120 120),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R u92 (R Z1462 u76 76) 92) u124 124),(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),(R (R u92 (R Z1462 u76 76) 92) u124 124),(R (R u92 (R Z1462 u76 76) 92) u124 124)⟩,⟨bk43.1.2.1.2.2.2,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u120 120),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3206,(zp false [9,17,20] [] 0 0 (by decide)),Z3206,Z3206⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 24 0 (by decide)),(zp false [18,23,63] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1065,(zp true [7,26,62] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1593,(zp true [14,25,31] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨bk113.1.1.2.1.1,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z317,(zb 48 4 (by decide)),(zp false [24,29,63] [] 0 0 (by decide)),Z317⟩,⟨Z1164,(R (zp true [11,21,25] [] 0 0 (by decide)) u76 76),Z1164,Z1164⟩,⟨bk107.1.1.2.2.1.1,(zp true [19,37,41] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z505,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z505,Z505⟩,⟨Z1306,(R (R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u76 76) u120 120),Z1306,Z1306⟩,⟨Z2025,(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),Z2025,Z2025⟩,⟨bk43.2.2.2.2.2.1,(zp false [5,20,57] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,11,26] [] 0 0 (by decide)) u76 76),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1506,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1506,Z1506⟩,⟨bk43.2.1.2.1.2.1,(zp true [28,31,35] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3246,(zp false [9,23,53] [] 0 0 (by decide)),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z167,(zb 30 1 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),Z167⟩,⟨Z1100,(zp true [7,37,61] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1614,(zp true [14,28,61] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,20] [40] 1 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z349,(zb 59 2 (by decide)),(zp false [29,51,63] [] 0 0 (by decide)),Z349⟩,⟨Z1192,(R (R (zp true [11,22,59] [] 0 0 (by decide)) u76 76) u124 124),Z1192,Z1192⟩,⟨Z1869,(zp true [21,26,41] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R Z2783 u120 120),(zp false [3,24,29] [] 0 0 (by decide)),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u16 Z566 16),(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1342,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1342,Z1342⟩,⟨(R u112 Z2077 112),(zp true [25,31,35] [] 0 0 (by decide)),(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨bk45.2.2.2.1.1,(zp false [5,29,63] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z931,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z931,Z931⟩,⟨Z1528,(R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1528,Z1528⟩,⟨bk45.2.1.1.2.2.2,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R u112 Z3306 112),(zp false [9,33,63] [] 0 0 (by decide)),(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
