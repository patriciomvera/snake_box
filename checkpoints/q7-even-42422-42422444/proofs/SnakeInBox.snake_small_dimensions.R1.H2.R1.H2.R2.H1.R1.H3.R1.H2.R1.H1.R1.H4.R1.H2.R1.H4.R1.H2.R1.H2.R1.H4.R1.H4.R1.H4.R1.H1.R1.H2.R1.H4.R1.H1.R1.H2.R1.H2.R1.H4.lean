import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s40691 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 210014640521278) (lf 8781623061066245931070) (lf 90117)) (node (lf 12819095707) (lf 12214255627) (lf 12819095707) (lf 12819095707)) (node (lf 1679557) (lf 7527109337371195686940) (lf 1679557) (lf 1679557)) (node (lf 6510338135) (lf 9150593984532266614870) (lf 6510338135) (lf 6510338135))) (node (node (lf 684626317392527492) (lf 3211569) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102816082665643) (lf 1080962875944468532) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634004080183119200394) (lf 126456320278586) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108203214782563847118798886) (lf 8560289124092278980616) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1450129) (lf 3473761) (lf 1450129) (lf 1450129)) (node (lf 1369155862660497424) (lf 1035951068658057312) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14027432081) (lf 7896161321232462676012) (lf 14027432081) (lf 14027432081)) (node (lf 1941739) (lf 8560145015501272629268) (lf 1941739) (lf 1941739))) (node (node (lf 7896026205551489900678) (lf 702645113813434392) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 32439015923739) (lf 7822338305145354944536) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076798001593970114710) (lf 8265096208204882935862) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445818464106941382832) (lf 7969885237237047148570) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1138823) (lf 3514795) (lf 8781695123058330501190) (lf 1138823)) (node (lf 1843345) (lf 15436144742) (lf 1843345) (lf 1843345)) (node (lf 13893165251) (lf 8855392004271011168284) (lf 13893165251) (lf 13893165251)) (node (lf 1585320401457348688) (lf 855760902866583564) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 95118293082253) (lf 3211583) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 1080963973643681803) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871749) (lf 136353669906516) (lf 130305886871749) (lf 130305886871749)) (node (lf 9076870068535266394278) (lf 6051207673089068548108) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1220629) (lf 3457387) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 1117021358502264843) (lf 12148170915) (lf 12148170915)) (node (lf 1761491) (lf 7896026217641687826484) (lf 1761491) (lf 1761491)) (node (lf 7449960527) (lf 6272631657866327261206) (lf 7449960527) (lf 7449960527))) (node (node (lf 10268893321) (lf 963853888912556043) (lf 10268893321) (lf 10268893321)) (node (lf 4094124077) (lf 8486511163792654336024) (lf 4094124077) (lf 4094124077)) (node (lf 119311441764505) (lf 7822338323837052616762) (lf 119311441764505) (lf 119311441764505)) (node (lf 1859795) (lf 7453376409769309945894) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1409392645) (lf 3162391) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 837764098019508268) (lf 1351717) (lf 1351717)) (node (lf 15638143175) (lf 102266124582956) (lf 15638143175) (lf 15638143175)) (node (lf 1925347) (lf 6493884492663606050824) (lf 1925347) (lf 1925347))) (node (node (lf 647199) (lf 3195211) (lf 647199) (lf 647199)) (node (lf 792728653582860428) (lf 1053954472319729740) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 6715425585324827770924) (lf 5302214727) (lf 5302214727)) (node (lf 16712081641) (lf 7969732107153134878732) (lf 16712081641) (lf 16712081641))) (node (node (lf 117108257235077) (lf 3424627) (lf 117108257235077) (lf 117108257235077)) (node (lf 99517749035156) (lf 102264782405656) (lf 99517749035156) (lf 99517749035156)) (node (lf 972894631594852500) (lf 8265060178308352278580) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 62129856946281) (lf 7969786155846221561878) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10537361555) (lf 774704907143184412) (lf 10537361555) (lf 10537361555)) (node (lf 1564849) (lf 131951865233436) (lf 1564849) (lf 1564849)) (node (lf 9150593986187843240088) (lf 8265096220299510841420) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 7986798647) (lf 8560181056392919564330) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 73735) (lf 3195173) (lf 73735) (lf 73735)) (node (lf 10847144912193109417990) (lf 819754097556504628) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1044953874094915720) (lf 128654940913716) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15906414757) (lf 7010510420318724866056) (lf 15906414757) (lf 15906414757))) (node (node (lf 1695919) (lf 3473749) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 1080980468130512980) (lf 11879702699) (lf 11879702699)) (node (lf 8781650092566125297862) (lf 8633895976193365557292) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407411962027) (lf 6493929535256949604372) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 84022336846697872777953286) (lf 3473789) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1107989974220161190) (lf 6862999526919656341528) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135804653084887) (lf 8855446060660679245876) (lf 135804653084887) (lf 135804653084887)) (node (lf 141303419363561) (lf 8560181045397803286550) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 86322065875085) (lf 1053928083772227612) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 7822230220953321111580) (lf 14161600707) (lf 14161600707)) (node (lf 6510321741) (lf 8486466160781729382484) (lf 6510321741) (lf 6510321741)) (node (lf 140754200477928) (lf 8191291214212866113584) (lf 140754200477928) (lf 140754200477928))))) (node (node (node (node (lf 155659) (lf 17248952545) (lf 8781587035567761784900) (lf 155659)) (node (lf 14966841503) (lf 12483387450) (lf 14966841503) (lf 14966841503)) (node (lf 1613957) (lf 8486340029205837201436) (lf 1613957) (lf 1613957)) (node (lf 12913153249393488019486) (lf 8855491115348650704982) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 352267) (lf 3391797) (lf 352267) (lf 352267)) (node (lf 129205167038635) (lf 918834388602028086) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921869) (lf 116561923440716) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407277777095) (lf 6124985642184786214924) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1543675923) (lf 3359079) (lf 1543675923) (lf 1543675923)) (node (lf 16174686383) (lf 1080987064931844192) (lf 16174686383) (lf 16174686383)) (node (lf 15101206673) (lf 9150548925446248644652) (lf 15101206673) (lf 15101206673)) (node (lf 16175177933) (lf 7969903248337021779988) (lf 16175177933) (lf 16175177933))) (node (node (lf 1677910037) (lf 774702701744422923) (lf 1677910037) (lf 1677910037)) (node (lf 11584825526706189451290) (lf 9150503878454858579992) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 48934106603545) (lf 9150539923744552026166) (lf 48934106603545) (lf 48934106603545)) (node (lf 958547) (lf 7969759141945038684196) (lf 958547) (lf 958547)))) (node (node (node (lf 1204363) (lf 3260681) (lf 8191327260602071187536) (lf 1204363)) (node (lf 2885984291) (lf 15704612970) (lf 2885984291) (lf 2885984291)) (node (lf 15503843527) (lf 9150548916650155622428) (lf 15503843527) (lf 15503843527)) (node (lf 123710025179345) (lf 999907976779907142) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112710479093893) (lf 3547567) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421238059478307651620) (lf 954865384912748602) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793800333) (lf 131955757547606) (lf 121509793800333) (lf 121509793800333)) (node (lf 9076870067985174806694) (lf 7010438364923710062604) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 46732801155093) (lf 3244399) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 85772107743256) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 8855256909476329340980) (lf 1728659) (lf 1728659)) (node (lf 132507192090799) (lf 8191102048734865047574) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14563877013) (lf 1008889888743620632) (lf 14563877013) (lf 14563877013)) (node (lf 4094009373) (lf 9150638986443679940632) (lf 4094009373) (lf 4094009373)) (node (lf 16711885015) (lf 9150503897146556252218) (lf 16711885015) (lf 16711885015)) (node (lf 991349) (lf 8781559997477323096102) (lf 991349) (lf 991349)))) (node (node (node (lf 9463472261) (lf 3293463) (lf 9463472261) (lf 9463472261)) (node (lf 11611185315) (lf 963864884028997643) (lf 11611185315) (lf 11611185315)) (node (lf 15638077637) (lf 123156845821996) (lf 15638077637) (lf 15638077637)) (node (lf 15504007363) (lf 7674476113383164837896) (lf 15504007363) (lf 15504007363))) (node (node (lf 1187975) (lf 3391821) (lf 1187975) (lf 1187975)) (node (lf 1062946280693858444) (lf 1117004867103031372) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731143) (lf 7896017206044386557996) (lf 7449731143) (lf 7449731143)) (node (lf 1925227) (lf 7453250294686092181516) (lf 1925227) (lf 1925227))) (node (node (lf 117110136348821) (lf 3375481) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228309031) (lf 123155503644696) (lf 4228309031) (lf 4228309031)) (node (lf 52232775721031) (lf 9150503893848021368884) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129856913457) (lf 7231979443291280621590) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12550660251) (lf 837755296490422283) (lf 12550660251) (lf 12550660251)) (node (lf 17181425840) (lf 6862963500321660567580) (lf 17181425840) (lf 17181425840)) (node (lf 14832722075) (lf 9150539935839179931724) (lf 14832722075) (lf 14832722075)) (node (lf 16712130743) (lf 8781650071668893925418) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1122439) (lf 3227943) (lf 1122439) (lf 1122439)) (node (lf 127005875364007) (lf 954862086377865268) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829040083011) (lf 112162400469046) (lf 58829040083011) (lf 58829040083011)) (node (lf 129757540286628) (lf 7969786148149640167432) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 3288473613) (lf 3408215) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 1008923973604081750) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192721) (lf 7822257251347178405932) (lf 62128917192721) (lf 62128917192721)) (node (lf 1071986469458690218) (lf 7969669061156398088212) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 84023517546408279781031942) (lf 3383707) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653868811560468630) (lf 8486313005409049673752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976631495) (lf 8855491096656953032756) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303419363505) (lf 8560199059796312801302) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1302559) (lf 1080949679992307723) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 8633886960198017777692) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241755165) (lf 8486511196778003169364) (lf 6241755165) (lf 6241755165)) (node (lf 958557) (lf 8560289146082511536176) (lf 958557) (lf 958557))))) (node (node (node (node (lf 548883) (lf 3187075) (lf 8191291226307494019142) (lf 548883)) (node (lf 1843359) (lf 14227767307) (lf 1843359) (lf 1843359)) (node (lf 14295801989) (lf 7822338307344378200092) (lf 14295801989) (lf 14295801989)) (node (lf 14967038159) (lf 9150621011627589025888) (lf 14967038159) (lf 14967038159))) (node (node (lf 1400971) (lf 3178809) (lf 1400971) (lf 1400971)) (node (lf 6862972516324592599178) (lf 963870384875814966) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 59928820162573) (lf 128656551526476) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407143526599) (lf 7231790286609372577804) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 12013707411) (lf 3178857) (lf 12013707411) (lf 12013707411)) (node (lf 16174686353) (lf 1117015862219309152) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 8855473077860397006892) (lf 1728595) (lf 1728595)) (node (lf 15906480301) (lf 8191327227616722354196) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972893719) (lf 819738704393715736) (lf 5972893719) (lf 5972893719)) (node (lf 105015911211163) (lf 8634031073187070640152) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769429) (lf 8486511180285328752694) (lf 66526963769429) (lf 66526963769429)) (node (lf 974899) (lf 8560262117887677497380) (lf 974899) (lf 974899)))) (node (node (node (lf 1597587) (lf 3260685) (lf 8781650092559614853200) (lf 1597587)) (node (lf 12013838499) (lf 16643981319) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489704943750) (lf 9150593952646429409308) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15101272273) (lf 1071971068376105040) (lf 15101272273) (lf 15101272273))) (node (node (lf 7526974222789667537028) (lf 3293509) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292645) (lf 1053944576715079738) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 131956428636256) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 197920146923622) (lf 7969669056758351577100) (lf 197920146923622) (lf 197920146923622))) (node (node (lf 99516071190675) (lf 3375473) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 6862891440528599253016) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 7896044232040197341236) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 131407411994799) (lf 7674611229068567592982) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 32437673631771) (lf 1080947482513244184) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228309039) (lf 100066027552796) (lf 4228309039) (lf 4228309039)) (node (lf 136904298930389) (lf 9150539925943575281722) (lf 136904298930389) (lf 136904298930389)) (node (lf 991351) (lf 8191327237512327004198) (lf 991351) (lf 991351)))) (node (node (node (lf 10000375941) (lf 3277083) (lf 10000375941) (lf 10000375941)) (node (lf 11611185285) (lf 1035922481624170540) (lf 11611185285) (lf 11611185285)) (node (lf 15637979273) (lf 136350985551916) (lf 15637979273) (lf 15637979273)) (node (lf 15638225093) (lf 7969660047360073564168) (lf 15638225093) (lf 15638225093))) (node (node (lf 1302667) (lf 3178833) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 1008922874092453972) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 8855247897879028072492) (lf 14966989007) (lf 14966989007)) (node (lf 13355938164705535475786) (lf 8560081960708442816524) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 7822230220957885309074) (lf 3473785) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015642841255) (lf 136349643374616) (lf 105015642841255) (lf 105015642841255)) (node (lf 65427317907527) (lf 8634031088580233429044) (lf 65427317907527) (lf 65427317907527)) (node (lf 62129454063665) (lf 8191210135125922136086) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 15944730714125) (lf 954848891969896476) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644342851) (lf 8264916049926136627228) (lf 6644342851) (lf 6644342851)) (node (lf 14161633435) (lf 8855446073854818779212) (lf 14161633435) (lf 14161633435)) (node (lf 1117028512710705334) (lf 8781505959779352690736) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 1122313) (lf 3162411) (lf 1122313) (lf 1122313)) (node (lf 1035927981531652230) (lf 1008905281906409524) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893214411) (lf 126456051843126) (lf 13893214411) (lf 13893214411)) (node (lf 61029942616135) (lf 7453367386077380771848) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 5436219409) (lf 3342681) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 1053959969609433174) (lf 16040452263) (lf 16040452263)) (node (lf 12396716473473078771728) (lf 8633913990591875072044) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1941613) (lf 8559982885914686996500) (lf 1941613) (lf 1941613))) (node (node (lf 118208171548823) (lf 3506559) (lf 118208171548823) (lf 118208171548823)) (node (lf 8120606745) (lf 7822239225953552613400) (lf 8120606745) (lf 8120606745)) (node (lf 122609976533143) (lf 7822338321638029361206) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419314385) (lf 8781587010278994346006) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 4228112407) (lf 11543830572) (lf 4228112407) (lf 4228112407)) (node (lf 1459212463387459588) (lf 7527091322972686172188) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1810589) (lf 8634112170965712289876) (lf 1810589) (lf 1810589)) (node (lf 1711431637323710524) (lf 8560181067388035842110) (lf 1711431637323710524) (lf 1711431637323710524))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 8560262136579375169606) (lf 1138821)) (node (lf 1843357) (lf 14362435670) (lf 1843357) (lf 1843357)) (node (lf 12027736546106338197510) (lf 9150503880653881835548) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 53332690051153) (lf 9150639029324633423974) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 80999653353768227677749252) (lf 3391803) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633913991695749628042) (lf 1035927979182309430) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100344827939109294114897932) (lf 123159530176596) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 135805726941351) (lf 7969660049559096819724) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14161207443) (lf 3342697) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 1080992562489983082) (lf 3959857203) (lf 3959857203)) (node (lf 14430150867) (lf 9150666019036560490540) (lf 14430150867) (lf 14430150867)) (node (lf 62129856929871) (lf 6493947550754970746902) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5972893705) (lf 954846692946640920) (lf 5972893705) (lf 5972893705)) (node (lf 104466155389082) (lf 8486466127796380549144) (lf 104466155389082) (lf 104466155389082)) (node (lf 12691900407449987498008) (lf 8634112154473037873206) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 13651122103079349665842) (lf 7969849215037097885734) (lf 13651122103079349665842) (lf 13651122103079349665842)))) (node (node (node (lf 872488965) (lf 3244303) (lf 8781695132953935151192) (lf 872488965)) (node (lf 15235080355) (lf 810742494416699403) (lf 15235080355) (lf 15235080355)) (node (lf 13356277897) (lf 9150638988642703196188) (lf 13356277897) (lf 13356277897)) (node (lf 6913024067) (lf 5534653800828964536328) (lf 6913024067) (lf 6913024067))) (node (node (lf 253969) (lf 3260743) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 963882479772155980) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 136354877866086) (lf 5436465227) (lf 5436465227)) (node (lf 16712016103) (lf 6272586616372495335436) (lf 16712016103) (lf 16712016103))) (node (node (lf 117110136283283) (lf 3482023) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568025196665124454420) (lf 9150287705672744402968) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 117112149942421) (lf 8855274923874838855732) (lf 117112149942421) (lf 117112149942421)) (node (lf 1080995317913600174) (lf 7010555464011580047382) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 87421711769747) (lf 10470088732) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325087) (lf 117658213859356) (lf 12819325087) (lf 12819325087)) (node (lf 16711950553) (lf 9150593969139103825978) (lf 16711950553) (lf 16711950553)) (node (lf 974951) (lf 8781695105466144456742) (lf 974951) (lf 974951)))) (node (node (node (lf 13221666949) (lf 3440925) (lf 13221666949) (lf 13221666949)) (node (lf 56628540203047) (lf 1080958477897957420) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638143113) (lf 116560312827956) (lf 15638143113) (lf 15638143113)) (node (lf 15235326117) (lf 8191029983444245594120) (lf 15235326117) (lf 15235326117))) (node (node (lf 1433735) (lf 3342673) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 1053958868151468043) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 7822239236948668891180) (lf 16040714443) (lf 16040714443)) (node (lf 13355938164155175485482) (lf 8781623033578455236620) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1237015) (lf 3375485) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 7822194189957278826520) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511405016791359471638) (lf 8855401024664405458996) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13577312604388730732592) (lf 7674728322658879438870) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10478164998020038557708) (lf 1008892087498440732) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 13624713411) (lf 9150359765465805717532) (lf 13624713411) (lf 13624713411)) (node (lf 120960373571738) (lf 8855491109851092566092) (lf 120960373571738) (lf 120960373571738)) (node (lf 8121032793) (lf 8560181059691454447664) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1188963496369373188) (lf 3309867) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 58827831877675) (lf 1053941275965161483) (lf 58827831877675) (lf 58827831877675)) (node (lf 15772262603) (lf 112162668904506) (lf 15772262603) (lf 15772262603)) (node (lf 56631493189671) (lf 8191291192222633558024) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 14026940557) (lf 3342687) (lf 14026940557) (lf 14026940557)) (node (lf 1369121227842879504) (lf 1080981565829988363) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15101206735) (lf 8265060173910305767468) (lf 15101206735) (lf 15101206735)) (node (lf 7584194637) (lf 8560081965106489327636) (lf 7584194637) (lf 7584194637))) (node (node (lf 118209782210711) (lf 98965106622475) (lf 118209782210711) (lf 118209782210711)) (node (lf 33539064422427) (lf 7822257240352062128152) (lf 33539064422427) (lf 33539064422427)) (node (lf 8191327264458147414166) (lf 8633995060882726027318) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445818464107210014928) (lf 8560289131788860375062) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1302679) (lf 12080701492) (lf 1302679) (lf 1302679)) (node (lf 117111747289283) (lf 8486322014807327686684) (lf 117111747289283) (lf 117111747289283)) (node (lf 14832804045) (lf 9150639019429028773972) (lf 14832804045) (lf 14832804045)) (node (lf 17181802716) (lf 8191291221909447508030) (lf 17181802716) (lf 17181802716)))))) (node (node (node (node (node (lf 155653) (lf 17249018097) (lf 8781650082664010203198) (lf 155653)) (node (lf 14966579355) (lf 12214951990) (lf 14966579355) (lf 14966579355)) (node (lf 13758931077) (lf 7822257242551085383708) (lf 13758931077) (lf 13758931077)) (node (lf 53332690001951) (lf 8634112172065223917654) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1138699) (lf 3244337) (lf 1138699) (lf 1138699)) (node (lf 129204361732267) (lf 1116991672695062580) (lf 129204361732267) (lf 129204361732267)) (node (lf 1679437) (lf 128655343566906) (lf 1679437) (lf 1679437)) (node (lf 108203214782563847118569510) (lf 5534689831825006821388) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1712273) (lf 3490145) (lf 1712273) (lf 1712273)) (node (lf 1369155862660481040) (lf 1035951068926492768) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 132506252353741) (lf 8634031084182186917932) (lf 132506252353741) (lf 132506252353741)) (node (lf 15906726093) (lf 8191246162823429537812) (lf 15906726093) (lf 15906726093))) (node (node (lf 7896026205551422750854) (lf 702645106632753163) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11584834534455804051498) (lf 7896125281440327368728) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1777753) (lf 8486457137089800208438) (lf 1777753) (lf 1777753)) (node (lf 9445818463007429755056) (lf 8560181047596826542106) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 1204359) (lf 3178761) (lf 8560226109981379395658) (lf 1204359)) (node (lf 1008893188419813520) (lf 15435874315) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 14430036163) (lf 9150539909450900865052) (lf 14430036163) (lf 14430036163)) (node (lf 1585320401457315920) (lf 936825696159399948) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 112710479126669) (lf 3244351) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741897609229) (lf 1116992772206690358) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 123159664394326) (lf 112713566560397) (lf 112713566560397)) (node (lf 8781695141208057757862) (lf 6124994649384040972300) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 46731190509587) (lf 3506539) (lf 46731190509587) (lf 46731190509587)) (node (lf 12148170899) (lf 1117021359777448042) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 8264961099116549947444) (lf 14430134467) (lf 14430134467)) (node (lf 110620845065368920025317422) (lf 6493992586751244533782) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14563877015) (lf 963853892469833752) (lf 14563877015) (lf 14563877015)) (node (lf 4094124061) (lf 8855446045267516456984) (lf 4094124061) (lf 4094124061)) (node (lf 15101272279) (lf 7896125300132025040954) (lf 15101272279) (lf 15101272279)) (node (lf 1859763) (lf 7674737338654227218470) (lf 1859763) (lf 1859763)))) (node (node (node (lf 4630618117) (lf 3211543) (lf 4630618117) (lf 4630618117)) (node (lf 1315075282931302404) (lf 918828887084204043) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 14564253833) (lf 112161729380396) (lf 14564253833) (lf 14564253833)) (node (lf 1859779) (lf 7010393326728413020168) (lf 1859779) (lf 1859779))) (node (node (lf 647215) (lf 3244363) (lf 647215) (lf 647215)) (node (lf 1062946280693907620) (lf 1080976068271767563) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989323) (lf 6862999537914772619308) (lf 6375989323) (lf 6375989323)) (node (lf 1974505) (lf 8560027917512914272268) (lf 1974505) (lf 1974505))) (node (node (lf 117110136316053) (lf 3473779) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148048020) (lf 112160387203096) (lf 12148048020) (lf 12148048020)) (node (lf 990909030104334484) (lf 8486421107193269551156) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 62129856946257) (lf 8191147084731138834454) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12550643867) (lf 810733698323546123) (lf 12550643867) (lf 12550643867)) (node (lf 17248542897) (lf 136349911810076) (lf 17248542897) (lf 17248542897)) (node (lf 14967087307) (lf 8486457149184428113996) (lf 14967087307) (lf 14967087307)) (node (lf 7986667575) (lf 8560199070791429079082) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 188423) (lf 3309861) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 837768490630152203) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044953874766020744) (lf 131953475846196) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 129757943185604) (lf 8191102041038283653128) (lf 129757943185604) (lf 129757943185604))) (node (node (lf 7600842271574581133446) (lf 3490133) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 1117009264881107028) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 8855256905078282829868) (lf 1712209) (lf 1712209)) (node (lf 131407411765419) (lf 7010438369321756573716) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 84023517438318590189256710) (lf 3506557) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1107989974220161174) (lf 7822230218754297856024) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122610110881943) (lf 9150593965840568942644) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192074449) (lf 8781541974282720559126) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10537312397) (lf 1053928081825431563) (lf 10537312397) (lf 10537312397)) (node (lf 15235342531) (lf 7896017197248293535772) (lf 15235342531) (lf 15235342531)) (node (lf 6510321693) (lf 8634040113371674230868) (lf 6510321693) (lf 6510321693)) (node (lf 140754200477912) (lf 8191327243009885143088) (lf 140754200477912) (lf 140754200477912))))) (node (node (node (node (lf 286731) (lf 2105585) (lf 8560199086184591867974) (lf 286731)) (node (lf 10671595673) (lf 13691314252) (lf 10671595673) (lf 10671595673)) (node (lf 14295867589) (lf 8633913981795782049820) (lf 14295867589) (lf 14295867589)) (node (lf 15101321431) (lf 9150639020528540401750) (lf 15101321431) (lf 15101321431))) (node (node (lf 614411) (lf 3424565) (lf 614411) (lf 614411)) (node (lf 102816082649251) (lf 918834384642424843) (lf 102816082649251) (lf 102816082649251)) (node (lf 42336231399437) (lf 117661435084876) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407277777063) (lf 6272559594774731063308) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1812127763) (lf 3408231) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 1080987063388209163) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 8634085127377715462188) (lf 16174948497) (lf 16174948497)) (node (lf 16175177901) (lf 8191291198819703324692) (lf 16175177901) (lf 16175177901))) (node (node (lf 48929945346069) (lf 774702708119928856) (lf 48929945346069) (lf 48929945346069)) (node (lf 11584834533905444192282) (lf 7896161310237346398232) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526963769431) (lf 8265105215404137693238) (lf 66526963769431) (lf 66526963769431)) (node (lf 958515) (lf 8560054952304818077732) (lf 958515) (lf 958515)))) (node (node (node (lf 1335435) (lf 3293449) (lf 8560262142076933308496) (lf 1335435)) (node (lf 2886000675) (lf 16107233392) (lf 2886000675) (lf 2886000675)) (node (lf 15503909063) (lf 8486511165991677591580) (lf 15503909063) (lf 15503909063)) (node (lf 15101321433) (lf 936859781019861066) (lf 15101321433) (lf 15101321433))) (node (node (lf 112711552835717) (lf 3178821) (lf 112711552835717) (lf 112711552835717)) (node (lf 90673421238059478307651596) (lf 963872580610506763) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132676) (lf 136353804124246) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1908841) (lf 7231799293808627335180) (lf 1908841) (lf 1908841))) (node (node (lf 46731190509573) (lf 3285391) (lf 46731190509573) (lf 46731190509573)) (node (lf 12550824099) (lf 6346382606463792283672) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 9150404814656219037748) (lf 1744981) (lf 1744981)) (node (lf 132507192058063) (lf 8560036930209727168534) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14563877001) (lf 1035911486239457304) (lf 14563877001) (lf 14563877001)) (node (lf 1564735) (lf 9150666008041444212760) (lf 1564735) (lf 1564735)) (node (lf 14564384921) (lf 7896161328929044070458) (lf 14564384921) (lf 14564384921)) (node (lf 958549) (lf 8191291208715307974694) (lf 958549) (lf 958549)))) (node (node (node (lf 10000343173) (lf 3326231) (lf 10000343173) (lf 10000343173)) (node (lf 12148056227) (lf 963864887586111532) (lf 12148056227) (lf 12148056227)) (node (lf 14027366537) (lf 126455380754476) (lf 14027366537) (lf 14027366537)) (node (lf 15504007331) (lf 5534689829625983565832) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302673) (lf 3457357) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 963886877550231636) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 8264952087519248678956) (lf 7449862223) (lf 7449862223)) (node (lf 59930564976683) (lf 7969759128750899150860) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 117110136283269) (lf 3408249) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228309015) (lf 126454038577176) (lf 4228309015) (lf 4228309015)) (node (lf 52232775720983) (lf 7896161325630509187124) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129856716849) (lf 7305766419586253045782) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12550627475) (lf 837755301926486044) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 7527046286976412385308) (lf 1597507) (lf 1597507)) (node (lf 14967005387) (lf 8634040108973627719756) (lf 14967005387) (lf 14967005387)) (node (lf 16577781975) (lf 7969849220534656024624) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1237127) (lf 3260711) (lf 1237127) (lf 1237127)) (node (lf 819750800901554310) (lf 963869285364187188) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175202411205714526218) (lf 116560447045686) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 129757942939812) (lf 7969849198544423469064) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 5435957261) (lf 3424599) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 1035945568885194759) (lf 12819226795) (lf 12819226795)) (node (lf 12396716473473078771788) (lf 7896044227642150830124) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1071986469458493610) (lf 8191029990041315360788) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 100615582834835) (lf 3408255) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691421721) (lf 8633886957998994522136) (lf 3691421721) (lf 3691421721)) (node (lf 122609976631447) (lf 9150639001836842729524) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507191877809) (lf 7969930271034297679894) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2080595991) (lf 1080949681804935196) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 8855247889082935050268) (lf 1613893) (lf 1613893)) (node (lf 1843421) (lf 8634085149367948017748) (lf 1843421) (lf 1843421)) (node (lf 893021) (lf 8781650074967428808752) (lf 893021) (lf 893021))))) (node (node (node (node (lf 548899) (lf 3195139) (lf 8560226107782356140102) (lf 548899)) (node (lf 10537345169) (lf 14228217940) (lf 10537345169) (lf 10537345169)) (node (lf 1630279) (lf 8265060165114212745244) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 9150639026026098540640) (lf 14967038111) (lf 14967038111))) (node (node (lf 1663115) (lf 3227961) (lf 1663115) (lf 1663115)) (node (lf 8633859947400709554314) (lf 963870385144250422) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947140) (lf 131955086458956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407143526567) (lf 7305577262904345001996) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14161191059) (lf 3211625) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026328720) (lf 1053968765702455398) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5839167571) (lf 9150620983040286703660) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 8560262109091584475156) (lf 1957999) (lf 1957999))) (node (node (lf 1677893641) (lf 837753102634795032) (lf 1677893641) (lf 1677893641)) (node (lf 102816351084699) (lf 8855392002071987912728) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287332377) (lf 8634085132875273601078) (lf 53332287332377) (lf 53332287332377)) (node (lf 811091) (lf 7010528451209908797478) (lf 811091) (lf 811091)))) (node (node (node (lf 1597603) (lf 3293453) (lf 8781695128555888640080) (lf 1597603)) (node (lf 15235063971) (lf 16644104312) (lf 15235063971) (lf 15235063971)) (node (lf 14027382981) (lf 8634112140179386712092) (lf 14027382981) (lf 14027382981)) (node (lf 9445746397716005191888) (lf 1071975466422616152) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 7527046280383705464964) (lf 3162439) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 1080966172666970123) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 136354475212896) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1621361844068098150) (lf 8559964867118130970636) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 117108257235091) (lf 3408241) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187605) (lf 7526974227183351070744) (lf 3557187605) (lf 3557187605)) (node (lf 102762974726246480931749908) (lf 8264979113515059462196) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1080995317913796814) (lf 7969759134248457289750) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 85231410240267290920763402) (lf 1080947480969019403) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732412989545260630046) (lf 102265050841116) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16711885013) (lf 9150548933142830039098) (lf 16711885013) (lf 16711885013)) (node (lf 8121147495) (lf 8781623047872106397734) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 11074117765) (lf 3293467) (lf 11074117765) (lf 11074117765)) (node (lf 12148056197) (lf 1053936877918584843) (lf 12148056197) (lf 12148056197)) (node (lf 15638143185) (lf 100067638165556) (lf 15638143185) (lf 15638143185)) (node (lf 15638225061) (lf 7010438362724686807048) (lf 15638225061) (lf 15638225061))) (node (node (lf 1433739) (lf 3211601) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 1035944471588290644) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 9150395803058917769260) (lf 16040730831) (lf 16040730831)) (node (lf 13355938164705535475754) (lf 8560181039900245147660) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 7822230218758660702340) (lf 3506553) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015642841239) (lf 6641602569237720039448) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641372183) (lf 8855392017465150701620) (lf 52232641372183) (lf 52232641372183)) (node (lf 13577312605488510992464) (lf 8560145016600784257046) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10478164998020038606868) (lf 954848892238331932) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 5033746499) (lf 8486276978811053899804) (lf 5033746499) (lf 5033746499)) (node (lf 122060556353738) (lf 9150593979034708475980) (lf 122060556353738) (lf 122060556353738)) (node (lf 2039929) (lf 8191237171017337569328) (lf 2039929) (lf 2039929)))) (node (node (node (lf 9739988966106397196292) (lf 3195179) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 1035926879402246196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509478091) (lf 128655075131446) (lf 129206509478091) (lf 129206509478091)) (node (lf 61029942616103) (lf 7674728314962298044424) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 9731940489) (lf 3162463) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 1053959967663112203) (lf 16040583343) (lf 16040583343)) (node (lf 12396716473473078755344) (lf 8855274919476792344620) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7584194667) (lf 7969759133148945661972) (lf 7584194667) (lf 7584194667))) (node (node (lf 118209782161559) (lf 3539327) (lf 118209782161559) (lf 118209782161559)) (node (lf 171531867439128) (lf 8264961083723387158552) (lf 171531867439128) (lf 171531867439128)) (node (lf 135804653068439) (lf 7896125297933001785398) (lf 135804653068439) (lf 135804653068439)) (node (lf 141303419314353) (lf 8191327228716233981974) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 6375596055) (lf 11543085067) (lf 6375596055) (lf 6375596055)) (node (lf 13758931139) (lf 7822239228152575868956) (lf 13758931139) (lf 13758931139)) (node (lf 15101305045) (lf 8855473099850629562452) (lf 15101305045) (lf 15101305045)) (node (lf 2105581) (lf 8781541996272953114686) (lf 2105581) (lf 2105581))))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 8781623065464292442182) (lf 1204357)) (node (lf 1253521) (lf 15033491552) (lf 1253521) (lf 1253521)) (node (lf 12027736550504384708614) (lf 8265096193911231774748) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 53332690018385) (lf 9150666050922397696102) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 81000834017446539126980612) (lf 3473723) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 1053942375476805643) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 126458065109076) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407143297191) (lf 8191020978444014092300) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013756563) (lf 3359083) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 1080992560946429963) (lf 3959873587) (lf 3959873587)) (node (lf 1745107) (lf 6863008549512073887796) (lf 1745107) (lf 1745107)) (node (lf 7584211047) (lf 7674539171474529533974) (lf 7584211047) (lf 7584211047))) (node (node (lf 10268893333) (lf 954846689523597323) (lf 10268893333) (lf 10268893333)) (node (lf 102816283967642) (lf 8634040080386325397528) (lf 102816283967642) (lf 102816283967642)) (node (lf 123709622509781) (lf 9150620988537844842550) (lf 123709622509781) (lf 123709622509781)) (node (lf 2023651) (lf 8191210143922015158310) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1409359877) (lf 3260687) (lf 8781695136252470034526) (lf 1409359877)) (node (lf 12013887651) (lf 810742500255236140) (lf 12013887651) (lf 12013887651)) (node (lf 14564335815) (lf 9150666010240467468316) (lf 14564335815) (lf 14564335815)) (node (lf 6913024035) (lf 5682227753418909384712) (lf 6913024035) (lf 6913024035))) (node (node (lf 385041) (lf 3293511) (lf 385041) (lf 385041)) (node (lf 130304007577765) (lf 1008918476045942860) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465223) (lf 131957099724906) (lf 5436465223) (lf 5436465223)) (node (lf 1908967) (lf 7305604284502109274124) (lf 1908967) (lf 1908967))) (node (node (lf 99516339658901) (lf 3506545) (lf 99516339658901) (lf 99516339658901)) (node (lf 99517816152213) (lf 94568200896536) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330671253) (lf 9150422829054728552500) (lf 121510330671253) (lf 121510330671253)) (node (lf 1080995317645164718) (lf 7231916392896497319958) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 102815008792731) (lf 10469212171) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292335) (lf 123155772080156) (lf 12819292335) (lf 12819292335)) (node (lf 15101272217) (lf 8855491099955487916090) (lf 15101272217) (lf 15101272217)) (node (lf 974935) (lf 7969786166841337839658) (lf 974935) (lf 974935)))) (node (node (node (lf 13221798021) (lf 3473693) (lf 13221798021) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 1116987274916986924) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1044953874766020804) (lf 117659824472116) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 15906709701) (lf 8559964864919107715080) (lf 15906709701) (lf 15906709701))) (node (node (lf 1695879) (lf 3375445) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 1053958870366240852) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 7896026213243641315372) (lf 14966972615) (lf 14966972615)) (node (lf 131407546245323) (lf 8781695091172493295628) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 30238650343447) (lf 3391869) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322647) (lf 7895981166252251250712) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441748167) (lf 9150548929844295155764) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192107241) (lf 8781532967083465801750) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537361557) (lf 1008892087766876188) (lf 10537361557) (lf 10537361557)) (node (lf 14161584323) (lf 6715425576528734748700) (lf 14161584323) (lf 14161584323)) (node (lf 122059885199514) (lf 9150639015030982262860) (lf 122059885199514) (lf 122059885199514)) (node (lf 13872496543863466164312) (lf 8781541988576371720240) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1188963496839159814) (lf 3391789) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 90067113590792198824411146) (lf 1053941278180196404) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198019) (lf 116560715481146) (lf 13893198019) (lf 13893198019)) (node (lf 61029808136231) (lf 8781587002582412951560) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187977) (lf 3375457) (lf 1187977) (lf 1187977)) (node (lf 1369155862660497452) (lf 1080981567642140758) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 16174948559) (lf 8633995055385167888428) (lf 16174948559) (lf 16174948559)) (node (lf 7584194605) (lf 8781442893991406600212) (lf 7584194605) (lf 7584194605))) (node (node (lf 6715326495144419672198) (lf 116557292929035) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576115755) (lf 7896044216647034552344) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076798002144061571222) (lf 8855355989767643299894) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445818464107210014896) (lf 8781650060673777647638) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1564831) (lf 12080021515) (lf 1564831) (lf 1564831)) (node (lf 13758931139) (lf 8633895967397272535068) (lf 13758931139) (lf 13758931139)) (node (lf 14832803997) (lf 9150666041026793046100) (lf 14832803997) (lf 14832803997)) (node (lf 7449862207) (lf 8560226103384309628990) (lf 7449862207) (lf 7449862207)))))) (node (node (node (node (node (lf 286725) (lf 17249018081) (lf 8781695118660283990078) (lf 286725)) (node (lf 12819095703) (lf 12483354682) (lf 12819095703) (lf 12819095703)) (node (lf 1745093) (lf 7896044218846057807900) (lf 1745093) (lf 1745093)) (node (lf 6510338079) (lf 8855473100950141190230) (lf 6510338079) (lf 6510338079))) (node (node (lf 106507) (lf 3309873) (lf 106507) (lf 106507)) (node (lf 102815948431523) (lf 1116991672963498036) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921925) (lf 131953878499386) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108608643271) (lf 5682263784414951669772) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14027202705) (lf 3514795) (lf 14027202705) (lf 14027202705)) (node (lf 11879702701) (lf 1053965467167572064) (lf 11879702701) (lf 11879702701)) (node (lf 132505178579089) (lf 8855392013067104190508) (lf 132505178579089) (lf 132505178579089)) (node (lf 15906726061) (lf 8560181044298291658772) (lf 15906726061) (lf 15906726061))) (node (node (lf 1253401) (lf 10201653272) (lf 1253401) (lf 1253401)) (node (lf 11584834534455804051482) (lf 8486421091800106762264) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332287348821) (lf 8634031089679745056822) (lf 53332287348821) (lf 53332287348821)) (node (lf 974965) (lf 8191327230915257237530) (lf 974965) (lf 974965)))) (node (node (node (lf 1335431) (lf 3211529) (lf 8560262138778398425162) (lf 1335431)) (node (lf 1335331) (lf 15436177510) (lf 1335331) (lf 1335331)) (node (lf 15503777987) (lf 8634040082585348653084) (lf 15503777987) (lf 15503777987)) (node (lf 1585320401323098192) (lf 1071933684980760588) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 112711552868493) (lf 3309887) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 918836583665713163) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 126458199326806) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076843046387410583718) (lf 6272568601973985820684) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 29139004497941) (lf 3539307) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550856883) (lf 1117024658043895920) (lf 12550856883) (lf 12550856883)) (node (lf 14430134419) (lf 8486322028001467220020) (lf 14430134419) (lf 14430134419)) (node (lf 132507192090855) (lf 7010510428015306260502) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 119307280507017) (lf 1008889888475185176) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074925) (lf 9150593950447406153752) (lf 4094074925) (lf 4094074925)) (node (lf 136904298930391) (lf 8265060181606887161914) (lf 136904298930391) (lf 136904298930391)) (node (lf 1728691) (lf 8191246172719034187814) (lf 1728691) (lf 1728691)))) (node (node (node (lf 4630683653) (lf 3227927) (lf 4630683653) (lf 4630683653)) (node (lf 1315079680977813508) (lf 954857684640038923) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 15637995657) (lf 116559775957036) (lf 15637995657) (lf 15637995657)) (node (lf 1859747) (lf 7231754255613330292744) (lf 1859747) (lf 1859747))) (node (node (lf 81605370723245044590002182) (lf 3342667) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693907596) (lf 1080976070084001868) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731147) (lf 7527082324569524437036) (lf 7449731147) (lf 7449731147)) (node (lf 2040041) (lf 7969741114352389636108) (lf 2040041) (lf 2040041))) (node (node (lf 99516339626117) (lf 3506547) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 116558433779736) (lf 1499191) (lf 1499191)) (node (lf 990910679573102740) (lf 8633995059783214399540) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 62129856946225) (lf 8560081966206000955414) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 102815008776339) (lf 810733704162213916) (lf 102815008776339) (lf 102815008776339)) (node (lf 2105535) (lf 6641602571436743295004) (lf 2105535) (lf 2105535)) (node (lf 14967087259) (lf 8634031101774372962380) (lf 14967087259) (lf 14967087259)) (node (lf 16712130791) (lf 8560262121186212380714) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 319495) (lf 3162407) (lf 319495) (lf 319495)) (node (lf 100617059360931) (lf 837768496066019380) (lf 100617059360931) (lf 100617059360931)) (node (lf 1044953874766004360) (lf 136351522422836) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 129757943185572) (lf 6494019600652427411464) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 1187857) (lf 3539285) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 1117009265149542484) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192783) (lf 9150404810258172526636) (lf 62128917192783) (lf 62128917192783)) (node (lf 129207851638955) (lf 7453160227091591118868) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 84023517546404981246148614) (lf 3539325) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1107986125593821334) (lf 7896017195049270280216) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 135804250415303) (lf 8634112153373526245428) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192074417) (lf 7674755344256643710998) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14832345237) (lf 1053928084040663068) (lf 14832345237) (lf 14832345237)) (node (lf 14161633475) (lf 8264952078723155656732) (lf 14161633475) (lf 14161633475)) (node (lf 6241820749) (lf 8855401042256591503444) (lf 6241820749) (lf 6241820749)) (node (lf 136905708339416) (lf 8560262124484747264048) (lf 136905708339416) (lf 136905708339416))))) (node (node (node (node (lf 548875) (lf 2105569) (lf 8781560015069509140550) (lf 548875)) (node (lf 1302685) (lf 13690830859) (lf 1302685) (lf 1302685)) (node (lf 117111747289221) (lf 8855274910680699322396) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025162959) (lf 9150666042126304673878) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1155211) (lf 3506485) (lf 1155211) (lf 1155211)) (node (lf 129205167055019) (lf 954863185621057590) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928820162629) (lf 123158993305676) (lf 59928820162629) (lf 59928820162629)) (node (lf 135805324288199) (lf 6493920523659648335884) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10134659219) (lf 3424615) (lf 10134659219) (lf 10134659219)) (node (lf 16174686381) (lf 1080987065200279648) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353681) (lf 9150593961442522431532) (lf 132506252353681) (lf 132506252353681)) (node (lf 1941709) (lf 8560226080294565445652) (lf 1941709) (lf 1941709))) (node (node (lf 1677910025) (lf 810731504870522904) (lf 1677910025) (lf 1677910025)) (node (lf 105015911276715) (lf 8265096191712208519192) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287348761) (lf 8486466144289054965814) (lf 53332287348761) (lf 53332287348761)) (node (lf 974947) (lf 7969786163542802956324) (lf 974947) (lf 974947)))) (node (node (node (lf 1597579) (lf 3326217) (lf 8781623070961850581072) (lf 1597579)) (node (lf 11208532131) (lf 16107044875) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 8634085118581622439964) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101321425) (lf 999910175803162698) (lf 15101321425) (lf 15101321425))) (node (node (lf 112711552966797) (lf 3195205) (lf 112711552966797) (lf 112711552966797)) (node (lf 90673421238057828838834188) (lf 963872584167505978) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8117504253868195217548) (lf 126458870415456) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528037642343) (lf 7453160222693544607756) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 46732801187861) (lf 3309935) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824083) (lf 6641530511643681980440) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 7527109350565335220276) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192058031) (lf 6494019608349008805910) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 972861642219094152) (lf 1053925882802143243) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228341815) (lf 94568469331996) (lf 4228341815) (lf 4228341815)) (node (lf 136903762043033) (lf 8265096210403906191418) (lf 136903762043033) (lf 136903762043033)) (node (lf 958517) (lf 8560226090190170095654) (lf 958517) (lf 958517)))) (node (node (node (lf 11074084997) (lf 3162395) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 1008900880973791243) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638143173) (lf 128654404042796) (lf 15638143173) (lf 15638143173)) (node (lf 15772442819) (lf 7010429355525432049672) (lf 15772442819) (lf 15772442819))) (node (node (lf 1433745) (lf 3490125) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 963886877818667092) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 8486313016404165951532) (lf 14027448523) (lf 14027448523)) (node (lf 61030076604459) (lf 8560054939110678544396) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 6641530511650192507012) (lf 3424633) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691307031) (lf 128653061865496) (lf 3691307031) (lf 3691307031)) (node (lf 48934106488855) (lf 8265096207105371308084) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129722695761) (lf 7674701301061115166742) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6862900449933387776138) (lf 918820090991050763) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4765294659) (lf 7822194192156302082076) (lf 4765294659) (lf 4765294659)) (node (lf 14967005339) (lf 8855401037858544992332) (lf 14967005339) (lf 14967005339)) (node (lf 16577781943) (lf 8191210149419573297200) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1368199) (lf 3309863) (lf 1368199) (lf 1368199)) (node (lf 1035923583015338118) (lf 963869285632622644) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 117659958689846) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892455) (lf 8560145008904202862600) (lf 1892455) (lf 1892455))) (node (node (lf 3288473609) (lf 3490135) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 1035945571099918422) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502292496) (lf 8264979109117012951084) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1062978719843958954) (lf 8559964871516177481748) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 118207768879251) (lf 3441023) (lf 118207768879251) (lf 118207768879251)) (node (lf 8120623157) (lf 9150395792063801491480) (lf 8120623157) (lf 8120623157)) (node (lf 118211661586583) (lf 9150666023434607001652) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507057856689) (lf 8191291199919214952470) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 4228112411) (lf 1116978478555529244) (lf 4228112411) (lf 4228112411)) (node (lf 11953868503918561476612) (lf 9150395794262824747036) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1810645) (lf 8855446078252865290324) (lf 1810645) (lf 1810645)) (node (lf 892989) (lf 7674728344649111994430) (lf 892989) (lf 892989))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 8781587036667273412678) (lf 77978150488493595035746308)) (node (lf 1286297) (lf 14362402902) (lf 1286297) (lf 1286297)) (node (lf 56630687883331) (lf 8633995046589074866204) (lf 56630687883331) (lf 56630687883331)) (node (lf 1008928926440472734) (lf 9150666047623862812768) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1155085) (lf 3277113) (lf 1155085) (lf 1155085)) (node (lf 8633913991695816810634) (lf 1008906381418037302) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 100344827939109294114947084) (lf 136353133035596) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 127008828350631) (lf 7453151215494289850380) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10403111059) (lf 3228009) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 1080990363466727526) (lf 1466419) (lf 1466419)) (node (lf 5704933443) (lf 8855491092258906521644) (lf 5704933443) (lf 5704933443)) (node (lf 62129856929895) (lf 8781623037976501747732) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 48929945329673) (lf 837753097467133963) (lf 48929945329673) (lf 48929945329673)) (node (lf 104466155454634) (lf 9150539907251877609496) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526426865689) (lf 8855446061760190873654) (lf 66526426865689) (lf 66526426865689)) (node (lf 811059) (lf 8560054953404329705510) (lf 811059) (lf 811059)))) (node (node (node (lf 7158066364012550996100) (lf 3162383) (lf 8560289168072744091736) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 16643981323) (lf 11476983971) (lf 11476983971)) (node (lf 14564253893) (lf 8855473069064303984668) (lf 14564253893) (lf 14564253893)) (node (lf 1859683) (lf 1071978764957499486) (lf 1859683) (lf 1859683))) (node (node (lf 7527046286980976582794) (lf 3211591) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130304007577771) (lf 1116994971498381370) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898083468) (lf 128658296356966) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 197920146980969) (lf 8781325796003048243212) (lf 197920146980969) (lf 197920146980969))) (node (node (lf 99516339626131) (lf 3441009) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094074901) (lf 7822122132363240767512) (lf 4094074901) (lf 4094074901)) (node (lf 102762974726248130400518164) (lf 8486340042399976734772) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1080995317913796782) (lf 8560054944608236683286) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10404098780955983101962) (lf 1116976279532273688) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819325111) (lf 112160655638556) (lf 12819325111) (lf 12819325111)) (node (lf 14564368537) (lf 8486511182484352008250) (lf 14564368537) (lf 14564368537)) (node (lf 8121147479) (lf 8560289140584953397286) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 13221601413) (lf 3375389) (lf 13221601413) (lf 13221601413)) (node (lf 810742502000967812) (lf 1053936880133685292) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14564335753) (lf 102266661453876) (lf 14564335753) (lf 14564335753)) (node (lf 15906660549) (lf 7674521149379438624776) (lf 15906660549) (lf 15906660549))) (node (node (lf 1695883) (lf 3244369) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 1035944471856726100) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 6863008545114027376684) (lf 13893198023) (lf 13893198023)) (node (lf 13355938164705535279146) (lf 8781587004781436207116) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 7822230220957683957892) (lf 3187075) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 100617327796375) (lf 6715389545532692463640) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151174) (lf 9150539922645040398388) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312605488510992432) (lf 8781505945485701529622) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10478164998020038606860) (lf 963856091493089308) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 6644359235) (lf 8633850931400998748188) (lf 6644359235) (lf 6644359235)) (node (lf 122060556353690) (lf 8634112166567665778764) (lf 122060556353690) (lf 122060556353690)) (node (lf 8121147497) (lf 7969885249331675054128) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 9739988966106397196292) (lf 3244331) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 1035926879670681652) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 131953610063926) (lf 13758980291) (lf 13758980291)) (node (lf 65427989127239) (lf 8191246156226359771144) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1187981) (lf 3277151) (lf 1187981) (lf 1187981)) (node (lf 1450033) (lf 1053959969877868630) (lf 1450033) (lf 1450033)) (node (lf 14027448525) (lf 9150422824656682041388) (lf 14027448525) (lf 14027448525)) (node (lf 7315742797) (lf 8560054943508725055508) (lf 7315742797) (lf 7315742797))) (node (node (lf 118208171532435) (lf 85770966892555) (lf 118208171532435) (lf 118208171532435)) (node (lf 1531963) (lf 8855256894083166552088) (lf 1531963) (lf 1531963)) (node (lf 135804116066455) (lf 8265060179407863906358) (lf 135804116066455) (lf 135804116066455)) (node (lf 132506789224625) (lf 8560262110191096102934) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6375858207) (lf 11543863340) (lf 6375858207) (lf 6375858207)) (node (lf 14295802051) (lf 7896026204447548293148) (lf 14295802051) (lf 14295802051)) (node (lf 15101305037) (lf 9150621005030519259220) (lf 15101305037) (lf 15101305037)) (node (lf 2105565) (lf 8560199081786545356862) (lf 2105565) (lf 2105565))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 8560289158177139441734) (lf 1335429)) (node (lf 15100747921) (lf 15033171979) (lf 15100747921) (lf 15100747921)) (node (lf 12027736550504854511622) (lf 8486457122796149047324) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 12986944728738600517712) (lf 9150666053121420951658) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95117487743109) (lf 3522875) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055131685) (lf 1053942377691824182) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301387) (lf 128657088397396) (lf 121510062301387) (lf 121510062301387)) (node (lf 135805189808295) (lf 8559955859918876213260) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14161240211) (lf 3391851) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 1080992562758418538) (lf 12282405043) (lf 12282405043)) (node (lf 14295916739) (lf 7527091336166825705524) (lf 14295916739) (lf 14295916739)) (node (lf 7584211023) (lf 8559982887014198624278) (lf 7584211023) (lf 7584211023))) (node (node (lf 84122774184073) (lf 954846693215076376) (lf 84122774184073) (lf 84122774184073)) (node (lf 855786745484361882) (lf 8855401009271242670104) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564384981) (lf 9150639002936354357302) (lf 14564384981) (lf 14564384981)) (node (lf 2023635) (lf 8560145025396877279270) (lf 2023635) (lf 2023635)))) (node (node (node (lf 2483101701) (lf 3293455) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 819749693805658123) (lf 15235113123) (lf 15235113123)) (node (lf 15638077639) (lf 98967589650476) (lf 15638077639) (lf 15638077639)) (node (lf 7181459491) (lf 6051162634893771505672) (lf 7181459491) (lf 7181459491))) (node (node (lf 647185) (lf 3342663) (lf 647185) (lf 647185)) (node (lf 130304007577741) (lf 1035940073810214988) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 136355146301546) (lf 6376005711) (lf 6376005711)) (node (lf 16175145191) (lf 7453178237092054122508) (lf 16175145191) (lf 16175145191))) (node (node (lf 117108525703317) (lf 3359091) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148162724) (lf 98966247473176) (lf 12148162724) (lf 12148162724)) (node (lf 990910679573217476) (lf 7822338320538517733428) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1076488969238724782) (lf 7305703369191469744150) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10671595675) (lf 10470121500) (lf 10671595675) (lf 10671595675)) (node (lf 12819292319) (lf 126454307012636) (lf 12819292319) (lf 12819292319)) (node (lf 136904298930329) (lf 9150639005135377612858) (lf 136904298930329) (lf 136904298930329)) (node (lf 974903) (lf 8560081977201117233194) (lf 974903) (lf 974903)))) (node (node (node (lf 7231862348606289805445) (lf 3490077) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144907794593103878) (lf 819754097288069172) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 972891882010476680) (lf 123157382692916) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15906709669) (lf 6272631650169745866760) (lf 15906709669) (lf 15906709669))) (node (node (lf 1433759) (lf 3391829) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 1080980467862077524) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 8264961094718503436332) (lf 16040714439) (lf 16040714439)) (node (lf 130307900137643) (lf 6124994653782087483412) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 47830836387863) (lf 3416479) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968320663) (lf 8633850929201975492632) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 8486511179185817124916) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192107217) (lf 7674737329858134196246) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10537361549) (lf 1035913685262712860) (lf 10537361549) (lf 10537361549)) (node (lf 15235326147) (lf 6862999529118679597084) (lf 15235326147) (lf 15235326147)) (node (lf 1810525) (lf 9150666036628746534988) (lf 1810525) (lf 1810525)) (node (lf 136905775456473) (lf 8560199074089963962416) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 10268778629) (lf 3457325) (lf 10268778629) (lf 10268778629)) (node (lf 90068884478223274941366282) (lf 1080962875676033076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772278987) (lf 117660227125306) (lf 15772278987) (lf 15772278987)) (node (lf 65427854647335) (lf 8191327221019652587528) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 11879456905) (lf 3408225) (lf 11879456905) (lf 11879456905)) (node (lf 11216124826914795126800) (lf 1117010364392734806) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101206733) (lf 8855355984270085161004) (lf 15101206733) (lf 15101206733)) (node (lf 7315497005) (lf 7674701299961603538964) (lf 7315497005) (lf 7315497005))) (node (node (lf 7895918115861830975622) (lf 117656804573195) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638576115739) (lf 8264979098121896673304) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076770979996205891734) (lf 9150503894947532996662) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8892402629997261095088) (lf 8781695096670051434518) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1826975) (lf 12080734260) (lf 1826975) (lf 1826975)) (node (lf 14295802051) (lf 8855256896282189807644) (lf 14295802051) (lf 14295802051)) (node (lf 14832738461) (lf 8634085150467459645526) (lf 14832738461) (lf 14832738461)) (node (lf 210014640652382) (lf 8781587032269226901566) (lf 210014640652382) (lf 210014640652382)))))) (node (node (node (node (node (lf 548869) (lf 2105593) (lf 8191291225207982391364) (lf 548869)) (node (lf 14966579351) (lf 12482723851) (lf 14966579351) (lf 14966579351)) (node (lf 14295801989) (lf 8264979100320919928860) (lf 14295801989) (lf 14295801989)) (node (lf 6376054863) (lf 9150621006130030886998) (lf 6376054863) (lf 6376054863))) (node (node (lf 221195) (lf 3326257) (lf 221195) (lf 221195)) (node (lf 129204227498147) (lf 837769590141796363) (lf 129204227498147) (lf 129204227498147)) (node (lf 59928820162635) (lf 136351925076026) (lf 59928820162635) (lf 59928820162635)) (node (lf 128108608643239) (lf 6051198665889813790732) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1204243) (lf 3539297) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 1053965465221333003) (lf 132503030849709) (lf 132503030849709)) (node (lf 16175079633) (lf 9150539918246993887276) (lf 16175079633) (lf 16175079633)) (node (lf 1974509) (lf 7674755343157132083220) (lf 1974509) (lf 1974509))) (node (node (lf 13745439023113) (lf 10201686040) (lf 13745439023113) (lf 13745439023113)) (node (lf 11584834534455803985946) (lf 8633995044390051610648) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 66526426882133) (lf 8855392018564662329398) (lf 66526426882133) (lf 66526426882133)) (node (lf 958563) (lf 8560262112390119358490) (lf 958563) (lf 958563)))) (node (node (node (lf 1597575) (lf 3227913) (lf 8781695125257353756746) (lf 1597575)) (node (lf 2617548835) (lf 15704342539) (lf 2617548835) (lf 2617548835)) (node (lf 14430101703) (lf 8855401011470265925660) (lf 14430101703) (lf 14430101703)) (node (lf 15101321437) (lf 936857581996605510) (lf 15101321437) (lf 15101321437))) (node (node (lf 95118293049477) (lf 3350935) (lf 95118293049477) (lf 95118293049477)) (node (lf 90671650296583557193433100) (lf 954865381221548043) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121510062301325) (lf 128657222615126) (lf 121510062301325) (lf 121510062301325)) (node (lf 9076870068535266164902) (lf 6493929530858903093260) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46731190542357) (lf 3162479) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388643) (lf 1117024658312331376) (lf 12282388643) (lf 12282388643)) (node (lf 1728707) (lf 8633895980591412068404) (lf 1728707) (lf 1728707)) (node (lf 132507192090831) (lf 7969741119849947774998) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10268876937) (lf 1008889885857349643) (lf 10268876937) (lf 10268876937)) (node (lf 4094074909) (lf 8634112137980363456536) (lf 4094074909) (lf 4094074909)) (node (lf 123709622509721) (lf 8855355991966666555450) (lf 123709622509721) (lf 123709622509721)) (node (lf 135255098540210) (lf 8560199068592405823526) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 4630814725) (lf 3277079) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499043) (lf 954857688331354156) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564335813) (lf 117659287601196) (lf 14564335813) (lf 14564335813)) (node (lf 15772475619) (lf 7453115184498247565320) (lf 15772475619) (lf 15772475619))) (node (node (lf 1187979) (lf 3375437) (lf 1187979) (lf 1187979)) (node (lf 1062944631225090188) (lf 1117004866834595916) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989319) (lf 7822230229749414133804) (lf 6375989319) (lf 6375989319)) (node (lf 16712081641) (lf 8560036924712169029644) (lf 16712081641) (lf 16712081641))) (node (node (lf 117108525670533) (lf 3252619) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309043) (lf 117657945423896) (lf 4228309043) (lf 4228309043)) (node (lf 1761367) (lf 8855355988668131672116) (lf 1761367) (lf 1761367)) (node (lf 62129856913489) (lf 8781442895090918227990) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671579283) (lf 819740903416971292) (lf 10671579283) (lf 10671579283)) (node (lf 2105521) (lf 6715389547731715719196) (lf 2105521) (lf 2105521)) (node (lf 14832787659) (lf 8855392030659290234956) (lf 14832787659) (lf 14832787659)) (node (lf 16712130775) (lf 8781623050071129653290) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 581639) (lf 3211559) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 954862086109429812) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 102266795671606) (lf 1663051) (lf 1663051)) (node (lf 127558517031076) (lf 7969759126551875895304) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 1140957193) (lf 3359063) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 1008923973335646294) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192781) (lf 7527109346167288709164) (lf 62128917192781) (lf 62128917192781)) (node (lf 1071986469458690250) (lf 7674521155976508391444) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 84023517546408279848181766) (lf 3359103) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1107989974220062870) (lf 8264952076524132401176) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311441649815) (lf 8855473082258443518004) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303419363537) (lf 7969903249436533407766) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 990878240020267148) (lf 1080949681536499740) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235375299) (lf 8486313007608072929308) (lf 15235375299) (lf 15235375299)) (node (lf 6241820701) (lf 9150548947436481200212) (lf 6241820701) (lf 6241820701)) (node (lf 140754200363224) (lf 8781623053369664536624) (lf 140754200363224) (lf 140754200363224))))) (node (node (node (node (lf 286739) (lf 3162371) (lf 7969930297422576746566) (lf 286739)) (node (lf 1302681) (lf 14228185172) (lf 1302681) (lf 1302681)) (node (lf 13758931077) (lf 9150422815860589019164) (lf 13758931077) (lf 13758931077)) (node (lf 123710025162911) (lf 8855473106447699329120) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1269899) (lf 3522869) (lf 1269899) (lf 1269899)) (node (lf 129205167022243) (lf 954863185889493046) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388872717) (lf 126457528238156) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608413863) (lf 7010429357724455305228) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403094675) (lf 3457383) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 1117015861950873696) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609906966672) (lf 8634112148975479734316) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1941677) (lf 8781587009179482718228) (lf 1941677) (lf 1941677))) (node (node (lf 48929945346057) (lf 819738704125280280) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911276699) (lf 8486457120597125791768) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882073) (lf 9150548930943806783542) (lf 66526426882073) (lf 66526426882073)) (node (lf 974931) (lf 8560081973902582349860) (lf 974931) (lf 974931)))) (node (node (node (lf 1335443) (lf 3195149) (lf 8560289163674697580624) (lf 1335443)) (node (lf 11476967587) (lf 16107266160) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 8855446047466539712540) (lf 127008023109831) (lf 127008023109831)) (node (lf 15101305049) (lf 999913474338046032) (lf 15101305049) (lf 15101305049))) (node (node (lf 6346382602072256233604) (lf 3227973) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90673421238059478307602444) (lf 1053944574500093963) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707800064226900869260) (lf 128657893703776) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 197919610052710) (lf 7674521151578461880332) (lf 197919610052710) (lf 197919610052710))) (node (node (lf 86321931657363) (lf 3342703) (lf 86321931657363) (lf 86321931657363)) (node (lf 6863008549520194945170) (lf 6715317487938654404632) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102762974726248130400632900) (lf 7822257255745224917044) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 131407411994831) (lf 7010528442413815775254) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1269787) (lf 1053925885017407512) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 98966515908636) (lf 4228341791) (lf 4228341791)) (node (lf 15101272277) (lf 8855392020763685584954) (lf 15101272277) (lf 15101272277)) (node (lf 2023543) (lf 8781587019075087368230) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221568645) (lf 3195163) (lf 13221568645) (lf 13221568645)) (node (lf 12148121765) (lf 1008900883859898412) (lf 12148121765) (lf 12148121765)) (node (lf 14564237449) (lf 131952938975276) (lf 14564237449) (lf 14564237449)) (node (lf 15772442787) (lf 7674512142180183867400) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695889) (lf 3539277) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 1008922873824018516) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 8633886968994110799916) (lf 14027448519) (lf 14027448519)) (node (lf 58830516477995) (lf 7969786150348663422988) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7822122132367603810436) (lf 3449251) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34638307581975) (lf 131951596797976) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641470535) (lf 8486457135990288580660) (lf 52232641470535) (lf 52232641470535)) (node (lf 62129722499121) (lf 7969849206241004863510) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1286173) (lf 918820095219302428) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 7895981168451274506268) (lf 5033730115) (lf 5033730115)) (node (lf 14966939803) (lf 8634085144969901506636) (lf 14966939803) (lf 14966939803)) (node (lf 16577650871) (lf 8560145030894435418160) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1630343) (lf 3326247) (lf 1630343) (lf 1630343)) (node (lf 1035927981061849222) (lf 1008905281637974068) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175328513094792527882) (lf 123157516910646) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 57731273482311) (lf 8781505937789120135176) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 5435957257) (lf 3277145) (lf 5435957257) (lf 5435957257)) (node (lf 12819226791) (lf 1035945571368353878) (lf 12819226791) (lf 12819226791)) (node (lf 12396716465226540220432) (lf 8486340038001930223660) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1071985919098699946) (lf 8781325800401094754324) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 100615985504407) (lf 3473791) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120623129) (lf 7527091320773662916632) (lf 8120623129) (lf 8120623129)) (node (lf 135804653068487) (lf 8633913996089433210934) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507057660081) (lf 8560226081394077073430) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6375596059) (lf 1116978478823964700) (lf 6375596059) (lf 6375596059)) (node (lf 1459208065340948484) (lf 6863008536317934354460) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1810637) (lf 9150593983432754987092) (lf 1810637) (lf 1810637)) (node (lf 761917) (lf 7674737351848366751806) (lf 761917) (lf 761917))))) (node (node (node (node (lf 1106053) (lf 3293443) (lf 8191327255104513048646) (lf 1106053)) (node (lf 1286289) (lf 14362001419) (lf 1286289) (lf 1286289)) (node (lf 12027664488512300269574) (lf 8855355975473992138780) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1843297) (lf 8855491124144743727206) (lf 1843297) (lf 1843297))) (node (node (lf 42334217805837) (lf 3359035) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633913990596238000266) (lf 1035927978913873974) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100344827939107644646129676) (lf 117661971955796) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 135805726941383) (lf 7674512144379207122956) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 12013723795) (lf 3309929) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 1117019160754192486) (lf 3691421747) (lf 3691421747)) (node (lf 5704933395) (lf 9150638997438796218412) (lf 5704933395) (lf 5704933395)) (node (lf 7584211051) (lf 8781650059574266019860) (lf 7584211051) (lf 7584211051))) (node (node (lf 5972893717) (lf 918817896196046872) (lf 5972893717) (lf 5972893717)) (node (lf 104466155454618) (lf 8265105198911463276568) (lf 104466155454618) (lf 104466155454618)) (node (lf 66526963769369) (lf 9150593966940080570422) (lf 66526963769369) (lf 66526963769369)) (node (lf 679987) (lf 7305766428382346068006) (lf 679987) (lf 679987)))) (node (node (node (lf 1089541) (lf 3211535) (lf 8781650096957661364312) (lf 1089541)) (node (lf 12013854883) (lf 16644137080) (lf 12013854883) (lf 12013854883)) (node (lf 15637995717) (lf 8855491083462813499420) (lf 15637995717) (lf 15637995717)) (node (lf 7181492323) (lf 5460866824533992112136) (lf 7181492323) (lf 7181492323))) (node (node (lf 7527046286980775231620) (lf 3227975) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 954875280517398604) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 131956831289446) (lf 1695823) (lf 1695823)) (node (lf 16175145191) (lf 6125012663782550487052) (lf 16175145191) (lf 16175145191))) (node (node (lf 117108525670547) (lf 3457393) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557072917) (lf 8264843990133075312664) (lf 3557072917) (lf 3557072917)) (node (lf 121510330785989) (lf 8633913994989921583156) (lf 121510330785989) (lf 121510330785989)) (node (lf 8855513644349823500462) (lf 8781415873493153955862) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10404224882845061103626) (lf 1116976279800709144) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12819325103) (lf 116558702215196) (lf 12819325103) (lf 12819325103)) (node (lf 136903762026649) (lf 8634085135074296856634) (lf 136903762026649) (lf 136903762026649)) (node (lf 8121147447) (lf 8781650069469870669862) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 11074183301) (lf 3391773) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 1080958476085461003) (lf 1368103) (lf 1368103)) (node (lf 15638077577) (lf 112162266251316) (lf 15638077577) (lf 15638077577)) (node (lf 15906660517) (lf 7969669054559328321544) (lf 15906660517) (lf 15906660517))) (node (node (lf 1302663) (lf 3293521) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 1053958870097805396) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 7527091331768779194412) (lf 14966972619) (lf 14966972619)) (node (lf 13355929156955920744490) (lf 8560262104693537964044) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 7822230220957885309060) (lf 3219847) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015642742935) (lf 7527046284777389129752) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151126) (lf 8265105214304626065460) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312605488510795824) (lf 7453367393773962166294) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 85837127663780156267462668) (lf 1008892084880637959) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13356277955) (lf 8855211860285916020764) (lf 13356277955) (lf 13356277955)) (node (lf 122060556288154) (lf 8855473095452583051340) (lf 122060556288154) (lf 122060556288154)) (node (lf 8121147481) (lf 8191246178216592326704) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 1188959098322862084) (lf 3260715) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 58827026571307) (lf 1053941277911760948) (lf 58827026571307) (lf 58827026571307)) (node (lf 129206375243971) (lf 136351656640566) (lf 129206375243971) (lf 129206375243971)) (node (lf 57731273252903) (lf 7674755336560062316552) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11879456909) (lf 3318163) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672337) (lf 1080981567373705302) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178595533) (lf 7822338316140471222316) (lf 132505178595533) (lf 132505178595533)) (node (lf 7315742765) (lf 7674638249566820237332) (lf 7315742765) (lf 7315742765))) (node (node (lf 118209782145171) (lf 1105931) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638710399003) (lf 9150404799263056248856) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798002144061571270) (lf 8486421108292781178934) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303419117745) (lf 8781623039076013375510) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1302683) (lf 12080021511) (lf 1302683) (lf 1302683)) (node (lf 1614019) (lf 8264961085922410414108) (lf 1614019) (lf 1614019)) (node (lf 15101304989) (lf 8855491114249139077204) (lf 15101304989) (lf 15101304989)) (node (lf 1941725) (lf 7969930293024530235454) (lf 1941725) (lf 1941725))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 8781650087062056714310) (lf 1597573)) (node (lf 1843353) (lf 15033524320) (lf 1843353) (lf 1843353)) (node (lf 98531217821735768159698950) (lf 8634031075386093895708) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1585320401457348696) (lf 666609718516678668) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112709673787525) (lf 3162431) (lf 112709673787525) (lf 112709673787525)) (node (lf 33538393350187) (lf 1080963975187660854) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912724082829) (lf 131955623329876) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870068535266394310) (lf 8781316788803793485836) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7748434236364146507923) (lf 3441003) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 1117021359509012586) (lf 12550840499) (lf 12550840499)) (node (lf 14295916691) (lf 7822239241346715402292) (lf 14295916691) (lf 14295916691)) (node (lf 7449960551) (lf 8781343815899115896854) (lf 7449960551) (lf 7449960551))) (node (node (lf 119307280507029) (lf 963853892201398296) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094124085) (lf 9150548914451132366872) (lf 4094124085) (lf 4094124085)) (node (lf 136903762043093) (lf 9150666024534118629430) (lf 136903762043093) (lf 136903762043093)) (node (lf 2023603) (lf 8781505954281794551846) (lf 2023603) (lf 2023603)))) (node (node (node (lf 4630585349) (lf 3326223) (lf 4630585349) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 837764092583575563) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027382921) (lf 100067101294636) (lf 14027382921) (lf 14027382921)) (node (lf 1892579) (lf 6272523563778688778248) (lf 1892579) (lf 1892579))) (node (node (lf 385055) (lf 3162443) (lf 385055) (lf 385055)) (node (lf 130303739076749) (lf 1053954470104891403) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 136355548954736) (lf 7449747535) (lf 7449747535)) (node (lf 16712016103) (lf 8781343810401557757964) (lf 16712016103) (lf 16712016103))) (node (node (lf 99516071190661) (lf 3391859) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148162708) (lf 100065759117336) (lf 12148162708) (lf 12148162708)) (node (lf 990910679573217428) (lf 7896125296833490157620) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1974385) (lf 7674638250666331865110) (lf 1974385) (lf 1974385))) (node (node (lf 102814874558611) (lf 774704900767711243) (lf 102814874558611) (lf 102814874558611)) (node (lf 860289795624386718) (lf 128653330300956) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16711884953) (lf 9150666026733141884986) (lf 16711884953) (lf 16711884953)) (node (lf 7986798679) (lf 8781505956480817807402) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1105927) (lf 3522845) (lf 1105927) (lf 1105927)) (node (lf 10847144912192639614982) (lf 819754091852234763) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1044949476048404616) (lf 126455917625396) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15637979301) (lf 6493992579054663139336) (lf 15637979301) (lf 15637979301))) (node (node (lf 1695903) (lf 3424597) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 1080980466318344203) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 8486322023603420708908) (lf 16040845519) (lf 16040845519)) (node (lf 131407411962059) (lf 6272568606372032331796) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 47832447000599) (lf 3441021) (lf 47832447000599) (lf 47832447000599)) (node (lf 855784546461073558) (lf 9150359763266782461976) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122610110881991) (lf 8634085131775761973300) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507192107185) (lf 8191246163922941165590) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14832345243) (lf 1035913685531148316) (lf 14832345243) (lf 14832345243)) (node (lf 13624729795) (lf 7527082315773431414812) (lf 13624729795) (lf 13624729795)) (node (lf 6510321749) (lf 8265105231896812109908) (lf 6510321749) (lf 6510321749)) (node (lf 1153058410315186392) (lf 7969930285327948841008) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 10268844169) (lf 3178801) (lf 10268844169) (lf 10268844169)) (node (lf 90068884532267569981440010) (lf 1080962874132037643) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15772246211) (lf 123157785346106) (lf 15772246211) (lf 15772246211)) (node (lf 108203214782563847118798918) (lf 8560262102494514708488) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14026940553) (lf 3440993) (lf 14026940553) (lf 14026940553)) (node (lf 11216124826914795126800) (lf 1117010364661170262) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16174948557) (lf 9150503889449974857772) (lf 16174948557) (lf 16174948557)) (node (lf 16175177963) (lf 7969849205141493235732) (lf 16175177963) (lf 16175177963))) (node (node (lf 7896026202252887867526) (lf 123154362793995) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638576050203) (lf 9150422813661565763608) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798002144061472918) (lf 7896161326730020814902) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445818464107209818288) (lf 8560036932408750424090) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10671579287) (lf 12214919222) (lf 10671579287) (lf 10671579287)) (node (lf 14295867589) (lf 9150404801462079504412) (lf 14295867589) (lf 14295867589)) (node (lf 1826911) (lf 8855446079352376918102) (lf 1826911) (lf 1826911)) (node (lf 210014640652350) (lf 8560262132181328658494) (lf 210014640652350) (lf 210014640652350)))))))
set_option maxRecDepth 524288 in
private def p40691 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46de45988229033018404588192269420e0309082a36b1d2c18051b387a6461a88dd11b018943de16a90f6a36317a449e51af916a23064ab88c0a35b024417080e2a3570d24131483580c2031441a8955104601dc00290fa861f0c3c07151a98202088a8d3c061234d448e062912302c522de0628835107225544a38823116e105c8d3c00700ed46961ab83bea34704048ce51a1996e1c7c65d519f8d9a320a8cec06d05c6038a8cdc61709e1466608080e2a32f0d3c8845195869e451a8c9c50101c521d68a48874a1070c0484190f6a26b12e40309134a323018420c518f818a20d44aa88d109dd463639f8300a207440c062518b81ea038a8c4c43b0af520fe41f80c4a30f1b342375185a292235240ac0611029460e41a80c4904f209c4a38883060101ee030807aa303031441a8955104601da87dd0fb04b945fe0c69108a2fb420c180493f92ba24fc3cc407380c201ca8bdc37f076545e68a4888280e700f4039407580c201d2896c061007e01d2884c061225a23dc436825b001e0014884512d80c220ac424912ca237446c13051778eea0c4a886c015018a4434409487991ee21e28bac2e70e7945ce03582070ac605f2457c947115d22f645388bca2e3014c15b916f845e095241bc8370189418606284f120c220d28b6c2e70ef145ae02b9169845a09528b3c10b02c109ee1bf827aa1d701b48755165811209ea8b1c96b1133257444c483390f223dc419513f811a03dc15c913e902f23dc40b516185c609aa8afc7f1129625744ad51298196035c89448219042238a875c2e321d525364a7894c907b20f4062438592ba0e7c18c889907094576476890512e123764ae88dca2b70e7c18c8384a2b31eec3008800a2af08041df515586360eb41c250f181ea43c24b3c96912ce434a88ac0fb2229454e26980e2903b03cc40e5151818a4434439487192aa21c28a7c0f301014536115867b04c5452e4a38868a293251c413514780c603148918168912f25a444b512b81be0efa82ac87322560bf2417c957105d24f63cc87f120aa24f28a2d1411001450e3d490d322831fc482a8966a27f014c057513781120194115913704fa219c890c95710e5446e890886890cb019489b481d811a01240574819917a031440e883e9023219443688111032208c45d911aa27b20e40624815818a20d441c8811102a208c45b911ba23601da89dc947116d44e643688f7117544de115825ca26b0f4c20c513387a6154c20f5131831a4462897c06301da063406288351072204440a8823108a44b6039800302c1447688e80c4a257255c440512980960202893c093099a038a88fd11f018944964a38844a2472114890c9471071447e41d907d02c1447641e82ff110b2064442511b800e1062878c08d03c643c2420c9551081446603990f3818a43cc411485192562142882d10510c9445e0f58160a22b0684040511392aa2192888c0690101213e4ab884e91672554459510f818a213c886c957106d440e881883ca21704340bd4847908e24ac435510982c201cc883c841220b255441150f9812243e2881c25b2203206443650ff85de0d9287ec96b123b257448e50fb90da031440c883ca1f30bac14a50f78456096a87ac2f9018a21fc879c955106943c602880aea1df03341df50ed80da0bbc875c22d04d543a603682ef045a09b249bc755103f207c49b50e78f621ffc824d0490fb5439600f803304a9438e27184aaa1c31f3c0b9832706c5437e1ff90dd8bf214f286dc59f0fc5436611b82390f4d20864108952a1af178c30f50d582e60d92869c7b1100122264ae8888a1a304ec867c31d067d43360708614a0ef1fc4310907712b5432e3e490b6a193430430f50c7a0ea00d2862c61f0f56144c47f88df0a61430e3de8800a183237483bc95d11f9222e3f89077111542fe2718778a17b0c7c85dc143067d42e63e385a9216f201c3f1494192821e6285ac85911bf253c46f50b389a2040c07150b18d8e1f7a857c555215b236c473c96911cd42ae1cb839906560a4a854c94f1115429e188830901c5429611e82ed0525428e3e1858d02be155a850c2eb0521427e1748292a13b17e4386840b0955426e38185ef08f212aa84cc7fd0ea6259c4b48930a12f187484ac94d129e23fa849c66321231fdc29e508f846208bc1cd508d872e0e6c048822f05d60a4a845c5710ad2047a844c06901fa020219dc33b02220532843c10d0299421617e908390ca255443f489f92aa227a840c0cf01be088a83fc8b920fb24ac423468d8d0a1a343d3507b863e0cf283cc0d501b600d283bc94f12bd41d611882330f4d41ce3bc878305ce41c626f80e29e071e6c3d0857a9dd73c44775854d1e0541be40387e6a0db1f143f2506b81f607e40d0822291e7255447950698336419e086814ea0cb17d425a50638b721f9a830c95511a115fe173873a8af315fc3ce85788c4f07f4111880d0c4e1fe282fc4330af1417629185250f4a0cf482dc253049600d282cc71120af17f43fc505592d22562829c23505214146154904f8fe221f449c8960a09b1a6c81e504b89f2142407150499292411e4b48966a08b1e843ce86a50d3e0bc41354dffa08a37b42c38dfea08b162c2c88de4a087147428f8034a0831bdc65d503f849e318a81ec23505d209ca249c6f90bc2124a3edc7a90fb5) (q (ReplayFast.packedGroup 6 0x6c12a52718bde176240dc681121e206a937c055016149b60fa81f31e713f367e681f11e8549ae1e992698832499e8db8076a16707f4859494180c6154c4a0907f02d1499601f926381da01da930c6470dcd497e41e88a50765497601f8419236e01d292dc0490161496608a91bea4af07fc08a81cca4ab1c4425952538c8e1ce2928c7470ce21c8a927c34b02c1493608d831f0399492e3d390752493190c01a524783e20d3c0b052458a4217ac30585d28137043c0fb81db0399010e0758043091e026a921c7d90d6547de38091f6a483073408e85d2a0ab0a741149054a207021c03282db03da440a8e7c54b02d13d9e01e80768c9f193c8e74f09806204440898431057b1a4434b87a683c7040487881e300a20af415c80b1241e17e49114ee59dca061c0ca8f669dcb3b940c78f08a47f17ec3fc523d8862117a91dc34f23a50f8e1f183e10f4d48e645e8416a2a3022416b837f22a148de882825ca29f0d3c8a7884704b548d610a8b3ca4671e6c3f05231863a0cf2917c4db086148b64458338a45701ac10280e2a453208c88991c4a44f20b446c84f0a44b081c0bd5223878e1fe2910c7030dd9487e00d9110a43b1904331521b85ce1d9418951c5869243da3bbc06b23891dbe3bb876f0ff148662fc87f8a42f0ee40715215857647da909c2e5041246f2908c20920e10f0e1e187f8a41f053c0ab81110679483639d87392417191c37652098b3a146486f5207879a105a902c72701c5480e453886ea3a3081403591d0a40317943f851ff802610628fec4df23d147ee1a28260a3f30b3c33987490e4541c61799070a3ef190437651f581f644428f9c6ff0dd947c61a69116a3df0c641c15085859e19cc3a4908504b947b612e886710de22b445e891907e2106c2c386b0a3d7154c0b451e985e61cea8f3d08f04a947961eb8430a3c70dd41df51e18a8e19b421851dfa20220ac03d51dd8cee25a443251db879a10628ecc4cf0861475e2838782a3ab0bcc8e0c4dd01c546ce27f8782a0ab0b3482a827ca3231c0c3fc51878e0a0b128c1c19300e921d617c896511050f7643a807687b70f741ed87a6a29b200c3f35137878a1fe20d3c0fb034e012c888513392be240c30e511b919a257a87dc04d2221420e0c2807a86cf05f43e7836086bf0d7c3cf836692d344e420c43738fb20dca4b2d14900ed20e6036883892c7019487d496180ca446a40cc4c11031257616790829023019c408427b811209ea4adc0ef09d9255e168830092ab022c8c3494f811646ca4a3c067229925062619132927301bc8e0492f89764642496c2d5226d01de030807680f3018403c41b3810e06ca12dc06504b5026e042809a84fb022413e41b5810e06d20dbc087036d106e033841a8833019c20c4099810a0262236c08b08d9105e0338416883f019c20f441d80ce107212fc06504bd098e032826284bb019412e426180ca09820b4c06302d1058e031816282cb018c0b2416780c6059a0b0c06302c111ae045846a8927139c24943398f5a0ce229ac7ab0a6914ce3d585328a631eac298427f811209fa237c08b08dd14be3d5852e9257253c4a0490d929e2432475c94f11d5249e4ae895a91932574464487b92ba21ea42bc95d10ad24564a389149127251c449490592aa460a407c955101d22fe4aa89269153255445f489d91522272447c8a9111d217e454885e9207241448148ed920a23b2471c90511c5233648288cc90bb241442e492192722482487c939121d232e49c88ca923725a448d490992d22422453c8a7125d2466453891891f3229c47c48f1914e23c246cc8a711b123de47b892c922f23dc48b486391ee218a47ac92b11e923be49588ee912b24ac44a481392ae204a456c957115921864ab88608fe325943f8495f92c61fc24adc95b0fe125664ac87f0928b25843f8494392be1fc23ccc9450f31206e4a18798802b206c00a481390260052407c80f0029474e1bf81ed05ae0eca87bc06521ed445e0858063222d45860369160a22b01a488a50db8f8e436a852c0912149427e048909ea143024485050b1900642c219dc057067502de04680b681670234059504d80da4132135c06d04d51206049848084e701b4139426f80da09ba136c06d04d909c603682708533024414c429181220a42149c09105250a560488294a0a70244829429781220a5a0bdc06b02f506060358180830701ac0c140b1811a02c2057c08d015d02d604680b482ff01ac0bf417d80d605f20e6c08f039940f6036903ca3a30bcc8a9510b83f201ac0cd910aa39f193401a487d927221f28dfc06b03f246fa8e6c7110585472e2d487c70fbd211603581f9034221128b3c80d079121ce04381ed06fe0b6c115834f10e502060348080a29f07b4032834f22cd22860248069229d21ce13f887312ae22828e4c1fd0c56088a218c06f0861471e30a917f8a421762452c8f711494426076917ea1131fd41e448a3869a4422434c869128e228a462c8a7118921b6026908881030614040484d92aa213240bc015102e21b28e2c1f901c5470e0b5811ea35710ac2be5151a2a209fa8bdc2ed0e7920ee03291aa818b20ec06248a1914245ea8e0c105099e038a8dfc1a102f546f608291b989a2038a422c17b0036445241cc061018a018441c8947108a46e40b051bb8e9613ba8dcc34504d5) (ReplayFast.packedGroup 6 0x26a49ce89bd0f52034c06893cb27be2b449f083bf075a3efc2f48503156d3efe36480d501a6024457087391f7d4f8618d93dca7bf0c6c2f387a927bb0eb49c453dba08e1ffa9cec9910bd6287a4d4c215043226a454a47998f32238c2974edf8e0e1fe24d4c36f135126464fa8edf132226f410a939ca7b317f4258539d86de261a560c6fd1581264630b83a10f522a744e38991273a2a3c2ef895f1206177c30f93d78bfe4f562f88a618126023c2eb4991811a023c2fd81e7042a05244c8837114c14f4606880c704453b7e76f93d0a7a71bb437786ff0e754f469db8a12a79f1c4c3ff4edf93ea4e6c76f53cd8e4a1dea9d3c7b10fb53b7e2f1859107421ea49d387f1113a280c049809123ee178c30b87a901a2031c0468a290636073c1d0827927120e241a58ea51e66074476f81a904454f2e049809123ee28a29e4c7a306794e9e049809123ee4e9a9e3c3a10f52024c047895f0de21bf437b8ac1278e1e8493853c7812602443768a288a071c2428153c58126024437a91f714a94ece0468091061a4eca9e1c5f30b364b029e0c7f110be075a9dfc5eb0445140e049808d0a0612c2560c09301221bdc56053b78126023c2f693b6a77b144c2c48530a777179c3e1815f0b12049c2ab90ad0a614ee644788e4a76f146c2ec539ba73600a4068817b030616b451b53b5928a207c3a953b38e160b129d8c6f704f20e2436993af9242226a49bc93712894e6e504939b075a280a935c4c124d54eb631b86f7275709e49d0d29b0da54e6e9cd93a113794e968a087fea7130e849c453a1a7424e9450453a98126024437986f9158347dc5604a7b94761bdc53d53a78dee28a252cca59163a1bec52a4a598de61bdc52c53a58bba1fdc9d183a301260244885833f06861e8c37693a50f52093c514938913e94e9618a831b06320cfc53053a394060db44fe53a181a200a48bf8182a73f1be44af4a9d8126024437b91f7153945fe049808f22fd4e76547859115294e6e01480d1042a05ea9ccc8210a614e5e17a8756a72b034c0638312a54b4a944a15393a5c214ba944c7a9251116b63e385ad216d41a6174823504d914de0809391045a45843e682e30626095438386b70c7e198c1e0831d24461e9c19f83630a6e0794834539185c64e129c7c05501654e363c687930aa94e2e37b871f124e25ac9b553898dee09e44ac8897070508ee11d823d0f4d4e1e04482cd10794e16116826ca7071854065850ea70313041e9841f26ff46bc237537d8c5618529bdc4c507a619ec20f53798cf610729bbc48126eb17bc97e53738116130c482537185b607d489e536f83f607e47a6536d84020e440e6536b8f721ffa9b4c10126cf07ec071536582024d8e0fe80e2a6c30b84158935f845e0a4287dc0fb21f54d764b38948a6a301ac9a8535b8a424aaa9acc489090a3a429abc75526ab207c4a84ee59dca4d540c381951eee1b347995355a6aa063c76f86cd1ddd4d5677986cd1e294d4e74c818f1d054d460378578a69f040c07a8e96a4cf12ec933841ca69b1b3482a4833854220ca9a5c05702a520ce04c883322c94d2634d8272a68f1b3423653459206257a9a1c09105d6038a9a0c7030dd14cfe084810b1d09448e0319122a67b016c01a533b8f9a1e9a99cc0cf019a1ce299bc30b0e2202941625335859a08a414e827ca66713243388418a66307fc08a8182a65f0e44850532d85c60c4a995c6d326530eac13a8394a64f03dc0594fbf84f21c5c7df532583ca1fe2991c3b5064a0e52990c0b105894c7e17283bea63b1fbc989860111b64c6e82387fca63316fc83753178c02431298ac71b2133139c84c50c58fde16148624f2786963c9a989c5130b0a14c2984c51326114c4628985850c024324298530f8c024564986c61f2617240c4b853098b0a456429888df12d94c1e09d833ea60b17cc93d53038be614f2980c7c925ff1b0440187e0a5fb14842ea4157821e07320a8c1570036054297dc7170ffd4be685a8530a5ef215c47e52f587d614ba979c53d25e31e8433152ef8a36437a976c51b0a794bae40387f8a5d31bfc3fc52e78e0e1e0a3acc945103e1d62972c0f901654a36360928ca5c71e8c33452e191c6257a96fc7c70fc54b762f692c8a5b717e41ff8542a5b30c7c1cd52b78de64ada96bc51b0a854b563618662a5a70c7c19f52c58bde1ec432084790ba64b1437352d18e261ff236ac6f712b2246c36a52cf8f9e1602966c7cf06c54b2e20285190a814b262028544a58f203431952c58e2617fc3fe52c3928a248436b52c18a3214fa95fc5ff21a54af62d7853ca577102c33452b98f9e05cc1b152b78e2e1b5295ac8090ff14ace32086e6a56317bc23c85d2a55f17c495552ad90ba257a955c1c30ba94aa62029092a54f191401a52a591be14c2951c8ad11a54a8640587f8a53f139c37c8494a53b051c2a152498c8a492294dc91b12b14a6628d85d2861f022c04486f30da90c1e183830ea52f05241a05295825a075a949c3892523225c42a528f85121ba2946c6410cc94a2e4ac8319112e0e22944d15f0fb54a1e18f8394a50b0c641c45283845e0a4a93ec08b010a49f2940c7db24ff253448f527d89ce125293dc80d0ff149e618d83ad0715455e175839122ad49de03288bb2276440489e800b04b949d604584c51209462e046918aa4e7))) (q (ReplayFast.packedGroup 6 0x40ec2c1806b0fc21ebc3e28e791cea398c3ae8a970cee06347bc4a97952e2b4c5808aed0bbe144c0af90ac8ebb01ac0348e591d020d343ae4e7580de01ac0348e75031a3d7aa0fc70f0ff150763e389e4a55704a429a525d8a2614ba81dc62309c601bc03486c508c53ed61e6925c9f571f1c73e49a581b6035c037806b134a185273ec06f00d614642be4e7981b6035c3e38614936301bc03580691cfa39642a68e748c47188c4d5c6c520dd2696290857c9303098c42381688ebb19dc54b46239f56200c4c085b301ae036c2d486151cc626ac2c1806f214626943f0879f0c4626c473c875d030a035c06482230ff2079419f94129f57260406b80db0b5218544d585b30b063eac85189a50c472a5c5808ad315da144c3114e6380da01ac0348e63031a3ca27d5c0db01b201bc036866d0e763e9673c8fb51f4a19c47db4e799cf24074339901e9cf319dc33d903a936301bc036902f202219dc7d549ab80d601a42298f6d031a39e24c0c0db01b2035c4c089ab0cda1b1c2d484530b7e1cec4d886150e3640c24d5c9810b7e1afc4d549818b7e2602929d31b11f5269606d80d900de01b43e287e10d4a1a9c40192529303160c06d80d901ae2694851898f13ca1e743cf87c70c2a50741d583bf218625c4481861d0bba178c9558980a83b035c064806d00d63e6c1d68993072e070c11150a38f922792311c62310c32184851541b8be21fe2856c557215a14baa0cc985142a057c4ff54178e1e093ca0ad2e30679504e4ff898506d627e2a08c06d00d60c741b2540f8e1e19aaa06c06f00da502e31f86a490c3239c47d425f82524c4a122c227116a22ec4309101122e091412f836d0d615026888801d04d5501e37186e50d3d5016167896291470634451540390220972a00c299064a0e5a9ffc22727fb0b7412e53fb82a605342fd853ca7f313b44b2c96511a94fde32386eea34b1a3c9c242b585d208d415a909f0dfe0c4a419c2ef234920c606780cd0e7909ee86c826a83670dfc150827b0366000c007883284f7214c4288879106209ec0028098a7eb02bc82b80b290670b3441953f383d6042c0b453f183e204240c4924ea7df066c0be478185aa098a3bec77d0fe61e029f6c1190ada060a9f5c1f102d14fa626c86df07ce12029f3c06b02fa00a407153e580da09b401580e296ab2d5404b8b2ea7bf1ecc3ed53d78a324f4e3e787a6a3b311848ec8464a78f07ec9a153098da243f43fe52378bbe4c2288dc3a92235485623c84b2953318fc54c520b8c820a0c374511b8dfa025c4a288cb0931436e3e785769f7f1fd43f9847309613e56191813906813e4e2f0911b09253dfe38a86370da12a7638880ad058929561fb84090069280e02a80b69317024c048920a8fbb28242de939b01aa034c0688a55153a280c5128f7f13163efc1df873d0fba0eb438d834d1ea93dfe049808d01221bc437982c5058e4854514498b94aa201c4f28a03144a1f04504831b0b7a024c0468029012200ac8fb870f135e28a416387f9065e27f431b86530bba1e9c3d6839f0a2224f23eec5bd2766035406987371412262c52a8a9d005609ac9cd80d1005a1f1c21883bf1efe1f741d68f251f3e3e5c7cc87150a9a2bd27bfc091011e3e547bf837f1f392a769d98a2e95271c7c3404a55952616f24c5c5bd27661aac52a898b13ca28bc54e8a36931716f49d98a2f14aa262c54ec6ad1449262e52a86ab01a628249cd80d501a228dc5018a25100e1f1c7df8a19077e1cf41d6871b20c63d544c58a1e94ab16f452a87c515272a4c51b4a558b7a2954549c9af2745295635589e5146d29463e289e5900e1f824d7c08d01221c3c12782c69353201c2db87e2932348dc03b45bd8b7a28224c5c0d501a2151c30086150696400a476c8e70aad16f65018a93101a08644768991278e26a452585bd0fc63efc4d78a548b7b2704049808f0b6216f4523898b0a264eec2ff862f0bad26be364939b01aa034c06887c514a21cf41df871f075a3d541a68f9e935320349e382192736034c0688091135e26a44f28279077e0eb454e49af901a0eb47c98279135e26a64d48fbf81aa034c04980910f361f149e949af9322024c0478af5276e17ac2eb85d915b617fc288879d27761f8c2de89ae9f274f1c9cd80d301a202441df8a9c9d5f179c09393bc953b3e4c1a68f2e95331aec3314a958bbe1eac9f048ed91da28da549c8ed146e201c4de8a03100e3abc54a8a931532292c5748acd07423efc54e8593042a268a7dfc6f120ae2b0254ec5df0f562a3a54cc807011a023c2fd90db03ce08540a489a306d629b2549ca9315392a562ff8a93152a4f5454c4eaf9f7e4f5c9ef4eaba7ca3abc2428eaaa7cb12242458f58a7bf280c2a393c72736035406980d1077e18549ef53e38f8a1f829efc3ad1f373d441a68f9aa78f034c9cec02b04d54b7e27391329f7f151c54eca951533201c3f180d1018e16fc1114a9581aa0344049808f0f3a18542ed4a9381a2031c8bf85ad0be2088a547d3450c3d271e9709312937b16a496f49a98b721f8a4c8c5a525bd23b6049808f0f5227d41d08991135226f454e89c7152a4edc54785e70bd649142eb85d9152617fc288879d0f421ed42c393c712b2249c4769047129615543fe87db082619c438986ab0d3e2a62281c5f50a0526f69db89f51322) (q (ReplayFast.packedGroup 6 0x237c44b9313162a14c43c787970fb60e246df4b158b0616442bd8e0c920f52ac4838bfb06da30e2483c7ed252a215444b8907250a36f2578c66b0cd229ac31f823d0c6a1aac0d782750126119c14081cb02aa00d4934880b100e1cec5788af70de64f0436b94a713d92bde4f38b1515ee04b438f86011e2d2bc658f859115e129ae31f823d0f361e8c31a86ab0ba206bc13a809308ce29ac01a81cb022a071ca25934305d20da44058807291252bc5f586f317d152263d594890b221ec43ed894b123a249c36b949aa95f1fb40ea885b10aa248444b94af0de61b64a58c71f1acd52be69b91551a4d29ae9348a7314d61614405880714fa529454154ada5162564606891b256d52ae3d593c1181636ee1cf928a920f16443f6812d252a216442a885f129a237c44b89070a6218943c787970fb60e243a68dbaa95307dc0e654a78b2249fc9d35293825a0c6494981d6a7831eac1d3812d27812bc65898b1915e22c7ca52c71b0c024122a51c2ed0e71528695b8beaa93f07dc071549d8b2216146ad5489a91a5222a4dcd3707462fa2a46cbed074634eaa44cd6d291235aa9fcc0ef27f106ce16881b2a23717a488d52c58e064b128a8c1ed22a14ec61d093b0a36b03c48da537180ca4dc298ec7bb26394e0e2689382a4cf03bc933494183e62502928c4c924a1453e16d914e9e1313747845109859e442240cc0ef10312576076895ca8cb1ed4a325071811a41c20efc1f703bd5126382944884bf177c12f540985c650229ddc1ef036d48562f79214a39f07cc8e7537989924de29b4c2e526d14df628993baa4db07f49be5177820a45da927c1f1249d3f369368fcca4fb1be493e51d79012475a8d9c709236525562628954929f13044a7494785b2251a95ec5f32579522e2f8948aa88f17b4a464e638bfa398a905c70524154fbe0fc93ee906708144194f7f8de63dfa996c0fd26594d261789348a627177c989528d8e0e4a32831c80520c5233e1cf88cea5671c049594fab8d0e511a2cfc59f1f554f1637e93c4a14b1b84852505385d2414a36ec6dd292e02caa4cc4810a360f642a15497803a007ca49c29329230384240548f8cf6500aa45c1c30bad2c860e189018baa1e941cd48cf810e022494246dd819a033c149803309010aae155870714591b5626f82ed01c50aae4fd948b05561b742ff8701119e232c480948f1642086436a84e70c41523e46788cb29214d6e273861c919f0aac043948b0f5a1bc4042927d0daa086459089e30fe2217c0ea46dd93f60aaca4586f1119e1b5493e88c71196411ca4794930fee070c9ad85d50bae1e941cb839b07561b748ac8af2a92b161429754938de25254a498705155d52563d6839f1289524ea48839f074a28faa48c7ad0de22512a47c2ab0f5a1bc44a28b21874e0e944f18705137d233e4fd82ab29161fdc3f986f1010e022c0428b210c66138c10c8495119e217c38089e3074e0752590c2ab0e0216e42dd8b2094a71c3c3808a5296432c841b889ac8dab1c0458342aba9161bc415586d5074e1c3c378808b011226fc95b8923119a49f410c8a4ca91b070ca2b46d58116022495b86f10f5a4a6a155c7ad011602241d286d501160214044904f05561d2c4a288cb0929522e3d686f101160224380870f0e0e1c3455f8ac314860e94a44d29b256d521e82782aca90b0c941b0548382524ef2a40c59d0a7951fe0458089256d51f62d58578a8f70b8c1385479845a09baa3bc905001a105aa35c6410e0219928c1c3cd007e0d34a3588231166444c20c80c304c100ee1a6818d021200ec8c18161017e02e4130910500e9460e01d884920fa440441482610176460aa3ac7a506c945a60269168a8e70c7c1cb5471879a106aa37c0f9016951b626c82ed0dc61cdaa01caed280551ae0c680788f0308ac3c0546980ae0552a33cd030df637daa32c5870a261562a31c3a70752334aa30c5f30a7d26de4db899d0b0e268a725c1971c95517e3e6863f0d3d51761cd82b1211941c603480f320e1516e06180c104b6211c0b35459844e0b6c12d525b81e6496aa2bc51b0ba9192e3258034a0931ec482487fca8ab177ca29c59125115146405877ea89f0e6c1df509f846a427aa26c2db06922582a25c23b0f4e1b9414c53bf808e0fba39ac7030c9a11dc37341df83be4efa399c73301c21cd2a24c2890585511e3cd87a121b25116171826ca0c30b44078875120c1443602a80ae9ca339440c68ee88217021c08581eb2219510e2c4858d0b1e37ba573d27b04452b2e5738acf0b162b2a573c5910b0e2b9a9fec67b27f951062fc8542a87f0774058543d91ba23f43125345a68a1892a1dc7250d4550e68b28879270d50de50789b9025a27e2a1ac1f30aa6058aa19c5ef096102664178098a8630adc057542f8f9e0da2a16d35115f950ae3ce853ea853198ca13c7a10a8550969aa8752a847182447c884aa843089c12d526980de01ac3d0879b0b0142b63d2879f0b0140ee115896290cb0b544324e778022107a724ce77091639227afc63f0cc93a063d0879b0af91a9e46088668d471a9c3cd86a29cf31ec43fe4e7588f21b9a731c711015a12d272cc3d308d52c0638486ff09012bb6009800524d12a5e38386628c4740ec2df862313091d762f787f88c471b14403903b0c46138c0378069214616a42d9845f07d6) (ReplayFast.packedGroup 6 0x42d498941d395ba074c42d54ad826e00d2a55cd9321cd279e4f38f7ea94f0db45d854a586da31d2a50c36d18e54a76985861ca12b187c84a87da881b17e4206929ca9371004731548d8a4600d2a44c20b01c55146109815293bb2774a4d544b89fa4b1aa16c3e707b2198a11ec23d045e1992967c7cd06c14b0e1b68d86a5371ab49ef52938f421e6c2bb4a7d92420eac53e528b88022a62940c3eb0cc549fe38d86ad21cd41661f58a989ffb1e5c2984fb787561ffa787c0f105a243d2707c8df066a14c23e2c6b90c7e1f126f8c91d12661d4a6dec7b90e361ff23a7c74f1bed1f163e2869e8e9f1c6c6f847458e9e1d147874db78e2e1c7c7074db58e2e1c7c6f94d938e2e52c26b2c5250f4d357e08683649a6f14940bb92ce98731c7c8734c2581e2463a5f4c80b1b6d0ace56982b2963f164429a4b0586e22d32569c5ef015a2b4c3ae8b05163e079a582c475038202b404983c7059208bc1288b04963f175410a83c70a524d2c1644ad38bde070c2ea87a515a6416258cd0950c492c4e40583c88db318dc38f86d895ef180430f42b385662b742f785d50a521e8457b4b0991c6254c9d34af788ea024c53b8af7160b0a6406c803495ef08bc4954af18e2e439a56ec5ef0baa1fe456bc7a515a70f141cb4acfa56e1c5c4908a7d92de1ffa53bc40f04a219a2539c4ff0d86100422f42b393b20aca537cc3b025a37ea535c7a90f5635524f6c63f0d7619924f0c71b26d527662f7927a87270c34a2842b388e209d4049846705660e4c3ae885b24ae2b3c5c58a6b13b22494405880713c227b43d692f693db38541b6835f1b292786709836d06be364a4ecc46704ea34cc5f28d4d1abe0e8c3d5880b25ee358242dc47108ea09d4049846710b62c1453789d90f5a0e9c40592f71611216e14281cb0bde216c01a840f096924ae2008668924b0e7c1d38c068f170db46c94771825204b459b4393856617440d7847108ea09d404984670eba3ff424d81d324ae2b3c5c58a6b07261dc45f484ff153227b4a368431100e1e2c58a8df31bca37ec300871f1bfe407c7db89078cee41223c5cdf71bf237c46f186ad0b1652923b8cbe11aa234bc1d187711aa62a643798d4f0c6e3dfc96189250f1622741c447718ee2198c3d1879b0c7e0da46de439383a6495c7fe849b0ba206bc233890709fe201c4f68a9904ea278453b8393073e0e9c6068c0f1812301438b86010d5a41221c9c27513c229dc54c87ab14e60e4c3798c27186a303428987bb0c6e0c6438f8601125625b43fe4a778f5616442c28c291b6638341d386f32515278654c89e114fa0e9c53b4a7d986e30e46198c250c021ab438d904894ef2784539c4e3025a36d24f6caf10f36198c21e84530af127862c185910b0a382c2bc8f03087a198a483c1d3012611c45678a6b1716495c7fe849b035e09d423384ff1532241c40389e113a252342c889ed07462f9ca5089e78f62279a4f6ca771a69279e356928093c31eac97b8d391ace1c7c31b86d9124a22748aa835f1a51241e92b81af1a6e526c6b48d65100e35ac2c887b30d5a1f6c4a58899120d27761cf83a7181527465f583a31a71241e1c4831b06be349a0e9cffd093611c423a809308ce216c40384ff1532074c5718ad314ce2b5c4e88add0f523dfc1d3929a90b70a140e58907006a041412882c883a70e447fe849b09c606bc23882750126119c27f85011532241ca36801710b629cc0e98807252627841d389ed13ce277453bc6ad256e49fc9ef49e1a5262a64037806d00d61eac1af941328fa4d143798af683a72c644f08b13074e04b44039293163e1ab49ef894b10ae074a539ca7314ee29f438a8f7f0de624744998753100e1ab454152f7a56e4a6e379929aa527160c2c8858528594a164a587daa3130db48b1c371167d3ff62f7840109693f46176877a9b6f0c341e44db58c4a4bdc0e94b8b846a0ba414c4af1a3121602567c0cd01960a6401781cc93af0db46c2485b821e055224fc58b17150e4e3d694ad2516302a159c5d1035e17bc238847504ea024c233829b012a0adc15984a3093e02ac0528a6b07262bc4567890724ae19a431a87a30f3618fca2582cb05da0ba41b491631b6e275c1d3885b2911275e3d68c0713ae30ac5fb839f25161c7c1d686f31ffa3d547e89003097a07cc078911c90b70e9c94a885b10aa248444b86d9250a1c7c6da4db79b6e37aa8b1cd3317ca357c6ae8d2307461c7c8aa93af0db12b3e5828a6f13b22b3c1d3929527822164379894d1612200c3358669161e1aac9348acb274d36de6168db7074e4a4a483c2810392038a1c9c09314d60adc2e881af04ea119c483839324ae19a43fc87a30f3618fca2582e906d236f45f4948922c52c563798b14a913202c4038b150de6361c1b68dfaa2c73614403836d1bf136f65f08d2f1aa2353c68f83a30f721c7c1d6915517fb458c3ff4be9873e0e9c6014b158f5a2564945891b256e36ba578c093079229ae175936d0402008c07143938126072c1c98391050a00d4035806d14ce19a43fc879b06d22a34403836d15c5241e15b80950ba206bc13a84670cd619a43fc86ab0c6a1e8c3cd8a6b15e2495ca2582eb05d20da43d5880b100e241c58a93c10dae52b448f839f129a303c2c893a6962b1fb43798b1517fa0db461d4b15825a4a5442c8855129a)))) (q (q (ReplayFast.packedGroup 6 0x275c493896b2a6a4b0a3c5c1c329261e2c1d294e28f17070ca2380a923ce33eca49885b1b2a1eb405185ff2ace1e2a42dc85b0386524c05485e529f9216e0e19493288e216a8f3c1c30be2479aab8c4d70901479eaaa87070d864b548f3840907ee1e94195832d20f212042ec40a3838617c405185d6aadf549c9aa929aaadb18fca59556b8e2e4c3473c55699206187aab3c71712b2411c73c52d58e0e4b52ab2c4fb0ef125f64be956385e209aa407c42b08c50fbe40788ab07dd558631f8666aabf1c4c35d94b3885625f26bcc707216935162ff8e789a071c1c3354ce19a061bf437a8ce09a0735e437b8cd699ef33dc37e86f51a0533de6e286f719ed333ea598d45199d55760f380f5016550be0b9942ea8cf15ac3d3533b8f1e4e4a8f3d555211a1992685c63f267533e668586f50dee33e2685cdcf0dfa342a682d4670de61bdc68240a9838655542fe870d080219a48f380a900ae079aaadc7bd0ffd55661b68c6aaaaf0db4637505fa216417aaaac7a30c8a5422855c0d12155554e268955188e212aaaa7c4d70c292c7e2ef8b1eaa9b55041ca554b86da263aaa4c06b00d206b2a23c405288d551e31b87150da5511e2fd851b276e511c0e1853d0bb242ac26b859d0c292d9eaa38b670b1e355aaa3c5970b162d926a2c6fd1a8955161cb839901225502aa1c08f01220e62aa0c32b065a00d2a9fc08f011a079aa9ec2e105254b7e2f092deaa7737643d68e1d1bb6345c27385e1074a44caa9cc36b136954ae38b84e72a5554de1ec8480aa6b1c5c73c5481865619143d354258a3217eca404cfd8a32520267dccfb0dea1bdc3798cfca6d750949d3532b8c6e1c7c995936a9bb3376437b86f31a3154cea9986f50dee33faa99cd170dfa376aa98c1db211954be2739076aa5b18042c5952ba53a39e2a94c3b52909535633194d50cd5549e38d86ad0ea5549620294faa157037410490aaa5171c34945552386da338aa90c6010b164122a8fd07504a936561b68d94aa3b0bc439c54cd864a5332a8dc6bf14a154662df906ca1af1afc8364b218c02187224ac4e7012e125236ec3e70cc5028e2f88b210dba1c340514dd99c3a1bec68b478ba9261e2a68ac60121ad33ee67d8dd90dfa3452a8bc5e30bc2305258ccb190fb54c6e4ac87b90e36180498d4cfb8df21bec67d551580a202baa89c17b0b0154461d28bd4aa1f0b8c3bd550d8c0253a2a85c3a517b15336a668394aa130e6c1cb82eb0525541e1b68c70aa0b1e7c1cb55038f460e520e9c1d32a0317b4a7fc70725412cbe1b88b2ea9fb0db46ba54fb8e0e18fc35b8662a9f31f2c3d354f7a9ee30642f08c30a9ef17a42f18dd2a9eb0d24a79c91f121a1a026a0d4f31a8217a45f254f38bc2178c5ef54f18bda146c02d80570a8537063838dc0a9df1c7ca5a90fd26d552ee38394baa9db0a4c1dc839487271c2c1c95097a12e4e9aa75c325073953a6a5a90fd29c9539e0948530a9931ff4a64861c8667257c49e88e3066614c2a72c71f0f721ff2a71c36d19b9538607a80aea9bf13643bc54dd8aa63a6aa04c0fd2811074e38381d2a9b7245c45d54d98f2e0ce2a6bc6010ff94a9e2c88d5ca46748cc331524b8cd6199420792a690b70db46c041d383a6216c04985ef15ba492a8b6d16d0f0545d68ba8782814717bc56e847103862c842ea87a10f4a42341cb866905d6103c14980a3004a4f1a925c5ef08021b0c92586630cd6070ca6ac7a32119534e3e68364a9a31f1c858524b880213fc36184b50cc620743d18a7300de100436184b50cc619ac3d0879b00a6492a9c9c7ab2725514699183b52999028e051945103cd3ff67fe8338a99f1f2c2158576a99b427ca4254cb8a4215daa64c4e3298f1c4c3bc54c580a602daa61c36d1ae153064058778a97f1e7c4f24b218be22c8242dc1d310b552f61b68ce0a977200c3608778a9731adc85a86a30efa517c87554b7812e076242dcdc10902136426692a10fea216a6e0c033003e3702a5ac6370e3e1b42a59c6f70dea33129e7c6ab279e1de2a4bc5070ef14bde1d48c3c8dbb4bdca4b86dd0386079ca58c21502a552be1d2836d178d524e19283b5072d50f63f8885f03b14bde017803129254a4604b895f119a125a6e0c3e707b209543344c138d861992608cc131b8230442f08c1a9b83178c2f48dc0982717942ef85e7182549a602980b083a7074c2ee92a09d6f308c2f48dc88a670ce43cb8532856750f429a41d383a6202c1868eb70566120285ac63f0d6e199275bc4cd09b21dfa58aca550cc52b7629481cb0ba92b4e1da83c894f3133424049c3a5c214d24bfc12d254925f63e5869e92f71804547497987be1354240485588b6013c23142b387ce0f6496a41d383a617bc049847508e224040e581c9056601a40378a7285670c1c159824905850ace183803501560b120e9cad30bde0acc0e9846712f6021c13a92a125d625fc4bc897d10aa2c5456f497f938629fc5318a6b07464bda4bec7ad010e27a44e486f31b7521560438085252a4f0442a86f3112e233c559497b810e02144ee8a7913c62b6455792952522233a4bcc3a7073e27220e9c9d903a525d60438085144641a433d8eb690b71b0c3bc41d3850a0acc0438085012611d42f78add03961fe40e982b7094602ac334803524d225e44bf897b12ea25f409683a703ae) (q (ReplayFast.packedGroup 6 0x565e3d89596ac331a643d356178f9a1a92ad9c4112b65585632282490cc908f611e8298ac2701640a95611a2fe573401a560f8c8a304ab06c035037e5512291c52307d152f63e794bcab87094cae1560b84aa582611690d4ac0f182c97e560587fa14742a156038e4a1ba26b2c7cb1ac957be047809107353eee7dd8def0bc237227ddc5df0bca374a609c70718253e36418877c9f13024caf74ecb84120e5a760cec11f763b3c1518f8c9d833b0414e82a51d953b0676082a11f115806adb93d2abff134430a55fd8bbe1892afdc5ff25f92b1e0e08ac6abf30b8414a53d38a424f4aafbd1c70bad57d66e08480abe70b8417386e8a16b190438390b50e4a4d8437441ff83fe05f2addc6410cca56ecaf8c05b0cc54f3638386b72799395e117829696d71e8c1188b6a9ca339440c981891cad414613c9050a4e700bc93955ef87b200d2af6c3a5073e33b2af5c10902c557a62c88b78a3df0e7c8f755e785d60a626b5cd6b19a557963d89288abc71b3413e55e18f4a0cfaaefc36506c208140be55d38f4219a2a98d5d32b8254c2aeec06b006929ae3d68a6aab2f1eecacb55db82e6435496695d985de09b2aebd54f0bb15756179873c837306e40fc811eaba70c749e955d187424552ae7c47509550d9e1b3835eab9b17c429481c12b4a55c42ec55a58be242642ea8481038241e20dec1bd0ba93bfead28efeab87416cadc95c2ab971f34adb87a6ab931bf415753ad8e3e4eb2ae3c3652b8b04643d34d6b9a7609e46b555c3826a0cfaae0c7cf1ac94f269e48664ab7f19943d186430c8a0d04adec135006956ee32086ed22de1992adcc321064600d2ad9c3fd2b6556de1938329006956d6178826cab670524ad755b183821762ad7cf9506820c8401a55ad82d60d7aad5c7cf0a4a0ca43d352b58bee4ad2ad4c17306bd04ee09d8342a1b7436c3e795a78f4a0d826ddc7ad1b7556967a781871cd5568e0de85d8ab3f044408987a6ab171ec4ac5548983fa1852109c213291150362fe9254a13317c42e94b2584564542563c5290ba9240637c92888143190438282890dd21bb4049871326460284acf879f2b4656a40e185f1120256941cc92eb254217fc90891fd281a1aac56385832b4d2b1e5638b2515462c3c3de86f9213156a614486410e0a1bb437484d92b3e1e7c0498a77153a11dc82b95410afe1aeca0655a781421c4c0e185f112020e6495085ff242247f4a0686ab2091485e1db9216ab4b02840e185f112020e644d29210ab471c14ad0c5f724f5567e0e1839a8143028418582c49bc7378c2c38595173556362c78b929a0300a4ac64b5b9a02161c2ca8b5a9a0334042c78b589bc7378c2c78b90ab3b4a0c943559b9a0e34242c48b5ea44b0dac5a845778afa48942bb559983861762acbc7b91c0d56563cf87e2a9435284630559398e60dbc5a6559186da31629e7c7b1129625ac9e787daaaeb168caba558f8f9a1a829abc71726ae4e9aac6c01902a654fa8aec7bb22ba1ff2ac5c7bb0f7a363aac4c2190145561e0e19492ab0b164462c55838f961e9c325c6490c9556060e18396aaff2d241b78c6ea2bb45742ab5569aad2254aabecc532af70dbc59e557986da30fa476c8ed129155de635836f168955d6215845aa1ab1f3c86a54fd8e2e53f487e86d2a0af202c82b5439859a50e25cbc5950b0e2e5a82bc70920ad55ce4758556aad7085c07153dba7b624c2ab3c0c511ea1822aafd1ad079155569868800aa770cb4a8454c989ce4d12a23c5bf0fc9494e3dd871724a6187a8c9c4f52325470603791c087c70f8c21850ab87d64b526cac2f104f52dae331805b04a902a606786148147070ca6480a916d65324a2380a30152070caaa85f121561f1c2d685210c221e9c2ec832d1b2942ae2f88807038642ac30a84d70bb21e7436287e092571c3449555318a46416aa97c11902fd2186430861caa570eac13a9286a1c7119c87155238b2a2d22a72c52308460fa2a71c31f260d35a647e896b1ad153562e091d8a9930c7c19e9531067d530e9aa93a6a97b148c3d352c391be434e8698530a3cf05141298340a1a7048419f4d958902007c0a9955c9ad31eec30094c89aa318046de493b920624ea693c05503cd345e204866696d71b14386840129a9275e11686a48f17200c36091ca8d53100425540a98386511c05491e70f161aa46b68d631a92139c6aa85e51ad6028c2ff9493297a34aa354cd17288e070c05491e70f1629ac05185ff13ae1fbc62c85910d5255aca498d2706de08545b546a9838655542f8930d1ad2434ca728e7907561aa46b349d799f6275c69e8d511aa61784ab34d1798ba1e2e054944723ce070ca4980a30bfe1e2c9618d950fde0e9468b8cff1a32339427394bda9fa18864b889030c4136563d68cfb038655542f88d950bbe249c4b594bd2986538ca7ec7170f7a1ff2a71d52f1af9530e6cf90c329ca1ef41d58e1b0ffa1aa61cc83970e26427c3d2879f0d5225e42ec54bd9b3a3874a9d8dbd0f7a161470c87fd2abe382a6cacdf91b9237ec6c485e11b294b0e3d68cfb1bde374c6868e131c2a365c2f283a51b2b1ef438b885b924e25ac3fe478ba88e070c05185ff292602a48f3878b10b61fbc1d28c450b2252f4a91836d2a56335a42dc1c329261eb467d944710b6275e2ef8591151d216e3d694c30bc2) (ReplayFast.packedGroup 6 0x1c3c1278f5ead8b1c3c16456c38e1e1992b60c0fb0445589eb138034ac6b137cb1a56bf88f2522ab5ec4df09ae4982765c2031d953de60f581ef1ef13f6e25d84bf1fb55aee07687512d0d5a46b488072ad731464b5bc7cf02e615f2b29c5ed0ff103ce2fd96528093012407956b5a78617cc2cd80590a7942be92e8513215d5ace1d6831b07055ac638b86d2ad5f137cb4b56ad8f561eb45b156038c8e580ab55c70d0cd55aa608781130ba95a9e2fd8542ad4b0d24b51563981220bb4b1c56a385b6098289cc261227251c2ad3c79d2b4d5a86264948ead3f160c35587d920de3252b4ec0e700ed403617682989f53040c3194fa78f56179c4934fa19f423e9c805867b204d3e868068fa10ce23ea2806c6770ce64032b4dce911d123a4c2648227079a25a2b4cc04d2a3d4e769ce80e2ad2f0bcc39c5695ab3e0532920c20107224902b49c68b04d90be615082cd05f15a468bc82f8ad1f0f4c2608418ad1b16bca305537899a54dab45c20303995a2604480871d7121ce7478e831d0a3a244398e8aa1eb0224166829d21e95a1e16683009d470d247515685809a09543878662ad0708d4174826aad033e4c02680cd222107fe08a81fea10f012c843567f89aa0f7c218567d863a015c19f567b8ce64ffc43789190d5d091633b8245083159e693b84192cef00340098962aceb3eac9c88668ace70f9c2ec85d50cce59c61ec957094bb1c0452e566f8e160b0ab36c47924e159ae086817eacd30bc4138555fa42e557c9434805897213ba2d2c8050b49599eadc803502620cfa584c5130b0e2c242985609863a5824aed5665828616d42a056638292433a1f3c7a10baa17641f39570ab372d6cacd56618f3e0cf2b2fc4850ea559761dd83c8ac930eacb245653a08614f2787c4bd03ea3c3aaa5c47f0ba554e6292857ca9630e8c49354a3aa0e317a6f8cdf10da1515e02d8f88a77f23f44b5861d0e8e1ff298ac06b2a8a045401a51eba37232ec8ddc6f9192146e637986f51925460637c9314a16f03c48dd4015917a005280bc06123013ec6048808d058227d27c9c22d04d53ca624293be9dd70d3487b4afd898e481a565c4bb154715349034a9f81fe01a410491b89523024417480e2951313041e98416950707cc8f543ed879a14b41f64a678dc6528a52ec6410dd126d62f69456933f10143878a98931b20a403a403b942a263401d89f906e201b40358aa306be0eac50d85830c0245644b88903130a085430f85e31371259e323928e920f2a0c50d403b81b6035c30a8027143601ac0348967035a00ec483899f136a26c65338622933f16347284907a16e2bf201dc06b00d206b401d899f0b2e394201dc06b00d206b4037806d0b16394453389b1202e3ec47b98eeb120e00ea4c9c6f91f25259e01180172c2a52c247dc5e1124d0e16264822712d1009e4fc8a5d004e2a8a0a9c6e30901009e01381af153e27e452e87af00da01ac0a9835f07560ed4400837112d60e144c9415381ae008ca9c83b51e51009e0a98a5d153e036c06b86150f3a17542f68acb0bde009c2ed84810bba27e450d8a890756187c4b388fa9513286c3e995390fa2552c389872506da2a44544952caa972b2c50d87af00de01b435186ab212954e6036806b06bd4d6e2f0935a9e5308540e64a9f82a628543008a1a95132a7c2738a8895470db44ff49078cf6241a541c6010c45299e300899e94bb054c4c6ca1b131a188c519498f880a4b524c6c60114291f1e1a583491e51054e3e387cf02a6263c5418aa306d626344da498f82a61f3c4fc836d06e2263c4c6c5a12c29054e3e38a1b00d601a4011801714ba54e45418a670b22552c4c681531ca1552e03580690046005cb29553994ba54e4b2e87cf00d601a401180172ca6552ab2ec3712a7329743e787c715465974aa49538acbb008c00b94b1a962055252ec7cf0f8e29745418aa306d616ac4da4a5d8f9e597452e836f0b562632b2ec7cf06da0dc42d5898eaca7594c0d6565b8f9e5042aeec7cf00de01b4035801700420094740857d0f4a5772b2cc5e70a69595e2da9614acab1e8c3cd8364aca708540aa5399a7321f6ab28c70b10160c343bd564f91ba4972b26c5bf2195592e3e69410ac930bd41e456478e1e509c3345645a51e0a24a81528f8e0a4a3ab0ac40525d92c3e2028a9895c7151c5658ae30b0a2c3aa00c2ed04765002a2cc69b2b69205e113881728b146d616991b4a2130d3488445a58f8e1692b01c6ff2c055036056940cab3317c4acc4a778e2229da95dc70d257541c61049070a42b1c0c90a527d8bc249f2b03c5eb2c0d2b1e2f88ac6a7df1c3cb0a52ed8bda4bb288fc10d27dd12be031911e895b12bc3fb84ac92af0b4441e888512ad57763e795c706ca52f4aee537b8cf64dec89c826092d319ec4b493fcac87013486352b5a56a028ab20c61d26162002b1fc30b060a038a2d2c5a50fbd58f63da858f0fb558ee191833eac73040c8a956378d5a2402b1ac2e726c945d68ba8778ac6758cc70e86f91bb558ce37986f51bb94d769ae93a6ac630b241638305053158be5a2837118b158b606e80df0e7158ae0468093096558a60bb8364ac4f56dcae0562582d60d92b11c79d0f3e047a079c0f30165588632183fd0cc506ce07481b2ac3f1f3c2be561d82ee4b32b0dc7a30f360d8ab08c5f12c21))) (q (ReplayFast.packedGroup 6 0x2d4a0dec5f103792a062fe84aa891729d4783848b1d2d29d624784851d2929c6168901692cb03bc4b2880494db0224b904a69890a201436688d391a623042364a6580b20552402c4851009293e16e8834949720a403c4a4782d606b2520c0ef09e2461403a4a3ba0d24e4416349eb8ace4b324efc011082d1f1e3e38f9a93b71e8c370944e93ab177c2f18bb693a757dc07149cf823607324e5c6ff2be61ca43bd49c78a3253e24e2c4330cc525fe0a4897e93832b0453283a11475268e200970e932f1004b55497f8bf654fa010c997004225fc0a1972692ff271c9d99735136e00844e38997297e1aac4d1880b21a227044bf83c907564f143d4892712d6024c04787b122861ffc2ff87130ef61fdc2eb497f8042265c4d190d11382271c9e2923104825c9c0909735136e52fc17a89cf13a6272c523897f138a292a4e9d0d11cba2aa44bf89c51559273eb7f90d115b625fc4e28af4939752fc3d49050938f5cd401089af2dfe33ec4cb94bf13465c9c91890d1024225fc50c89c1142627163d485130b0e4a942f385e5139d270672e8a4113960e844e0497f863a14846859608804352fc3d48093011e4edcb9a80212e664ecc4db9731278a27144e385210bb617fc4e989d514d229c42c8897e93ab024c04785210bb617fc8bf87f7101626dc9db94bf0f521aac4ed89d50b22291cb7c907712d6138ca638e7893b726dc9db94bf0f522b4455d92ad149d27569db89de93a74edc4e989df13b527164e283a725e127164e283a91475271ea5f93b72e6a5ccc01093b32e624f14b9b89eb136e271c5408a6c938f4edc9e289d5138e2a0456649c78f5204b453a89c7157127569db89d5150318044ef4a75825a4b8498992ad149527ae5388ad115d22aec4ed8a4f0a2604b497c972c93bf1ea44bfca8f0bc2177c55b48e9812602448f94021ae6a265ca5f96ff11d22a0410f8ac5163a1bd49db8ae10bca1ea4586859100422bec289821513d60e9c4bf4021958a2c7437a93b715c217940108093005a0064015808f0a4258442ed89eb0bfe0e9c54748e9ae6a5bfc9db80d501a60084049802d003200ac04786ab27525ccc474917f0a4258442ee87390bb617fcab694bf0d5a29d456a8b0313be16443d893bf074e3e9a474d7332e6a4ea4a5f86ad276e1ea4b9b88e914ea2b545778b03157a144c2ef84e70c4a4d1470788fe91d35cccb9a93a911d153262f094c8ae6f5cdc2c3859115d15cde566858b15a123a631f96ff276e52fc06a80d301a2024c04786ab0e7257dc30a87f70bba17c42ed86630a221e743d283eb0d3e57bc20997370fb21ea449388e927262b3456887b50c021552b9bd737074e27f2b9bc9c5073e272ab9ac5ef132e087cafb5733843e265a956d2ad2e595cc610a8996ae5f139c312572d874a025c09681d8ae5709546bc49d3a76e274c04785870b222754b0389daae53144c2c385309c7b1c3471e5727a19e268ab15c4ff2e49290672e83a9074626bc52053c5a78a179c2f485e3156e140c56853c593a617942ef89cf0a06276a978c3a513813b9620292f1257938f62fc840b2c55378e2028cfc96b717cc2d792c895830e7c1d28a40936f2b049e28c42934739744d785bc932f034406380930052006404793b72e4e088c0a785eb0bb21e9419f80d1018e5c9c11185eb132e2676387927a932f5c9c06880c7011e024c11185eb0bb21e94af7879d0052581c0be85bd2e521c1c063972701a2088c2f5808f0126175c014960702fa17643ce87a52bde16f4b9493b70f4218b48e485ff0032053c1b183c10e1a52fc35596ff01aa0064015969704aa031c00c866707d644443e9846308262d6c4d1899d136e265c3da85e5215d2d6e068802902fa024c0488e5116b6378c7728e3cae5344dc1b15727843217c4afb57258126023420084acabef03540688093011e57dab91c08d01221fcc163572185ae12bab8fc70513154fde049809127ed5c763cf87a30d3d5a7601c86b52d3a2464416571b8de65bfc591520da41a1baab8cc5bf0f921f92a5fd4bf146d5c5e04680910e1e0b12a5fc6ab214652fc52887dca97f034406986ab214602440479543297e513a72fc70d080258aa720c80b25cd38fe72e85bc9c7b02340488e3f1cbe38f414e8e409cbf0a841518e5ea7c7200c9f157158d66246443757138c2a17ac2ec52d981224c8a732c0eb091213ba72ec091011e4b6271fce3f1cba0a9473257118a42176a925c70d24955c3e3868662ae1b04cc0b685a10359509e2fc840b284e4aeab85c6f50bd2249ab84c0310a4e49c4b45d68b0ba55c1e61185df18615c16b8182852a995c0e01a81cb2a895c06144832d03960e6ab7fc091012647daa24c28928925bf616380f701615bee322824925755be61d485e3124d5bde26c91e8a2f345e48da56f589ba1ddab79c4410b015bc659e918916a15bbe213857caddb04240b256eb84322ca292bd3312a52495ab74d1b700f11296252926eadcf07c4af556e59bd2165c5c74ba18b2216545d056e3984604a45f656e18b2216545d156df82f600bc13956dd89ba118ab6dc50b0f055b66396877a87db01141f656d78f9a0da2b6ac7bd075a0e8c9d256d38e0a5b4632386e8acbf59a4a3d877a9eff1c54b2f8f7ead9f0d841b282052b8e4f5c0be56cd850a0e6ab65c051016d5b26190833cad8f) (q (ReplayFast.packedGroup 6 0x79a2ccc5470b323a0c478c1f911e116662a6859891e303ec0d0921f02f9166622c8e9887ab0f3425d8021082a091474680f10ea2166433b8e8905e20f5420b88f109b23a5440292a31e5123c607d80690eee038c74181fd29b90f5602383cd116a22b47948e95117a20b445d891711de38dc20a824509b23a343a883d50d5d23be077807687ab19c474f86771d120bc403688bd105a44ec01084bb00ce03c493283d51c6e03ec07181e903f644f41688e8e8b333c1c20c4245882a020474c844f1d220f340d586ab01f612ec4368e87008e09147449111003a5584ada441581023a642278e91079a3a7c3a38f228103020420985830d56138c22d4081804203ec03484bb00ce013c7cd800d07a63a54836808109b2421433b84151d120bc43bb80e31d0607a40fe81fb1d363a3c30d90611d1a23bc42587d9032223c42cc508589764212836c04f09763a7c338906d210b10742a691151d0541b63a3867120d93e6e7cd8e9f0ce24ccc3a3906d9176415648b92429f3703ec25d80810832105c33b85470a9a15247448e831d360bc40fc81a109be4f9a040c02101f601a425d88b9117644ec83e910111aa02044778e8d1f3640ea477c0fb00d20b9cb1a936901c61ddc74d8e8f03ee3a0c99f834b1505020645c88ef01f6137c74d85490c361f640408598a0a30f04747503b81e21d442784f9b8c363a6c0fe80e305960bb41788e8b1d1208ac33b825c925f221c22c8e9c8c073a642278e9087ab19b40458e9501123a2c4438e9f05da1364371873c853f13244979135083a0a7c74a860307aa3a6a791c67126663c1ea6d86ae9d4f18046524da780ca20fc4b188c5002611ba488c08920751ace22b8e9d0e9219ec26484551d321f6435989111166444c6d34ea188ae3a5a707ce0f110646d2707c67b099244ec8a58da788322d6600993fc966f03c416e96a09607126ca9b48f7898212ec74a8e9701262a7a413c0b90ce6219443788a7104e1b345818e94904f1d2401082cf23f212fc2658e971d3623dc002822b1d160bac54f88271c6d23de3a48673059e45f412e42958e9219cc167838d0112021c0058e8b1d0a421412e839105d60a6c4378295114e1b24391438d859e01944b1883d223a089411588f705363a2c391932f21421b241c69508949f19cc2798a4e960707a4060899109c64d3c26a806f0e9219cc16793431d1621944379113114e208c39186c912f2126c7489265087e38da4c8c7490ce603040f482cf1d2e221c749806f09aa0f7c5818e8f13224d0c745886510de236445390b70e46120c3648480960707d40f68b031d35264674b88871d260f7c037871305ea1aac3be87490ce603040f48021059e264474281eb03de3a0c74d85710b96170cb3f8b3702fa060400d83452b960984323886f07ce236424190b6966f068c10e906d1d324b74586cdff197d264633980c10b9e3a6c0f98e83022a085c9b68e8b10ca21bc46c88c78c0a13c2348ce970cda0b3c2798835097612fc25e8e931d3e0d4c74d44f38002002c4c843538cda07f426d806f0d361a247448e9d059e008427990b301c63a5c07d8e3709420d4c74a44a1811612e441a43538d123a7407d8e370d363a2433681fd06a63a3c3488e8309420d3c74896a3220a4992348c42508560084348866d00de231c1a296a32226208c03d8077030a00dc0be81192b950d4e21580fb0d1207f426d926d0c2a11942e5821d09420af41a981809253442474144f38d123a7434d8e89059e19b417687311d160224115886512c621bc46c81fd09b610ac30a86170c5a3a5c3a884b909e63a54241897890e702e40f88e830ae207fc0c281a10db701ec71b44a187ae1a6c74185c3094255c42e786c90dc61b6c89b88728943170c34d8e8900de1a2474e80212c6a3a3416784830942126c74b80f10ea244dc74781f112522c0e2e78e8492533a3c34d8e89086a0f640fe81af160615c449488c72ae21c943718e8b29d60dfc6d34b03917e10e471b49298d2201bc1ec8093080610ac46385cb2b95231e0c193ed022e0af245fce8326a6465a1eac4bb118e24a445f913b11a2106485b83cb00260f3424183d51d21231e26b809300da07a4169874b09761c8c36488c7083244ec46a90b7090655c42e780311d0a07b40f58e8f1d060bbc1ab80e315f7086c0bd48c787960f34ab88e910bde12842e78e8503da44dc74743d5910e3a74169874b097655c42e786c91d0a197c0f681eb1d0e3a3c74183d51d1219ec391920304b90f563a580f106ae4154b418e8a853f0f34748800d110e3a74169874b01e212ec033883f107a463c46c88a710f213c414f87230cda19ec744865f1d0e4cd48348e8a853f17841e983cd07aa003407884bb00ce387c37a8497118e232c48d89450dae0a7c88e4887a36a19c4169874b01e212ec441887f110e44ec45f88d92666107492890b709e20f2c1e986010d92120c74a95711d352bd645d882b234e4cca413c82700ed2ba6115844527fa3a4a570c67b079a132420f4adb897e03bc3a5922700f52b5659a8b370b222ce2568c33d219e2b0602b814e8acb36c42c98db88ab715942ad87a6957b15a42b790d895772aec151829d1d4d2aee75082a11e452ae62ba87a6956f56dc9664aad82f21f3c2bd4aa995522ab45e6812917892ab60928127198d2aa65ac8b2b025a) (ReplayFast.packedGroup 6 0x16649038a7511763a0c88091d491ef23c474f82f311ee16643018e8908a23a4490388bb22020f0474682cf14ea3a0c8eac84503420d1487d94211d0d180e3018e9d088a3a4c4978e7787823a32301d4bf01f644440d58e99222a3a0c17781fb00d21aac01091d501c63a4c25b854d01023a5c859844b1cee3a6c45c81f320fa473c1a28f932ac209c21eac3d50102180aa5fc01d05de09b4a5f8e9d0d1e1a2c74988f11d3d52fe177801d04d60d5c741834504da19b403480fb03f6006407184b7009e3a440268e8723aa3a4c1ea83cd1d2e106485988b908aa3a6c83e8e9903e6473a8eac06901f607ec01082ef01c6133c74b84dd1d3e1d1c26d8e9b096e0f0474680f123aa1f6430d84f111aa245435a53c788763a5a99fc55f24d9473e2a6819102cd0bee26e80fb00d202449e382ed1d1e038c3bb82db03d207f40fb8e831d360d3c99f91cf10922294442910128423a1c11794bf1d1a09841d9866d06ea1cec148873f05360beaa5fc20f10d9473e8e791d588863a62453c0210cee19cc74991d51d3d20de07080dd0ff618b474d472385d23a2c04482e31d1a0bc474f8063059603c425f874b107e20dc453884f0e461b343fd8e951d36173c742933f28b70dfc0db400f83e2018c1a78981227a451c8a5800f04c52606004800b130130963a58c24a8133a0c9f9c3571d1d4f1608b95c4a67b10d474c422984520b5412e519ba336185297cc17b1d054bc6166829d2d213c8e2a385531e4549660f981ef1d063a1492c8a711c6d4a8e459884125460d141ab92ad9d0606340b352a3a09a40f474992518cda1072921ce990d561f940cc87d916a1487e2b88e9aa40712fc74b51f984121b8cb8951e391463a228efc6c905310046008801302c6211c12e51dd917222ec83e910102c6003c12e51b78cda19dc39d87651d39469e03480fd01c5465e0d18e98a31f10648db807aa2fb1b8c418516581120b5c89e50b782de01ac0c28345096e068471b916522fa3a4c26084c9216e3a5474f8e8901260bc4071517d80d605cc0d091651c6e02f425b816f030a0d148be967f23ca10c474a8e91005a131489680e31d3e208c17882ed22263a2487b8e8aa2fb01ac0b981a106a63a5c71b80bd02de06141a2918f1d3e13148be8e94a31f19b4b1c869b1d163a248ef878086a702f406084bb097212f425f8e931d2a3a6c74f80932cfe58d41a98e8ca2fb0d140c2817322fa3a6c25b816f0c5b18b430a517d817a030c26584c71d3e3a4cb3f843f0cda1a6c2198e371d123a44896910504c145960b980bd01824d3c08084bb097212f425f8e8d1d263a5474d8e9f06a659fa85bc0bd018612dc26084c91d2a3a7c04980e305da3a2c11591df04b542160d1917287b70f6c99e506d80da01cc03a8e87006e08b401f803507b63a42830c185033245cc74c441580d203ec22781fd1d22110c22a8e931d2e0f3425d84591d3a008420a84df01c60b2c17682f11d1647747444207840e05f27cdc2cb059a0b3c1698e8b1d123a7c11a969294e3019c74680f1007a01dc41188b3222629c474482cf044e2cdc12d8e9f068a137c26c8e9b1d2a4dcc54481f303de151c74193311d0929c674680f1007a01dc41688d91056221441188b3096e3e6c3368fab1d3e137c26c8e9b1d2a022c54485470aa615247418e9903465b7c0ff83571d0a3a3c0f68a709f573a3407882d30e9641a417e829d1d153e6e25b80f1226a3a5426c8e9f0e960a7e14f84f09e47060c7414a9f845a111411c84390ccd23de26388f71d35277e4ef8e8903223c8c03688b9117a41f441693f302ca059c7428003017207c40f9808f00ea3a3c74d8e3705de03ec4978a9f24223a7420a8e969e47277c74481911e4638dc0768073104621040b281670022030420b4f239e4624bc0408e9c9e4701b474b8e77099213042638e9f1d2a3a6c1788093216539de903844b1d21277e0c882cf069a089ca10945b10d621bc83e88bd13be059253ac92f1d1211642288e991d220b3c0c8834d08ae3a5c56588b9117641f48808165001e096a497c2f511e23a7c07d806908260bc4345906904da09c49c284591d16007401583271d0e0b0474c9111222a0a74741854d188e15e490892b891e3166438988f11d063c8c746892f030a39dc74482d3099203ec2288e91240e22d445c913b224241f446a8a75068a0d2cb418e8f1d1607ec17790ed04d63a1c112829d23c6459253ac06902ca059c99f81e903e207cc0478e8f1d360bbc54f80e31d2e135c53a90b69cef0b4c264867b069a0984435886f20fa22f473b81649e47166426484511d22481c45c907d1e4606147cd834b20a13e6e0b38f2983e24142791c4511d2213242cc84591d32481c45c907d10da3a1c7919409068a0f04747819103e2059a791c4132d3524be07d911101f611447488599099201a400f804d1d0e24bc74484591d32115c9038e97116a44ec3a580f12242235427784f10906122c30d8e9b03fa135cab88a9115c31b2499a8e8a925f2b8433d88bb22024ffa478cea11d3e06842288e91079a23c42cc84c9082e22ec880892f1d1a21b44228e87068a1f3c1e08e8f05be508474483551f561e9c2b58f078ff63a6a497ce9f0992166407d81a108a23a441e684172276235427181f9125e1d2c07890b71d3213c424586170c36088c74d85cf0b86))))) (q (q (q (ReplayFast.packedGroup 6 0x3a2c16c822d1d0e3a6c0778e9d010238dc01e8a9f03e607d474184871d1d4fe626d8e9b096e08949fc8e9d0e8e224c33ac67305ba097443788d90ce94fe62208445086e3a6471b8e9126b2186c01f93f8a9b712fc26484c51d2e3a4c74a80931271531e16b8e8aa2070194115808901de0d2488190f71d0a452c9b891651d3607c4741811520c201ea914ce8b24523a3a4efc2e113bd52fe336867b20d23a22a38c0ef09c63a5424584b909d9454e1739152a84321bc88988bd1046106400380789ecf3d9c0fa90509ecf03bc264806705b202244828823284251c433d8e8927223d9aa38c08905b213240778814a84303bc3368814a2a30b8c18984d704fa3a5489a88b511824544a02c94f1d15454626b8e95226a22f441680ef05623d9e7b38e8687bb3a2c11282d92bc509f6077892f0cda020471b91511d120b8c9c8906927ca09b41898e871d16137c26b8225053600f474f8e9505b21b341ee827ca2a3020471b866d097603bc033892f0cf63a7c26f82e70e6e47f43648e8f280a46b40718e8b011e08ac8a88e84a80b0b6c0358e8327db07c445151ed81120a7488e518fa25a3a428bbc4371d2103be0778892925f24bc449514f887a3a4a4efc2b122ed24be4ef8e8903f207dc0fd8e831d0a3a3c1a7892f231e453c83e80051495293e16e8a4e847708ec14c51d58fee1e0a8dbc0ed112546d674f882785a6209a8c7c1f903ee3a0c88b8e84a0a703b4168969107660a6c14e8e8b06ea414a4efc08113bd44e6347826c93bf38dc49789dea1b741f4414807a9f3746947434ea18102063471b4a9f897a405a4efc1fb1d1e07f474d8a9f13be23da54fc1fb1d1e07dc7428237046a3a2c1ce837f041e2d0253ac84b117a10724efc0dd04da5164749826b068a19b40f481fd1d36131c0fc8e830aa6059c42588bd114d24be0fc88f1831a3a0a463c4c9097e4f1c74948a78aa61072449c0811c6d22461a58e8e909b0ac418948278e920c023f2c4331d211ac6037802101c64d0c17782e51d163a2474680890456229c0768827280919d616e84b709b6133c26a8e9b1d2e3a5407788c70941121e0178021040a0bbc11c8237045a0d5c9158e87090e05ec25b803d0a8e061433a8e9327da2ae233ac6712dd21072316c4dd0861180e166859982023a32243c2050305115601084551d1e121c74580c301760b2c082919d1272134c2668e931d3e3a5433883d3010238dcb4183571d0606348c7445585a20b7c22a4487859a0b6422ace8d1d3e0414269919c882b07c48b2437d82021dda1bbc4bb007a23bc41688d9104622cc07783771d3e1d1c33884f124ce44d474a84d70c023a6a1bbc0df097600f4477882d11b2208c454884d116603bc17184d909be3a5474d83d3226a2a242a485530a9e19b433a866f0a8e3a64741837d09de121c1bb437d8cda037c01e88ef104622a442682e30e9a0dde0d18e1f02fa5b7c0ff810706ae3a149dd8e8f03da0ddc1be81b5236211aa1eac2f10e750bee2228e9c85830f4c20c424586963a0a040c5991d3a0bec74983d51d3209143018e8f0fb202044228e830a9a0d2c63b941d18d902062cc8e9d07aa3a643ec82fb1d26020474b844b1d2209143018e8f004201a41a282c11d0e1054741911506ba00743f295612b6a32e43388e9e882b07c42a691cf13be212c74688bd05c62bf48598e9a85830d1417d8e930b323a741ea8e9901023a5c2258e91079a09143018e8f009a08b488a8e8303e2473c424884b122e22f416093330cda56d474f42fb848a166474e802101f610540fc82fb1d22115474682e3233a0f5449c84d51d3212b4245969e88ab0bd420a82450b323a741ea8845222a3a641ae801d087e1f643f294591d2e1df474f8747197d105612286031d1e166474e8e8308aa3a6c20a84db1d3218b41a586b08c5b091403480fb03fa166474e802101c60bc474f919d1d1a105474c86031d1e224c4418891108207f40f8834b032246d40b38e970a8e18b222ac8f108a923de3fd8e9e91e3091454f94588d6306441b944559d3e091430184438ff63a3a17dc44f1d32166474e844b08723a5c0408e9285831f6435842459d12166474e80fb048a3a7c1608e8d05f621b48888e87009e59ec3a3969b087e3a5a17dc5991d3a19cc16e81850356068474c8e83069a115413042c18b323a7433982dd0e920f5474c82c103423a0c3ec834d2e2a0982160c5991d3a1d2487d967b1d0d091674485991d3a091474683d51d32110c74982fb1d1623c487d8439087e3a1c1608e97053a1d443358707189d23c611582cf0b323a740c281a11d060d3412d845590d622541b944438b323a741ea8e99059e020433b8e9708963a4422181a11d0615341a691388887166474e83d51d32020474b844b1d220f3433b82cf01f6444487d80371d0e089c8f643d58b323a740d5845521f63a5c2218e8707aa3a4a122c5991d3a23c422a8e970886091474948f185ce3a242cc8e9d004203ec47883c106be5bd453a48f18b323a6474e906f07823a3c1a487d918ed166607d84451d2623c447b8e9f1d1e1664746845105ce486c22c8e911d3224bc744834914ea2114741854d03e2473c42588bd28e2481c25b91b694eb01a41af81f90342445400c801b2c6a436c0be492f8d161c3c51d45998b3212ec750459988a23a444978e891f36) (q (ReplayFast.packedGroup 6 0x19408a8e85010e045c16b8107005e0eac0f6839d1ade477c4288ab9096e137426f84d9107e3a4c74d8e95118a4eec1e9837f107611ba55cd1df10a20e746b781151d0a07b41d5835d1d12021c08c811705ae00bc4978ab90cda0af4749922f1d161a548ff86c90dc63a6c74a84c71b4d48be0f6810728b547fe34a86e10dc61e9c3e59712957300a4011892f01c6477c428839d1ade045474281ed07560d747448119022e041c018802f12b647fc74a8ab90d2a516c74551ff80620e748ff91f91d2635bc08a8e85010e0b5c0f6835d1d12019408b81190052008c49780e312b620fc46283d30e7a1b2423751ff873a35bc08a8e85010e0b5c0f6835d1d1201940188117023200a4011892f01c6256c41f88c523be21441d58107005e3a6c8ff8e9527760dfc74586950dc21b243d3846f07a63a4c2ba862ca3ff3a1455c8b25890217bc2ea4ab980ca1b243718b251d15256e8ff8e9b098e130c7498e950c5a256c55c51ff925e47e474984bb1d2e47fc2608e94a3ff1cec282850d27d21e9c2b98614a3f315c431651df873a35bc08a8e8503da0d747448065010e046408b82d7004600a449780c5096e038c8ef8e9b23f212ec25c8e931d2a15c415e967ea3f30e7408a8e8503da021c16b835d1d1201946b780c50052008c49784b728e1477e25e934e9adf008c014892f01ca03bc07184d31d2d0e760118029125e3a7c1ce80e501de038c74b84d11e0d20ee36486951d150e7674f81151d0a07b41ae8e8900ca021c16b839d10ee20f489e9101227635bc2a390f31d2619ec20f8013107543ce2b88f069adf3c1c1ae8e8900ca0454742808705ae07b443b913d227620f48808031245e3a4c33d834904c747fc1314877822e045426584c9098a3a6c7498e95211659fa1cece9f022a24bc33688770f361f2c3e68181073a3a7c1d580310036008c01787fb1d3635bc26b96bd0dde1c14aa282909adf008c014892f01c6087430a439d822a3a141d5835d1d12045c16b802f0d2a3a2c1a4839c90ef3a7c08a8e8503da0eac1ae8e8900ca021c08c811705ae041c01787a70c8e1a54745822b06fe21dc13f86cd1d2a35bc390c721018935be0188023005224bc25b84bf0902464c74b4877820e21dc390c851036d1a561cb8298873b07b41d58065010e09d41bf8781073a35bc8a5872122790d7608a8e85010e046408b82d727f20d141ae83570f4e3a3c0f686951d26019c16c91f90c8e3a7c4198b8b09923a2c1bf90f3233f20f445291d2a1e72e2c7458023005224bc07280ef01c63a5c266919f1d291a569fc83571d1e045c08c835d0f4e05dc01886950c5a10c474f84db1e0d1a7634a869d0f4d2a7e237837523bd18ae442882685af0b2c0178a9f05ae09aa16fc92f150605a474d85470a9a18543158e9885af0b5c74f8a9f06520b7c7dac52923f10b7e54f82cb05b300bc13642d785ae2a7c165802f0e260b7c16c8e8f1d163ed4135826d24c21c141da82909f6b2a7c165802f04d60b5c16c8e8b0dca0b7c747871321e63a4c54f80c3017e02ec1658107005e0d141ab83591d0609b4336869f112606347da81611d2241f432f882900e63a1a879c2d7153e516474a94c71d3e0b7c8798e8ea98f00c401793490d361b7c19494c6a1e700a41698e8d28b23a5426a90f2a98f57043165471a69e038aa2cca9f08ce00bca3894591d3d51c616b94018e264aca9fcc02f04d50b5e54f82cb005e09ac54f82d71d3e0b647458b8b05be0ed47474603a80205a216bca9f0596041c017860309ba137c26c8e931d363a5416b8273068a4fe474185531506500683f8a88a7f300bc54f82cb05ae09cc08a811906ba0d5c7479401298d20ce194811506ae0e5a16bc60309ba3a4c26c8e9507a6137c74d8a9f0186041c018801b004600a43368419116a213c16b83752a824eec8fc811d1d090b5e301866d09b23a5426f8e9b09ba3a4c54f82cb020e00bc49782991d160b5c74783bf10660d149bbc9411d05180e1658023005200bc49780e326ee0a643018e8aa6ef00a41658023153e00c400d802f2a8214a413691f98d2658628c2c52923f143ce0119368953f3a241678e8d14830b6c828495b89b21b7c9bb48f983323a62479c61b097a236447c903b1d3a10dc74888d10c11234e71b861b097a03bc4698e8d12b63a7421b8e91225a234441188f30c11256e077807b09aa12f4077882d11b213c439f87470afe3a7a469ce370c3612f407788d31d2210dc74e807b230a40ea469ce3700c2186c2c184bd01de138c1f5803f225a234c2328a4122923a3c468873f0e96459474f946d1d152346037861b01de07cc0f781f51d063a14747808f022a0664896882d11b251c41ef84d526d23a34468842b11a7135401f861b097a290439f874b23d23a7a468c92f086205f4344818515b63a7a2adc06100de186c2c184bd01de24bc89e8905229223448969471030a4d4c04983df09aa559c2a384310ab60604342801b0a52572a2adc0610c3603bc497913d2ace45242a5912d1d0606140be4237890e2af474d82370472156c74f82351d160b6404484bf01de10dc2228e911c6e018429090d90aea3a0c9a981f321e644b2243c033086259fc31680cf096e136c74a8e9f1d36022c9fc8e89046a3a2c36684870882111421b8e991c6e3a449ac861b079e234c4ad4487846a) (ReplayFast.packedGroup 6 0x1ea2e5c4371d3911ae21d843308d50d6e0c0802f097e12f474f8e9b26920ca42e785cb023d0bee017892f05f60b8ca6d835a8cf3020471b835320fa20a4424910105ae0e7433c8e8d017a0bea33cc2d706b911ae9a9918e86bb0d7403b439da4c60d76002825a86a706047418031125e0d4c747839d017203040f981eb1d363a14040811b023a38dc1ae8e890cf210c423582bd1d2e4d3c74f843d0d623a7233cc1811d06041c2a3855f26a60592235c2fb1d1a0b5c018892f086219b415e82611d3e21bc3a588d923350d76177835c873b060474181071d4205821a9c1811d060b5c0838031004607c49f581610a8e10c433680811c6e4d4c21a843b08823a4474b8e9d06a600fc07782fb07023a3474487510d36405c3be8a2c870313cc4b042fb83023a0c03182d7020e00c41c082e705c60b941708e9f1d123a3c74581f101120bec89e80ef1d2e10ec21e8e9d0ce61e04880843f109238dc9a99246871b211c3c04381804600a4497919886f341f4000898c86bb0604741802f03e607ac74d8e850b9a046c34e826c86b73a7c34d826c848b060412242fba24a452c0b491e10f0106d642988a5247506060da81811d3e0bc474482f31d1e0bb474591c5036a060474f81151d0a0bcc74782ed1d160dfc1ae8107052b0a544334181836a060474682e505c20b8c7478e8b1d120bec433835b0cda0d243c0435b85f6219c0da81811d1a0b8c74482e51d1e0b84745835b1d260d244a3435b836a0604746811505ca3a3c08b80e1006210c48458f0685f7045474281b503023a341728e8f05c23a2c1bf835d020e0a5642781b6830306d40708119022e00c401781811d120a54749869d086205dc1374295820e045474281b503023a241778e8f05d23a2c1bf835d236e021c16b80811c6e01842648720830346dc1ae81b5022a3a1404382d7052a3a6c26581811c6e0d6c74983790ce60bea1bcd1b712223a2c175944d1d1d0d6e70786b31d2d06061ae8065022a3a1404382d7227a44ec41e9101125e0d6c749867b27fa25840098005068a107c88c8547030a06021adc35d022a3a1404382d7202e293c01f91771d390a5614a84bf118e132443b8e971d323a4c3368433087e10f47488e371d3a1d24932905510550a5603291b706ba06d408a8e85010e046408b82d7006220f488082951d1e224c1ae81151d0a021c16b81b501c200c41ad8e930cf651321adc571086219b441a4295a36e038406682eb052a3a2c74e822b15d24ff471b835b1d250d760da80e1019a04547428119022e0b5c0188023005202e406081ef03da3a6c747921101020bbc74f8e371d120d6cb508e9286b724bc35885711d3a1a3421841b5822a3a1408c81170062008c014892f06ba3a240da80e301ca0d6c74f83791d2a0e04749810306fa3a341c681ef1d3615c421889910d1a3a721c6c029004624bc0da80e3269e0d6c74f837d1d1a1d2c25f80e5073a3a3c1ae8e89022a3a14043838d07023a4c1bc8e9506b63a7c1ae8e89022a3a14043811705ae19b4339967f1d3a159c8458437087a111474c8e9b1d223a5c2ad8e3687030d6c74f8029004624bc0da80e306ba3a2416b80e501025a8471b437986b63a7c2628029004624bc0da80e301ca0e74747835d1d12019408a8e85010e045c16b810706f23a4c1c0817721160efc74d837503de443c9dd438186f23a4c1ad8e9f098a119c0148023125e06d407180e5073a3a3c1ae8e89022a3a1408c82d7020e00c4218866d08d65c4c74d437986b63a7c1ae8e890cf619e21adc029004624bc0da80e3073a3a3c1ae8e89022a046408b80310cfa1b2c74a86df06b6256c3d386e113b63a2c1a2817721ee219c460838086b706d436f873b0e7e24bc08a8117073a3a3c33e80290046038c0728e8505ae041c1ad8379077e0dd48538e8d0602220442793bb1d3615cc8c246df925e045408b8119073a3a3c33e86cb1d2a19b415e86791d251b2e36f86e306f21e9a33ec1b5073a3a3c08c8117022a00c4aea87390cda0af474986791d2a2c9458085c3254119e60148023125e06d407180e506ba3a2416b84c10102500c71b446b80ca021c0f78961018a0d1442883bf06ea4eea1c0c6c90c8e11bc31683d31d250de61ad944e836b0d747448ab910763a2c25b8065022a3a1404382d7036a3a4c26d84d509ba3a6c74a8e9f03de49d4366883f1046231454f41b586ba3a2455c883b1d1608ac25b8065022a3a1404382d7020e387c5ac8e9f09be136474d8e9503de0f4c062913d107e258c428913b118a19e433e93bb036a2a24237846b06f20e042a786cb23612d6611584b7022a3a1416b93fd0cf621bc48888bd03de369c74d83d309ae3a5255cc39d1d1e020471b80ed1ced20ee25b835d1d12045474282d7107607bc74d84df09b6020474f8e93291e38da41dc4b706ba3a2403281151d0a021c16b80c5107a44f441f8851220244ec462883b1d3e2ae426a8e930cf62d646d3c4b708312ae608a8e85010e0b5c25b835d1d1201940628851107e231441d8e9f227a44ec083802f1d2a369c14c837527762ae26d3ce95096e021c16b8065107e231489e91490d922a7a55cce9b09b63a4c33d82c0953f12dc23783d3079e3a4c7488439086a38dc47cc8f900f520ee25b8107005e137426f84d91d263a6c74a93bb07a62a7a1cec35d1d12))) (q (ReplayFast.packedGroup 6 0x7c441f88c505e23a7c0068e9b05b306d474281631d26173c4a78e9482bb05740b18e9303023a0c083802f010238dc16c866d083a22e483e826b068a06340b242fb831a01ea0aec2fb001a3a6c0da8e8502c63a4c0c08e8305ae00bc1bc815d010238dc2e78e95071a20621bcc89302c63a4c0c08e8305f6003474d8245036a3a1408e811b05ae041c017892f06f220e40f88e8f0d66072c2e283bf07820d6453891370f4e195c74346b38a8e058c74981811d0615349368e9886f3003474d81b51d0a022c36f42fb801a3a6c011802921663a5a122c023005224bc07280ef01c6134474b400d805e0bec744824505de00341a2826a801b0bec744824505de060474181f302c63a4c2a981b51d0a047408d82d7020e00bc541884b117a0de48a38089011600347458e95083e0e443368b8b04e61b941ac87a686f300bc359424585f63a240178e8f048a0de48db8e8d05c61ace359838d8cda09b21bcce8f02c63a4c08381811d060914541912505f63a240f9855300c60b5c8a391651d160ba431488f685f70bec1bc8e8d02c63a4c3918e9f0cf60e340c08e8303e6154c16b81070d6626048a3438d82c63a4c0c08e83020e0b841728e8b1d1e0d3c1c68a828e470de474681811d0607cc0b18e930aa60b5c08382e71ade18a48a3834f20a118a60da8e85005e02240458e8b0c523a521bcc37911251a3633d826286f346dc1bc46298dc6072c14c437983023a0c16b81f31145098e93b9677083d06d613181b485bf12ec9a7426384c63a7c16f8e8903023a0c0f582d7005224bc1738d6f06f2469c4518e3686f3098c74f81811d0607ac04381631d26018c16b84b709b2137c41f8e951d3622f41e98553082d06d60c08e8305be3a241a681b502c63a4c0118029125e1a343148e8c852b3a6c74c81b789be49b20dac2631d3e0b7c74481811d0607ac08382f305da3a3c745837f036a06da131c2df1d12060474181eb02c63a4c16b867b09921c8c14a8e8d236e098c1a783791d1d0a5639181631d260b7c74481811d0607ac08382e105ca3a2c747837f069e0a544a3472382c63a4c16f8e890cf606047418723069a1aca391c1811d060b7c744834d04c51b2e89a8e9484c7058c74984c903023a0c0f582d7010e018c41f88bd107a440416f8e890cf6098a359c1631d2606047418107004600a449780e501de038c74b84d1099a3a6c4a08e9485bf00bc16f86b3236e511474646b3835e0b7c36581811d061c8c17482ef1d163a3c1a586b28e470b7c16c46cb82c63a4c0c0802f09923a7c17886cb04e50b7e0d78181005e0b7c177826b0d970ca433cc529023d18a60c08e8303d6021c16b912f11250b7e0c081af2c4600bc16f91b70c510b7e0c081af2c4600bc16f86299d1a4584194836285bf0604741866d1d1e0b7c74e868b1d3e09140b18e93099207ac16b8087020e451c2a386790a9a3a642a98e9b005e1acc74586cb06ea0a445c5829b0e0a5af40b18e930992060474181eb010e018c16b892f223a1d2c30a86291d2d1b2e0c08e83010e07ac16b806324bd1ace0c08e83010e07ac16b8063233d19e60f58723106e3a5a16fce8f035e058c7498181004600a449786ab0cf20bc416f868d896e12eca3842df8302058c0d786ab0cf20bc46b78e8303d6021c749806305ae041c062907d048a2a0c74d84df05bd19e6b11971d0d3e1e8408f4353899e3a5a17dc181069a3a0a0b1c2fb03023a0c0b1835286f30b941758e8d1d1646dc488416382c60de417d834503023a0c031802f0d361a3c8b0968304d63a7c74e8e8d1d160bbc3a491b71d1e07c49c3835b910a5a1a0b1c2fb03023a0c44881631c6e12dc0118029125e03ec07182f31d3e10fc901416383023a0c0c68163017a01ea0b1c2fb03023a0c0b18e9709723a541ad835282c712dc08380c103023a0c411884102c6151c17d892f087610f474c8e9d0a963a6c2358e8d0cf2142430a4679905622144119113017a12dc1bc86791d121a6c8da467986f219b417d81811d06008c497834f10ca3a3c9a18e8a88d706047418023005224bc359437983023a0c08380310cf210c42a3868d1d2e10ec21f8e3726a60de406080bd02c6441c2354379806219e43468e97087e38dc2198e91007e10ec0c093530862151c741810706f23a6c0f9816320fa292a1bcc68d1d2e19e417d81811d06008c014892f06f23a34359d213020a3a3c8ce834f1d110de633c868d1d2e10fc71b843d1d3a06047418023005224bc8db837903e23a3c9a792110d623a7a346c0310cf210c40c08e83004600a427180ef0d1a3a6c2af80811c6e4d4c35980c103e207ac7478e8526d23a3436584371d2244b441688d90e4213bc2e7848a8e431cfc3a591fd1d3d1b8601f89650dbf173c74a46cb9c6e3a640778e9d00f61d4441589170fb21ad2359c0310cf210c43468e9b0abe06040408e3726a603bc2a38e83020e436c0b1468d81de060474181f3097a224c1bcc0310cf210c42a381811d060b5c083868d02c60de4891468d830223c233cc2fb068a0604741802f01c209cc1a9c34d1d110bee0c08e8300c60b5c08382fb096e136c26a84cf09ba3a6c74a8e971d3e07cc04580ef107e451c46c854b1d3210d42208e911d3a1d1c40242fb83020d4c83e8829010238dc33c8e8905f63a3433e9353086a4994748467da36e) (q (ReplayFast.packedGroup 6 0x3a4c89a88bd105a44ec04584df1d3612dc07785511d121a6403b80811c6e0034001803f007a3a4474390eb045a0f6c1a2835526ed15469b89050809f013c888454fa43e3a0a17ec29d05f90de625d91da86bb3a4c74482cf00ce03bc25b800d125e383c74f84d909be3a5474d808b07a60d74b3c883d120a44f433b9101104644ec74e84171e4615241a283791d310d76006892f03e63a0c04080b91c6e2a2445d88bd220220b403d835d030a1c821bdc2f51d3e136474a84df1d360f4c045822500ce03bc25b800d125e387c12b822d046a3a1c74582cd053a1e048f6883d227a50e43a8887922764cd420b84190d9e3c8c2a8854f0aa6206c741837b27e51e06070892f07ae496239bce8d0ea246dc26e84d51d3e3a54136822d046a3a1c9a68e8a87af07cc0fa9408846f0f2c74d84bd01de4e44743803d07ae137426a8e9f1d2a08dc74e874700ee25944168e9111b213c430d933c846f08dc89c43d7820224bc9f243cb925e136c1e582e302024f921e5c73709b63a341e584310a8e15c455e8e8326a619f4411884104de09b41a282ef02ce07c474743cb81de00cc1e583d707be3a4474a84b920d256d47458e9f0e9629a239bc4db086a157c74884312cfe110401f802d1d2a3a743148e8d0ea22592314c92f234513be9c28e8686e713bc4148895019a0664138834506e513be072862887ab03349c28e87106a208c45980cd270a3a1c41a882b110a039406780c709de1d8c3c08e8f1d1a0b448c683d489df03349c28e87106a20b446c882310e202f474b84bb1512105c74a83cb02023a1c06780cd1d1a13bc39b946d15c113be7468e8701ca033c39f84ef090612048be8ae0906b00f4402c0e500ed1e06178806d0a923a6c26f93648ec7003449785470a9a3a0c1ab81828e470b3c8db800d125e45248a5807b073a06149a98721868a05ea2e5d03b0b951a4627191b70d2101c6748803f09c6160c038872112ca3a5423286e1905a160c16791b72cfe10dc2a38e9111e63a6c2b88e830dca3a3c390910903d61b8474246e59d0607c445f46b38c8219a2353c03d05a646dcb5080771d12208c0368871125e0b4c99a96a11d162a44744446b9d164db474240bd817a3a348db8e9d0ec6134c4978457087a114c2248e371d263a64748819900f60f34353882310e222cc88981030d663a243728e8b012258e43bb846b1d06030455146e58206134c006892f21ee3bac1a28e8303061ddc2a3800f082d1ace497806d0d162a449c287371d163a1c36493348d4f46dc17982ed05e23a3c7458e89069243dc889882308ae38dc314c19900f511ae034806b088724a471b41b785e21a2c9f240bd9d3a02f43448e930d163a2422b8e370cda114c2248e991d2200fc1e6892f0332460c03c8e83104601ac459815d001e106205ec4d31d3a1d8c2bf40bb86ae110a05cc00d125e151c2a4919702f9004601091b71d1a03bc74b892f00e2091449c8e93017a02ec74188f10022154c74d91bd00da3a2433b834d28420982008c8f11d0600848db8e8d01de3a5c4978071048a24e474980bd017202ec0db8e9b237a01b474486770022477420c41b791e23a0c01091b71d1a03bc74b892f00e2091449c8e93017a06dc0c088a700da19dc74441b7917222f483e882d036e50d216cc021236e3a340778e97125e01c412289391d2602f407283c11d1e0b64744806d22a646f47838e9e85b319dca1096a4848b38dc8db8e8d01de3a5c05e800d125e0b9c17182e11d3e3a24745867310ca21bc45e82451d264ccc9bc9421079a151c0c28e9102fa111c9a942459c6e46dc74682e31d120b9c74f867305c23a2c432911310460b9474780ef1d2e091416b818500f200fc3f242d7801a24bc879817c848b3a0c8db8e8d05c63a241738e9f0ce60b8474588652226208c435907d05ca3a3c0c6924f036f000c03c4181925e03940778e97004246dc74691531d3e24e40718e93099a4ccc1e98e9482d321c4389892f05de060474586cd02d23a4c34791a51d0e4cd4746826d005608dc49c8e96830313140c09068836b1c141644181916619b434782c11d2505a6454894e82c722a4a0283d3098a22cca5f841882bb04148a9400f8126008474a8e9d0982453a006c1631d2606d4742800d098e130436f8e9a801b05a40078e9f0c52003474d8245036e057474481631d260604741806305ae008c01480812c6a38dc74688b705b222ec45e9101105a0e740ad807a85b3058c749800d1d3606dc0da8e8515121b7a007c169001a3a6c16c8e8d036e0604741815d1d12091416b81631d2619ec007905085b3058c749815d1d12003474d8169004600a404090b31c6e2cdc74b4169836e0574744800d1d3606d474281811d060b5c08385cf1d2a022c0b482d91d3e0bcc74781f123290b660b481b51d0a003474d85cf1d2a06dc0ae8e8902c63a4c0c08e8305ae19ec00793811d1e1b341758e8a82d303840db800d1d3606047418107017203bc8db8e971d1a11ac17382e102d23a7c745884311820b620dbc15d1d12003474d81631d2606dc07791b7048a3a5c74680e108d60b9c1708e9f1d1619ec3c086a705b106de0b18e9303023a0c2a68e990a8e0574744800d1d360b5c04081b71c6e5a8474f437986ba116471b415d82ba0ba4745808905ae0b8c74691b703023a0c03182ef1d1e) (ReplayFast.packedGroup 6 0xdec9f240b9859a0bf202ec011236e020471b868f234a0f2c7438e9b007a12f402e8e9f0e96042c2208e9880bb1a3c49784dd27c900460408e371d1a004474e80b901b63a5c02e8e8905c61a3c11b405d81b63a5c74680b900de01740408e37125e03bc74381b71d1621948898823044e08a474a809301c60b9c1728e9f1d1e12fc881422981de3a1c0db8e8b1d1a017443291131046089c06d8e97017201bc0088e9d010238dc49784670972440c74782e501c6289434286890dde3a7c3668a28844f036c74b8e8d010238dc25b910320a106de06d8e971d1a02e403780111d3a020471b892f235a089c32f84d50e7e3a4474a803f12c903be06d8e971d1a02e4037805d125e03bc411911304524ffc7458e9f09ba46b2077c0811c6e00f447740db9d1a02e400880bb887a3a7205cc0111d3a3a4c05d80bd1d3e02e474484491d220f3406d40b9802202ec05e8e9f017224bc03682e327ca4e748ce91ad27ee4c8c04780931d163a1474a86cd15620dfc82840db899225a41c2822b1d0e277c74540bb81723a4c02e892f1d2e02ec74a80db1d1602448d6919d1d1201ac74180811c6e3ca4520881881b73a4c02e80811c6e3a5c05d8e95226a22ec88080db10ca3a2206dce9300ba020471b8e9701763a5489a88b5118202e40088e9d125e06dc4a78e9e81773a5c05d80b9125e024c8ce8e891d26017406d8e9f01de299c74540ef8976020471b80ef05aa500a113c2e1109902ee05c892f012646747448e971d26004474e876501b63a7a05cce93044e017400880b901763a2206dc2dd048502ee07080db01aa24bc1e08e8f05b65a9443788bd01763a7c1218e97237a3c1a121c0811c6e03bcb5040bb810238dc05e84d90d963a5a05cc0b90fee28ec0088e9d0d163a7c05c830d0536017405d8e970486414205dc4b701c2036c06a892f237a133474d80bb1d29090e0408e3722a23c1a05cc01100ba12dc0708e9d010238dc90d83131d3e1dd474b80ef10222bb49fe8e8904863a1c01e926711de208c45991351d2a135c05c8e9a84871adc9c84227802201747498e9d010238dc1138e970486486c26c8e95226a22f441688ef007a3a1c15d9222848712dc74980811c6e01741138e9701de20445768e9f27fa3a241218e9509ae3a6c7b38e8b056a488a121c4b71d2601740408e37044e3a5c0778aed10223a7c9fe8e8900223a7423384e122a21dcc3b687f8844f004402e84b701c2036c06a8e9d125e02f43ba91bd099a3a7c1898e9b1d2a0a6c05d8e89044e3a1c4ef8e8b0d9a24b205dc3d3010238dc05c841f116a22e4890907d04860d141eb80bb2559090e8b0968307b902e62a980b8844f0f4c1c240b981723a0a0aec4e3091625941e788ef0e2a208c454846c8217186c91388ee80bb057474480111d3a24bc02e87650eea3a7c74b82dd0cf63a4c0378227235a0f04085422789b6135474d8e95011609f202ec15d1d12004474e805d24360c4c74f82e505c219ec749810b9d163a3c0088e9d010238dc21e8e97097e090a02ec15d1d1219b40088e9d010238dc030892f060a091474b80ef044e3a4c03784371d2200fc02e8e8b01120b54115827d1d36136c071808f005a024c74284311d2a15c425c83cf02163a0a13ec4371d22110474c80811c6e23442ad405d80223a7421b806f0102003449782b1235a01742108427090e41e2113c01102ba3a241228e9709760a6c0408e37044e3a1c1588e8b07823a3c121d2292205089e113803d11de090c431882a848b3a7405e8e9f0cf6453a0aec66d00223a74171939120d2057474b87750626060638782c682bb19b40088e9d20d23a2c497815d1d3e0b8c9f282451d26020471b8f671d361b0c13e415d8eca486c51d87050e6500460408e37125e0084008866d03023a24036862927223a1c1228e930ce23a7c0ae8376848b0b8c0408e37046e0d4a0c0c011004224bc33986771d3e3a4c17391c080f301b403583c106bd004603c83c1010238dc0368e8900d600447418e8f05b64fb203cc5511d3e008435580811c6e24bc16c80791d121a8c16e8181235a038c745824505ca21947479113104601ec0c282d71d064d4c0f8834f118e0e0203cc2d90aa23a7c01086ab010238dc006892f233a12dc2148e932e3a1b3c74b84cd09a2115474a8e9b07a64ccc45e882d0e4243ac743803d0cea01e4008818502f51c860408e3701160f5c40a80bb00211b3e0408e370042003407786751d0e43ac11687cd07b63a441bc803f094322f441688ee85b300840408e37125e1284744862905c64e4474382d90cea3a4c49c82371d2d0b660408e37001a24bc00882d9030a5b7c0be81990f9e3a642ae8699a1b209b233ac0811c6e00f49358e95099a0dde1bb8e968943154474f8021010238dc49782dd030246b40718e8b048a0b944328e8f2226208c2508e930992500a250c0811c6e01ec03b8185007e0b5c748843526a5060616e8021010238dc49780e1096e0604a018e931272136c26a8e971d363a543a384a10cea07bc0fa822b1d0a3a3c745839126c2089c7434181810238dc006892f0022060416c88bb030a44048fd817a8aa300840408e37125e05741738e9701c603bc25b84dd09b2137c7498e951d3644d4045913b0d3249ac01e8e87272215447444699925e00840ae8e97010238dc26c8e9509ba)))) (q (q (ReplayFast.packedGroup 6 0x10ac05e8e8f001601d474b800f01b63a4c03780811c6e004401b8e89236e24bc0778e8303d607cc7428e9b011e157c9088e9926a63a7c358807b1d3a10dc03840ef8a8e01d474b800f01b63a4c01b8e89002246dc0408e370ace15c474c8e9b0332186c46987231d2a235427685cb26b102f600580db1d2607c40fa854e801701d474b800f01b63a4c0378011006e3a2416780811c6e46dc49780ef1d1602f4748803f0176405c411808b0016444c74a825b09aa4d0c1a48e8e817b03bc7458091001e036c749806f002200dc74482cf010238dc8db8061125e02f489e808b1d2a135407182ed1d3e042c33684f28217036c74980371d1210dc51186731d3903be0078011006e3a2416780811c6e46dc0308089227a02f60408e37002200dc74480751d2e452405d8e9101b63a4c21a8722817700fc4774075801e036c749806f002200dc74482cf010238dc8db8061125e133c03a80bd0042038c1768e8b011202ec89e9149021502ee03a80db1d2601bc267892f017a008407182f31d1e0bb474580371d1207d40f680bb1d363a1487b910510e501d674f80db1d26004401b8e89010238dc8db843d08761c8c74e8883104d003e06d8e9300de004401b8e89059e020471b91b7125e12dc07781b70dca4d4c74793431d1607bc74b800f1d3e10cc748803f00ea10f44118e9d222619cc43241ef83de3a6c00880371d120b3c8db80811c6e03bc0db86e51d1e036c749806f097e12e474f8e9501264842007c1ef1d36004401b8e89059e46dc0408e3701de06dc3728e8f01b63a4c037800f242107be00880371d120b3c8db80811c6e03bc0db86e51d1e036c749806f125e12f426584c31d2e3a7c74a82f3224d06de06d8e93036e3a6c25e93c6836f036c749855f278e020471b80c101b63a4c00880371d1212e474a86912cfd03be06d8e9300de020471b8011006e3a24006892f01de05ec0be83450ae23a6c25e84cb09863a5c74f8e95224e0bb474590f72226208c085d2650fc903be06d8e9300de020471b8011006e3a248db800d125e061485b81830ae23a6c25e84cb09863a5c74f8e95001e449c03d91d105da48a206dc00d125e036c06080ef0216151c0be90b70305036e01b8e8901b63a5c0b18011059e020471b91b72805056e1a2800d125e06140ad92f882d3068c0be41638cf6058a085c0ef00d605a4260810b1d2905a606d8e97002200dc74482cf236e098c34681638cee02f474f410b81b63a5c497912701b63a5c00880371d120b3c0408e37236e5a8474f80bd05da19dc745886510de444c45e88230836001c93140ef802200dc74480810885036e2098011006e3a2416780811c6e46dc4978b3706ba12ec74f94030cda19dc74e80db1d16024417680e300d63a0c077897700c2241489e9017116e208c8a5800500f6057c12d40ef83e2042c74740db806e3a240408e3700220b3c25d91b7280619dc74e866d166e3a7c209835d001a036c74782f301de042c741922b011e024c7428e9503de0f4c74d90852baa1c8c36488c308dd042e0f581f31d0a3a6c8fe87610eb617143fc40ef806e3a2411580890976020471b8011059e46dc030800d125e241489e88b71046452c2a3807b04b606140af80ee81b700dc744822b011212ec0408e3700220b3c8db8061001a24bc06d8905227a22dc411914b0a8e01ec12d8185069e03be0be8e8281b712ec0408e37002200dc74482cf236e003449781f11d0602ec12d886f2226208c931807b000e06140be8547247102ee01b83491d11017604080ef1c6d00de02e82f11d3e004405d8e9705d23a2c16580d3236e020471b80db1d0e020471b803701df45e44774037845a01b40408e37001a00dc01f803507ee3a4205dc05d00220ba4745808905de3a3c1788e9f059646dc0408e3701761d2474e843d08923a4c74884c9007e01dc80b882303ea07b40b18e9b0dbe3a1205dc2cb05e23a7c1748e8b05de3a3c07791b70176042c43f9686821702248db80811c6e018443888a9120a07d40f683af1d363a1413f85cf0026255474a40bb85e23a7c1748e8b010238dc8db84c91d2610cc05d40ef810238dc8db86c90d9a3a545818e91007e01dc411882b11662214b4387490e321c5474e843d23b63a4a06dc03d053a21d205dce9124ca0d6c415405d80da24bc02e8e97224e3a5405d80db1d2502ee02e8e9700da24bc26780e3004202ea06dc05d1d2e01b400880811c6e24bc06d8e9b09a22a440718e8b004202f474f86cd0d4e3a1c9c293f71451036e260808b00ba3a5c0368011236e020471b80db1d3a02f474f82d301de205480b866d007a13ba077c0811c6e003449783d703ea07cc7478e8302d205ec411908281b700448db80811c6e24bc01080e309a63a7c3158af480bb01b400891b705ea020471b8061125e017474e80210ea2038c25b80db0e6e3a4c4438e9f06f6137c26c82731d363a541a283d7011603bc741835712ae3a3a077c5530c062a2400184a081b73a7406d84291d25036e33680811c6e00443a891b7110e3a7c26c872f1d2a44d445d88852d760c0c745829b213d0176008805d1d26036c336868b1d3e03bc0408e3711de00fc01e8e910cbe3a1a077c74b0976020471b91b7104620b445988d9053d036e02e8e9300220bd40408e37125e4e14743803d11de20ac4428fab04da) (q (ReplayFast.packedGroup 6 0x1c3c33440e58f361e7495440dba8d659ca061ca5515310306380828f14aa487205fc3a11a6502f695795991d96553a05dc2090c2902e600d81352ab9020638282890dd901ee23c922080eb09340a5834080e702bc06680f921360a4a038d7070bce178c6f740618fea1fcc25584b300bb03e4057403d8f461e6c1b0403786be5214a7587cf03fd004e72881910332392a008c2f326cd003e07b8053016644fc2fe92a1062500360068fbd05463e3a006c2a505423e2a005c2e321d608b49c8831329f6016c867825480130f3c9a340078e2200162f784b480071ccc39d84d90dd90006000800502023a341688e8f059a3a2c1698e9f059e3a2406180bf000e3a0c0408e3700063a4c00488232546151c3b185530529002600280811c6e001c74180e505f5000e00082d11d1e0b3474582d31d3e0b3c74480c3017e001c741800501ca033c06380811c6e003434d904d06a20d641f1818d0a8e41b495188228003001c741800501ca020471b800101824d3c8f180031d26020471b84bd097e3a6c74f869b0795000e16f80048003001c74180811c6e063400180091056221441188b310e2001c74181eb1d0a00040058e89001e3a34002934f00260d441ac80371d260044743803d1d1608d41c8932f036a2e2a01ec00501ca4cd405c86c90e7e1d2c99c8e9e802300149a780cd0192031c006822d00223a441c68378806f00149a780071d0607cc74d81eb1d0a020471b83cb0b9a1a72009c0050006001c74181eb1d0a00040058e89001e3a3407280811c6e00340098e8b25e243b47434013842e4db2001c00100163a2401b80071d06001407280811c6e018488c8003007a12bc7438345002500de044808b010e3a2c74a8e85046a0e449978b8b0e0a172489b400b810238dc0038e83031a00040048823222621040038e83000a003410b8eeb23e211aa004c00501ca020436d4001800a166400280e5010238dc03080071d063a3c0f88009227a452c482882300023a241a7839c800300040408e37001600f47438013845a0014066826a8017001c7418e8f03e2020471b8061000a039489880099d1e001c74180050192020471b800d0112022c0048e8b1d2a002c743822f28ae3a440098823108206349274013800a020471b80bb269d002e74780811c6e001c741818d010238dc00480071d0607c400280e506960172000ce8f00163a2400980371d2200340448e8b046a022c74a80050192515c74380871d0a00240008345000e3a0c0f880e5010238dc02e935300e2208c42084351d262a0c2e78e9a80e3020471b8805000901760b0910700e500de0098009000e3a0c0f88005269e0d140038e83010238dc01b8841031a058201bc0811c6e208c05d4013800e3a0c0f880811c6e0d14007912f1d19004611683da8017001c12b835e800f0014080800b000e3a4c2b88e9b0ace3a640408e371d1a0044744800501ca1c8c46a80131d2e12f430d84ed09e2172c81d93590e963a4474e8e951d3e02ec34486e08027040c00240079d1a004474482cf0016151c00388231166444c01b816304ba004c20d40378016151c003882311663a340088e89059e0014889800d125e3a5c25d84170026096c1a28afa800f020471b800501ca00344978007210605ea003c0811c6e3a340088e890016151c00280e5068a001c74d856311f1001e16780811c6e0014263934f11de0e74003923910dd0046746800b0a8e001407280c7010238dc030800d125e00440bd87cf06ae0d5474782d100e23a4c01b882320da418474d84c707ae4d3c45b800111dd00de0388e93010238dc746892f001a00440bd83571d1e0b440058547000a039403088b300ba3a7401b83731d3245cc74d84c707ae51da01bc92f001a05ec00587cf0a8e020471b866d006e490c8b98e9a80bb24bc006817b06aa002c3e7854700ba19b434380370f4e15ac74d405d8d56020471b892f001a05ec1ab8e8f05a2001407280cd00c24e14743805d1d3245cc74d84c707ae43d49b98e8b1d2a1fec8be8e9e80bb020471b803d000a0f5474f805d269d01c60408e371d1a24bc006801102f60d5c747835500161f3c1a2800501ca033406385670ada15c474c869d1d3606641eb906d10460dcc44f8e9d20a63e6a008c00b000a03340b980111d2615b42ba827a8023002c0b98185000a039406680811c6e004441180731f263a1a008c8b3001605cc2a380111d36001406680370cda09c201bc4c711661072008c00b0a8e0014066856b0ae643649a7827309764942007c1010009002e006892f02fa086c002c0811c6e0034497801101b63a4c03a8e970016001426d84dd1d363a7c0f98e83001e00dc0b48e990c362b6a01bc00b01b63a4c00284db1d3607cc741842f01dd003e00580db1d26001426d8e9b03e63a0c0408e37001a24bc0c2819902fa159c74c4005801601d474b80db1d2601bc01b8e890022020471b892f000a3a0c0f881eb03e63a3c7428e9b2686023c9088e8b1d3e1d2c007815b12b9003e06d8e93006e3a2400580051d0607c4747892f00de4d0c745807b1046444c775400580e201d474b800f01b63a4c0378011006e3a2416780811c6e0034497818302fa0d140c2807b1046444c87b825b04c23a2c002866d012259fc8f280e31d2a3a44176815d1d3d01ee0408e370cfa0042038c0db1d26) (ReplayFast.packedGroup 6 0x1b401a826d04d614a468549479f6a56d24a0c6bb28bd054e26c81529067024cb4190690f9a56dca038b8b106619e60e586788dab024436a438f84020e3c4e746d1891a12143684939869a3d4a245cbad189631246228c4f18820e8c245492f838e184c97e492d873e2f22494c5210af524962f48b80922f3adc2f385e5183124461d48ce8920b146c294814e91f312fc61248f7a05a1d247ef48f398de31dc2c88c6a807f481c01f96e8898313048d78a8891e30a2452e48ed8f3e1e8c35048d389624434255468d8d1a20a42da8481052a5262468d0df0f424aea463c329238523162da92ee9187100441348c19bee1bd46e348bf8c6a24fa45dc6410f4d22e620084ae894b129416448b78c1e2ab20c7ce4d031e3b8a41bc42b106d229e37986f51a8d1d163a28ef70e863bea449c7cf1125228e3989260913f4fbc58a4895887a2712449c57d05df08a4177873490e3034cadb8870836707440d948718f9e43fc55b4125824a21c45b04125824a049c69748918a324c0a443c8872dc6049c0928d54910f2e5459c812d16d922062f085e9185d21fe38d834e90f31eac3d68c5890ef37143798dc690eb1e8c1948b1490e738542c98dfa90e321c46018129166121c6096812516f121be0138e7c84e740f413982f114b921ae22384331d01219e9dc833890cb18948608b1e90c7026cb0348538f3e1e9411d485193a20e7c1d38c0c909f0db46304849924a21245f2484dad161762424c925074634ca0a0c3ad218504ce099814100691a362f6868c8d13040c34445cb8f72172a1bbc7cb06ed211e26388a690831eeca6b42f988ea5c22074c0e905f11e5e37996b08f1f00bc3cb41ed8bce1e3a0d9c1ed036513062608e588d6716d4359438590160e1216bc7cb05ad20f626d933e82d307e40b4483b833a421a41cc30d2cdd20de2d096b88a93152457e483580da2a42415c59d259520a62f69298904f1c0490e4823810a5a2240dc5192d69129607c84a490331eccb1b481580d2590a3ccc7ab0f31204619495c6900b1bcca7e44958bc612523f2c5e727810b7616e937a8f2f006cae6478f874e4a523c0c5ef2b9d1dd62f0929e8ee717bcaa9476da84657aa3b1c80b22d91d8607a926e8ebf03d4a1f475b80ae431a39bc14d02a20164976400f8572003a079c057006a05349a583fd01e51cd63ce94748e5713ec383872b085252e2391c5f50e1a13f435444c5900e1312138c2ef04e11c862ef933b28a504f62fd813d0e3316d4964452f8a221e84855852e8e171784b97463b8c025902206c70d0816588454b87a10c8a5a9c20694ac87df18ec1f746ef875a49fa372c03d0cd11b8613693910c8a199236fc4330d451b6e40583110e0e1b0cb6d46cf8bfe4252365c601075a451235cc46523ca118a115c1fd04551ace0a084070a810d3e37c834e8d1f18fca05869f05e21a3a358c267047d1a9e3d592a48d370fd429e469991da1f6a348c5af2c291a3e26f8738853f1eac14f468da5da2c0c94c468b87521bec4a1468989a600422a7c54f26051a1e35f95188d0b1ae4851467d8de64d5a33ac12d2cb119263248e1b0e3e3872324c7170e363862315c71b174d18a62f7870d08ea0fec25946038f9615f22e6d667027e433a2e5c6371525171630981bc855f0ea404b85e9209e0aba2ccc117065d15ce28385c08ae31bf4b7c456b8c82158e20092d48abf1bb4373855b85da1cea2aad3db0ea50a961528abb1d49154693994688a9f417c319453b8c7e53e2279c319073e0ce2277c1c32a1113861b1836505de1a6226ac7070cc91316aca833c89870c74a9844b7876a0c9495c44af8e021aca250c3ad19e90b4e0b990e505a656dcb05449f863624fa245c71b0bbe1eac49393b512d611ba243c521256111be30d8dbc88db5824918446b80f61e84b3644558f5a177c2c9812908aa1eb42ef8129245911563cb92a4888700f4350443b8c9e47ca21bc7690ebe1fe2217c7a306520c9c52a8a9680e7190403d870d0d6648541178053056e01ca20fc68b2cd1106e1d483a319e90f763d589c28013131400443db9ce6122473843d79d563d5a152c09515763c841528f2c87ab0074017814e879f03d405a43cb8d8651aa0d0c3b503420d7a1d7c27902b50e76089948c871b1b4c9d78382870b1c2cb2940b1a492093c077405180a202c20dac7f7036a4b8c1a043818a52149c82d437bab721e9a1bbc5ab23550dce3818e7486bb00cc148829705da1cd21adc6710aa90d56924866686a71c1414482c6869f139c3a9430390161c2c186878285fb1ca490242fb8cce1e8c1a042df8c7e1aec68b42dbacfa48c216cc78f0bce4a9216bc649085a1a7a169c057009a06b2167c5e90df2250a166c31d21a90ad6215940a853f179c09392a4852b00c400f814c849b510c12685950b2e377a13ecba12dc9098604984d726c500360068ed11d860a74766425d8fe60f22126d443049a380212dc4fd20c90936a2185931bcd09161228ee703263952122c189031a393a121c243205e1d247f042438e8e1d2c7f44237846e2e945ca8585173d08de11b8b97171908de2c8849e8457420430a42298f3a1e941b14227a96a18dca7941ef81ba09b20dbc2d5122106d61fe84110a7656ba0b1c3a90dfa4a420aec3a90dfa025c2f4948682b71bccaa3410b880a15043d092d481df))) (q (ReplayFast.packedGroup 6 0x26005822d009a01a487d800903a206741608051067e4b4c08b831d04d64e6cb3380dd05e20b5c0c142c1833a08b4026806928f209b40b580d324920b020e8c1a700120744a3c822d2bb2002c177d61b0583433cb4241d18012002c116804d00d2014417782c103a209ac06981a7067e0bfeb8e84252b710b06116800b00120144876835105810bbe116800b001201441788f93063a0b060d3833e83a31f340e8416182661502004c4f1001208b435d826d28f2116422281610c2e038406e88930c29058687d86bb09e21b0c362800908b2111422b800b28fa05820e8c31d06c5058611695b52bb2185c1369479288a4224177853d02c20744160861b0ff63dda004c04d222a1aec11681a72b6a5764a22845700123d3479c82ff1ea9002611686bb2b6a41a4a3c804d034e0d14a228459088a115c00580091e7e3cf47a08ee11e5a3cec7a38fdb008a0f3429683f1116222ac45788a5116623543fd91d306f23d0c78c84150e3613aa004c6bb045a069cada844508ae00247ae82ff1ec5002622c86bb28f208b40d395b520d201341a2845700160f5c7b88f6b1eb23cc477383cd0a5a01141f888b11156229445487fb23a63db478d84150012173c7b2441589061d7c2e7804087af069c22c86bb28f2013411695b520d20d1400584bb01e20bfc7778f771eb63cdc02283cd0a5a0fc445888af114a23548e984ed1e3e120c247875f1d690bfe078822d04da0b2ca3c874b082a235c44282ff05362632160c7fb1ee10aee821966485431e9c07ec52901f907467b98f6d1e860aec7bd41619e9a3ce47a782bb1ea903f629380348187164464f40518c7e5a12020ceab07ae3ab42478f64801743ec228800b00420134116806909e20144a3c95d907ee2954adb81a700820d8a028c401097211440288069045a002c010807f09e21f34026843928be0fdcadb85cd04aa198434989c306c6004439783c1058a524c80640998b0e16446514051887208b4228806904d60bc400580210cb2100452a869f09e201fc116804d008204c4097825500a20262020d623045a01a402684010cc21964020875f0132270ca22906905890266330968321d60b12020d169219e43b4061400b889601340b0800b222a3dba005c4bf05e23e4c116804d00d20fdc330800b01222712005c22d097e56d4336800b01fa10e40d38161083a12ec264808f011a13c47768f691e8a3cd478e8eb3058203c402082a103a2026445a44f1809a4452264c661097e0bc47c9822d009a01a443a83f705e2253a25fc00b01fa0584227844b009a08b4034877d097e25a4834826d01a6033488897190cb2101452e8a552b5605ac7ba8f691e8a3df479a86cd0e96387470485871bed12fe00581a7045a5a0cb40947908725c74026833f04aa198420082c50973085492d42bb8e962c3207ec22d01fa12e4b41826b01c20f6415d44b987b208b44b4906904da038415dc40114ba120207ec3d9009a01a41168f8901260bc47c995b7128d002e0d3822d009a01a407e90eb05c6002c15d83f7139e01342278161097243ac0d3886d080a10041fb80fd00164e444b486932e320ae421c8069043e0f0488a82291d663da4ae5860309125cdc56444b9a22a3dd220ec04d222a3d8220ac4bf0e9613c20b0c1a7089e10e4225822d00d205640b0968321d609acb4090ed28f2411417881850c0610548098f0520423f647e08ff1021212fc07881f1069629b220ac77d0cda018c25c84bb09921db42a6841d227620cc77a8ef9082a3c02419d6e7200a3f3c3a58ca88edb3c4c9f88ffe899312ec4259125117a1db42a6841c89733c348158ffb20661534b7384c914e905860d3844f0872112c026822d00d20d140b08f0d2056404c0c5854d2dda212c1fb8661080222f4544902301263e2443a8833128e517c52e949104d905861a2844f087208b4026806909725114834826d2bb256d406980cd01c244440c283f70802297452a8481020e05848108fd91f823fc425f80f102cb07c45364161908e05940b0854d03e23ffa423c4bb00c6212c89288bd0eda15345448fc31fba10547fa476d80c63f947e28fff082b03c420a44b9889e01a43368269097212ec3b6884b117a2594423841d0a9a40d407d82608edb25a43498345034e113c026822d00d21db487d818511b25bb42a689c31f0d23664e18ef08edb445c0c290fa897325a434982690cda0d140d3844f08720134116806920323c1407d818b07ee19844c889c31f06273c0f591171096236445e900b09721bb40849019031601a43b6854b1301273e04989c590ea253a3b6c1092032062c03486ed20161db44c0d01d09be27140fe918b130203ac76949c5a0e25abc769873f1cc91db60c5876c93870fdc0478a55023a572a4c8c40107ee062c3e681590122054c43a8a552b96402c1b1811d097248447c18f79203a152c3b6c61b0ed926368679168930325947e08ff1201612e45364965897625924b4c43928bd259620e82c10a9a409229bc19d021a44a40be40c3a2d208b4034853704ba069c96990cf067e16f4a3c8323018514de026853691871b1446148a38c82228c2af4963a8d2299433444a9895249ba4b0c3a3073e2fb24aec5e10bd22eea131c67704c5256e0c681891c99064e77181931ca5255e144918692ab161cac648819102305c2f18dd0929f) (q (ReplayFast.packedGroup 6 0x28cc03686ab043e286c0378a150b161ed43ed894b11ba0acc2a4805f286d0ace035806907e101be10f861b141e286c519806d0d5601bc03585910bbe1a4c15986cf28f90aceb2d88ae81b3144c353406d9466009406c80c9115208544dc806d06260a96127870f279101b63d4802505ea01bc034830d14e61c1c4f88a0b27921bf412082ae804b22ac0128a3300da0aec50d84e301ae0324037806b00d20acc4c28597054a118400983eb044604840a48a0f0bbe2192152c06d143628cc01282bb0566035c0648447054a152c11142a5804a01b450d8a3305760acc4c282a50b810ace27182150b6226e44ea8a0f0b220acc22385ab142a144c59087a911fa23fc96187a3063e2814a5886f10cc50ace037806b00d211840d683eb02420aca15dca1b09c61aac229844907a2127c4c282150576275450785911631127e50d80d7019206142cb87db0446254c2a589032bfa283a036c21f130a0094519806d08a601ac03480130432212c449406d843e26140368a15054b596c246406d843e26142c78507145601bc03482a512962374318846107d608644dc84c9080a283a012c06f00d228cc455806d101a0094231845f0ff6160c2d785a307d628ac5078a15054a252c46e84c9043226e2152d29b093e2882012c06d115617ac2cf880d01b20324037806b00d2005c01287f9283e197432d870113e202cc149923108ba0a942dd85a32831167e38689d8893f087cb2588a487a31ebca0888ae80db01a403783d108c61aac22e8a1b115628cc0358405141e16442ef859f00be51f4036849e8b3f286c51983d100de01a422e84630d56101450785df07d626142cf8a1510862084b1e459f9436283c2ef85910d564d44aee849f8bfe22bc84a43d1915628cc1e885ab2cb62292246c36f13fd0f461e88a15091a10142e0448d87a211341f58583143608542da89d5141e210c46e88fd0802282c7208a2b07df18049ad43d18b0622ac519806f00d2117c2cf85b50b56017e10a86ab14361ea402f8977141e28544dc89d50f6a144c3ed894b12a623744819313108604840228123219e4b4c4ff8a050c4a52c424f848d07a20fbc3a3459f80d201bc22f86ab0b0622ac519859f0b3a261450a963d12a6240c50d854b1a2a26e22cfc583115628cc2e0965b0b3e2a341b789988b3f28cc034806f08be1aac455965b115e286c2ef88ad0a2242542ff859f0046005c19f814f0be24abc04d92fc915f1edc4ff48ad9436177c35593a7115a252c2ff88dd0b3e434a456c5df2ad24e9a455c9f914660dc44c288a9843e1a4a452c9ff06de2612449c023002e086410f814e8c37168430d92dc8ea31d441a0488582924a5c3d296a68b3f01bc03590ac80db01b403587350b3d21be38286e88d531c34354483390660d02425c21f101a01bc0348023002e2d6c2f98405029a1fe495e84610f4a197419e48478b72432a421cae324b920ce3d294608ff7141c973476d8bda4b5a3a8c7a50a851d1e35d8a208da340147cf86771fe51a96379893c8d3f02b438882c88d27009c037806b007616ac4d2947c8993179c264461b828621ba2d8c5b5028655222cfc06f00d616acb0f454d863e56022a5c1492bc25a9a2a4ca151372283c2f397288a7316a42dc803a8a5b16c42cf803a89e30d2c1a48f2a89db24e47ce44eb8de61c543a944c98b0e497225fc51b25b50e6e3d280fd051e0e6a25dc0591a4d12e65eb83a719a1115e1d083a317b110763d987b718e110563d1879f0f4a1a946ca971c87af16d415dd0bb0f461e7c3d28143219e42f42a095490576034c9cd827b0fba06b422884390d490aee85d87a507ae0aea1f8c5b503590fb666a83a917dd0aee359966707ea0aea1ebc32121750de6386840b0bf250a217fc11d2ab90bbe36284050b661f7c3f987f525e50b2e36093e283e71c540f8c6d10ea507ae3cd879d0b664aa2085c5b50215059eacf85390eb50566322822d0cc9045e90882610dcd04263a387511fcd03c6047949e80c7025c00040438536010a028c08501163af2004c1a70011002e3e7857d1d021e9411b4009845a0144ada906928f2013413680cd222229740c282cb01c203741a295d9288a00240ac800b04ae433c10a932304aa08a41778be904ba422422c821f0a821aac22b84450d8a0b14449809524b6185424184ab08ce03c458682ff06f206bc0f5806319761c7c70240f187ae045c0789031202a40240f9854920fe473a078c1671f923fac78b9003203e0224078810903e2153425d912282cf152c30d8ca2822f05641f6874b1f9a045c0b3884b117a0fc430d8db71bf90fc67e98acb1fad0fb61f88ff92022401c78593f107da22b442143f183e6152c0b38843115a1fec77e8fed07da3fba1ebc37907ae1d2c7fb87fb20510f5e7e587fb1fc50de68168fe720023c547e3903701e2042425e816485ff2c3442882ff0c9235b46fd8c3b025a3c5217fc7b10fb6252c4a88857123a243c65d82ff0fd607542e58c3485ff52d46f98c350fca359a16bc089010a022c76442c18b5e17cc2a2424da086150a11bd4bd2c4d07461268236822f15342a58fd680a31aec028406380c61534586854b1fae40443a5901e80c7018c0e8855320523e1481b81171fc507468078f8120363f5408bc08711f10146005822d009a01a4028833f063a09ac06982f105fd) (ReplayFast.packedGroup 6 0x6962b186430f361e84355840109fe265c01081a508ca00244e18814834b158c355899725161c1c0108af50b56158c322864309fe4a2c200816b034a00d45398053166f59fc2564b31821a053402b8b0c83a755c40e94b21a4d20b1258fd231219e04e42964b1989c6390258ac6ab2c42008433187a10c8a058257ac7a315e92c4e2b88d68961b0084355866b0cca10444594b0182420f72541c36104da56d41848a8295fb1c1c0ac95b52ca2095257dd6ab0cc62dac57ac79b15c12bb629686430985173612585cc95d300843558ae3aca20c0c3448be895c30d941b181592bb12b6eaec95b527222a0a565c0210d56588420583790cc62af632281328a0b576c0ac90d489ef141427b80e29577280c024846495732ae46f0858f171d2ae62ca858717312ade004846095630e9c09686a6927f18042ef955486b718041ad48eb8a2618042ef87b30f520c6430f88fd11fe24fc475866f27191cde39b92dc955b164464d4aa383fe0d7a54fc4d30a1603c2549c80b07920d7c184837c83430c941da880b00421aaca1781a10792569c1af83090622083c0d187771436118c26d84dd2cfe1de43fb85d29523317c1b88b4a951b26d426b8a709513447c1af45c58a421712541c80b04ba1dea520ca41074a0e7c6204a759626083c2a44a718a3617b4536c84d021e1762534c3110f05299e40580210d561524b6c80e294ab08440714a4f8bbe17946464a4b94820dc41d28b3a948331541d08c3c947707e40be40a9819602a2519c6ff0e4a1de2516c5970b162d1a515c3bd0776286a514c51b0f4d289624688d48a8b101c232804b0a892886004845e943713ec28580e2942b593c4b54a0f8bbe18043d48a8e9417068c1b240998132325c2c58c9882df05bc1af4a059142117a4ffc5270a521204a5485d68a1b141c286885588c6215488849f9804a0d8a221c14b088527c630a82030bb1143640481010a1a47547d449df8fee1fd43bd49db8eb6150a4e9c69306c127460b9852106ed10ee19283b50876524a4e7c205004927166b083711745087610e8010855f1bf41574443827200d214fc513053d0b963e682e505ce110a4e1c3292c4926e62ef8601277a23749df47418c021ea43a049b18df253221adc7d50fb204b4289931311b6411c473835b1cf11d069df8741124d26963e686a12c2e10a439c474d8bc61f543ec87a90e99204640895de90cf56ac532474d8c024efca5887418e9a1d04a9645318a2604b4433853093330e74a7c4991821e053a030c47700c1263638b834e930b139c88d49818ff622ba4bbc1fb21de088a2a7c5190be6153a448c59b1121153e9e1859b0a9d25a6305892892cb191c9a0494f8e5e1cc407144858f4a4c0a020d6a90e6d008e020818d00463924242848f1c8d251e73f818d1ee924ee1ea8340822f088407140f781ee02d200bc017022d0e6e00b839a82cf005c0b3424d802e093236ac0170da903c600b80f08017005c00542a1802e0a8207ec01701f908de00b823682c3005c0b0475b802e1d6a099c017026521c600b8870913f005c44f4875802e21d2169c01705a51a2600b86888b9b005c2e6440d802e1032079c01701e5030600b80c086ab005c1aa442f802e10ba1c0c017070102c600b80b084c3005c130439d802e0e72325c0170c9524e600b9582836b005c0da437b802e0dea17ec01705f9241e00b912691f3005ca2b4011802e004246cc0172ad5235e00b970491ab005cae548b5802e5c0a459c017249122c600b89d2915f005caa648ad802e58fa455c0172abd22a600b9666914b005cb084893802e5832109c0170425219600b95be9097005cb004843802e570a261c01709851fee00b92168fc7005cadc4747802e56ca367c0172b5d1a4e00b95b68c9f005c8c94625802e5502311c0172a89186e00b924a8b73005c52a4307802e0c1a2d8c0172165152600b90a68a73005c839452d802e416a262c01720b9038e00b80e2893f005c8254035802e00d2246c0172085112600b9044887707fc1b143f18a26161c96143db8e224baa1c8c595053d027e00b966d03964ac423c86ff072210ec37592110a0a027ca1943d18512540c04040b7816e280c02984ae85770cb40b6867883cb07941c8966c8567137c8e341e58e0611e403d86eb0c8e47f206bd2b12d7e1e84064c5ef08f201ec92085d680f3005c07e954b006901b600b864e80d724ec1a74069802e0514ade405f9012525a01dc2672b1d009e086817c804b4f140be402387b6391200bc0250046005c01385b90989009e00b8025043e017a00bc025100e005c01385390fc5005e01286230bfe008c00b8343098a0cf483d85bf0b661e94907809b03ca1752011c023004a201c4de8a14804701b4012880701ae0324035806900f2008c15982bb0fc641bc009879d029200ec11142bb80f216cc01242b380f200942d9854700da009415989b114350ace012906f100e1f8c3ce80790077197c981402380f2151c0368025100e008c00b803b0a5a1f8c3ce8219029a518203cc06d004a01e402fc53900bd01e6012890700da00944038023002e16e43f1879f043201be0a7833e80db00942df802520de1b14012405fa196504a012c05f1466261424680790049017e10a8a3300da1aac10f8a1b00de28542c587b50fb6252c46e805f024215240a1803a80bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd5467d83eb163e13842d5851126461ec46888a412726326464b8741193d271635589db0cd61c3c4e249db8d3a102432a8c34938b1aac4ed866a820b001c34e89c50802274c1368645045a2714003869d088e2c7c204840120d21aac33296c324621fcc97281051d820f24aec8357005e584c0098b3a820b0b8c0828312963f1a74204865524622c7c61a46558caa2e3261ac6ab0cca5b0c4ed4b1fabb20d5c01781ad042a29924edc7f3000e0f241718c34938b138c34e80070fa61aac41389db045a09b406680e10a1e1c34b87864315ea2c7c4e28d6f82ee53524e2c643004214b445982510d3a41a400393231389344668886ad195a177c64d4d119962177c64f49c5ac5e290468885df138a1ab46564d119a22359e69386ad0de632d2693d041189d34463d48927268a252c4e2929b19592c7e355870d0d3a5c3c57a8643004221d45c695db23b2006c0b44a259c2e1bdc68849db932e199c322826d13a70334070850e8d3b001c35587cd0c7e2c7c34e8405104e199c4e989ff000e2c7c34e89d30d5618fc2028667104e33dc3e6845f0852109451286a11a6e1e9419489da944b1aac31f869d080a199c0108b1f08be109413394f11449345e1b88c5693a7101435589d30b6a119234ec007163e33dc69380210d3a10241fb86930c7e1f3468b88109a6f1f34b169697004a5b5a693c63f0d561f3468b86a11a4e1cc434e840900420fdc349940b057a10a41b295a7043648aa693c0070d3a102401083f70d26345c35587cd281618fc35084292d2e4b3a68bc7cd0c7e1a74204802107ee1a4c13382a08d3b001c58f8cf70c7e1f343e986ab104e199c34e85c108ca27fe026911100124ce4350469d800e1a744e9c6ab0c7e199c41387cd004201f4004940b0d4210a4212969713a51a76355863f0cc6209c0038b1f0f9a117c214869d0d422694b4b82e704b91a7658f86ab08be18fc331870f0042001c67b8d170d3a209c84f8269085211943fb928b042649b499189fe9a2f1aac31f86630e1e09a40038351186933de31f87cd00421aac215940b04ce28842dc81a50d1e34da510ca210ccd276e01086ab0cc61fdc4ed4c3b8ada08a261ac25d04360c4a5d1c63f0f9a056401d84dd28152c7e3558b0d000e4a2c5704b0d899e134ca2f4ae18206143a52acc7b07423112003c6ab0e0e001c02f85070db6295426f84dd043e14348eb862f8c5e488a52ac6ab0e0e20248b6802114a92a7e00d8411153e2c3256dc4430a852a7e35596210042198c3d0879b13b522de28c859b116d1296252866a950700f41028af4945704dcb5341a58c8256aa003c6ab0e0e06940109621163e001a34ad0692b6a1ba2236c0210d562a0a0d2c7d30d2a001c38380210d561b6c16d90cf2462092c56d81a508da17045158a838b7222cc3314a2b901600843558031021a293c515835e88db48c416d870700421aac2e68b8d07ee2a5a0d2d23104960b6c36d86ab004210bc38387cf08da069454191110a5a16e4515842308bd293e5d18854800f001c51dc80b0be23b7a2aec55d0bbe178464448158f9e190429087a68abb293c64c4007800e101434a8a9e800f001c34a87d30e0e1aac51d80cf09f630d42ae85c110aa202c2108ba28abb1aac27d80cf084e21543e7830324e64394570855d102930d627d80cf0d56008421787070fa619ac3328bef08120fdc3d0879b22222bf42e0846310162e8e316877895fb05dc2704a3b800e2e8c61a8afd15d249cc51d4afd95d21a5400387d31746170461a86db00421aac872843115c221543cd8a2b152e102457e835e986b1c1c35586650f36583ca358695004210bc405917514562a0a612c26d2b6a543a40ac0210d5641d440a85b908bd2fbe38380210d5619acb0785b8979305dc1b44ba38d2a1b6c3e7800715c205e41114ba1973e32642cb8b44973f1644a914ae18d560084217870715c12e5e20285b516292e56322826d00792a4e2d596ee834309b4ada920a800f1a5454f84050fb21a543558a9f08121c1c5c68c1315fa0684574927302de073401086db1016001c3ce8a9309f61de429c8b8f89b2176a549c6ab0d2a2a7c2048707171a304c57e816f0db6202c0108a931396038a0b7c3bd02dd2a4e3838695153e10245c68c130d562bf4010880b22ea28ac54940078d2a1aac54f84090e0e2e346098afd03422ba412a8021085e1b6c40587d3000e2b841b083ab14560eec91587790e4e41d46088707279e1ea446e852f19ee29044934b8d80421aac57a816b11652a7e57486db10161aac010842f0e0e198c68187a10f36191457a9699150628ac1dd922b0ef2137422f46958f9a1aac010842f0c7e1c1c54c84091af21a5412582a08d2b1a54392c7070e561b6c1068a668d2b1aac31f872d0e0e2a6439587d3000e008421786db14ce49bc1de8b8d0e0e5944181830d27de1c9454f869505892e363838a99081235e43e6825502b20d82396c7cd0e5a09a43504b6d88720024a054b6182d60d940048b59ab3e06b2539ccf90b2233da003c5630c861e6c3558997251600842178707000e0694296440d815e44fc7c641a5a19e04345704007834a158c3cd87a10d56100427f89972516008421784e1081a29cc23288a1000e5a62539ca730b81103638380210d560de42068b3094e7158c321879b0f4205dc2b3881514e5) (q (ReplayFast.packedGroup 6 0x8435580370b060cec20280e508ca1184267874d06ae0c744dc83e286af1aac202874d14aa4764019835694ab1aac2028cfd0a3220ac3fb85fb25522c545988af48e9b199c33587a121210cee06186ad155a32b2061c0c3196100de19d90cf067600dc34e84050b9a093c355882704960084129848d2cca26e41bc966314aa001c34e830b15120eac1da87a915da1ab46568ca519021d345de4aed996e3214627888107424e2a52ac33b006e1a7420285cd0496094c09c846d2722282eaec825c937320ac09c8aec8b9b0084355866705f6190c322844286b31c3c44f433b86b21aac003869d006e10142e6833b06f226e4132c6ab0d3a101419d83790eda001c34e81050d56209c02b82050cc61c3c939814d01462a241d582651a2e0dc42f08c5c93731aac1168357141609b21bcd70f040a0de219dc4050f9e33f428c882b0fee17ec19d8b3109c1173620280210d5616d459b82d321ca47621acc6ab0d3a00dc20286670cd61e843fb853d0a86378c2da8204847f03740658312840b1e6c3d187a109c204340be80dd040a2e52082cb4b0d5a2d3a01bc23f006e001c34e83590042190426186ab104e04142e689b904a6092c380846d171a0d7a1acc359000e1a7411f8037049604143e9802113b629542dc8b8d06be26e61d589b90242433a4dcc7b115f61ab45a58cad193626e46524afb95f6327a5c6c10d219d295635589db0b82119423091d9099e190cb878ae093b70c7401087cf06ca05dc5764359800e08fc01b82530496093c18e810500421aac1ac92d31152190c1fb970f076a0d7c1ca819f2506274c2324359806e08fc01083590b9b0fdc2e643598d3a08fc01b96090f62094c127831d000e276c1d589eb0de20d6419f8a5502422bec3568cad262e329257dccb1246e32a24f5c6ab15f5276e34e823f006e5824082835f223e433a2b3ca830d5a2a4201bc037000e1a743558827047e00841fb84090d2620542b388eb91d65c0493948eb80421aac06093228acf344412f8cb118c6327c4758cb684bf1ec43568cad194a24fc3a0403793d608fc08280210d56097c1da80370ace4fbc12883f71b29159e19280210d5600dc38793ef04a2198c1ab93150f360da201bd273064a00dc1b380dd2505097e003869d061627ac11f81051a220084355856707d610241fb84010cb2198434991b904be1f3c4ed83ab04ca58a444f49db8f9e08fc08280070d3a008435589db1792227a12fd62f04be24fc3568a8398c60dc45a7425f9a221ea44af939311c6144c12f86ad1949276e3e9927306c20d9c3e780cb01be143c4ed456793d608fc003869d1a221f4c35585670756099438793ef04a2198c1ab846d1ade2bd2132c30b04ca1bcc693456793d608fc08280070d5600f41af86632e1e1c3c61a927301ba274c0be84650ace117a4f5c105000e1a7401089eb07561f541da8a8308120fdc200869321aa0c2c8dc8359127e1ab46588c63193e23ae64288eb195124fe62f839f19010c2e1858cba86b334443d48927149625ac3568359195a24fc6524a8393d61a741da823f15062cde355870f04a22bee5c686629507001c34e823f00422a0c50785ab05a52a0e34e89eb047e041401086ab0e1a5c3c57d8a83171a05cc02983bb163f193c59b845e93d708fc08280210d5627ac20483f7080219643308693285e2c7c61d93ef1b2b4c541af4c3ba2de4c8a58fc69d000e00843558a0f2b5a227a507ccfb1482292c3568cad1936283c6524a4b9962327c5078ca8941703844e9923c93d708fc082869d0d5600f4ad4835f0cc61c3c87281a323b108fe918823e84bf32c46318b4f193e097c654430b8d5a32d211fc0070d3a04146888021047e271420483f70d2627ac1da8105047e001c34e8d110d5627141fb802108121a4c4f583ab132e51ac505870f27de5b0c23687a10f360eecb18823b05860f0c185878f0951282e67d826493d71aac003869d132e1f4c01e83610cca5b0c3e785c1186a033407089d3086221524e2c6ab000e1a74a3586670cd600f4378870f07560ed4132c7a91482249c4b587d50ffe468435692fb196908fe08286ab000e1a74a358d11004209941f5840907ee195434986652d864354378823f07560ed43d48a41124e257c4b588e306b249746238ca7271632921accc9922b2325a11fc69d0042001c1fb84090d261aac32a86652d8651ac1af816b0b7208fc1ac828b18690d66afc825c84cb0414355869d0cce1e8c3cd864321aa282c8ec41058d3a099411695d9020a1f4c010835907ee2c7c2e6869d04ca08b4aec87d3020a0d6458f84090cc2100413680cd272241a412a821526410d6634e8265045a09b407095d9272204143e986ab08ca117c1ac831d138a27ac4ed49c584a60c7434e95db086200c412e846c86b31a7401086ab06ae10c43e78c3b0ace138412e887486af00c400f90e50e1e11b21a8c26d05c60b0a132d23106ae1aac34e906900420994aec835906a20074017864527de0d543d3851126460fac355946b000e1a744cb8cfb1a2258bc525939284cb0d5c35580070d3a04143e989c5163e056413293ef186b09740808312963f008420483f70d261aac13685b901c258744edc5c10d712716232845f0cce17042b3961a86af48c435580070d3a265ca35906900422714aec835906a20d5c00e802f27de) (ReplayFast.packedGroup 6 0xdb448f8c5892bb2e342f185e91ae91d764ae8c8d0bc62ed236fc80b0eb904ae395928b29f60fdc240840902561c1c6bc824b2a4a001c35586db1016299c4e282b50dbe092c06e80210fc61c1c23687d311520cfc1088113021e1b6c01086ab0b823c2442a85b10bb52d565aa8b6e9727165460d493b864224ea4ebc9d708911d76384875c93bf0ea41d18cc28d13277c84486890f052e365f885e117ed204ea8b8c2c8d5f16d4976466d86da0992234c12d074e250c55890a929b104ae336952525161caca7d8d792bea0fac2048a030aa209548b7822505ae04ac003826508d21abc1b68be08d5f17a41b68d3c88d3179c2f2836d17bd09961328d710bd22fca132c5e70bca2fc212fc2650bce097a095c007025655e461e412b8e7e04aa15ac7cb056904ae00386af1226282c3d4836d18c22ebc4fb8c5718b2025c0b1800108d2048c0958812944b1bdc6484a0b9762314c6358a2518d1275650589d519312dd62d792ee96db2eb41d38c3c957751bc55d4b2f965e2f6a5b0c3a507522eba59bc3a507522f6a598c7b50f6e3632590c3c511252c6659082c2962b0d5c3184b0d81ea0b12580c24b09192bee17a8b188c1f0dc45ba454f8c1e153a576ca95156f0db4abd4aad88860cfa54ad16318a52956386875c94972f041d48c4e948f55841f58b0106851a862f38ab0897312e435083a917d5289604b812d0001283e2f385e5182d282e2f385df177527fe63986f7187d27ae9c983dd0a2604b469046df8dbe1de2298c3a70a61276e06e83b92b39273e07e81c724e1271687596d904d526e61d483a517b926961d183a11759247e6308c3d18aa2a5462e442d80421aac20a842d0fc523ae1fd970e902357644084351a0d20d42460cab7281512c605284b0914f229c630487790ee1be446046578cae289240ac5370d5a46e465d44e18f46138229bc5371c2e1bd46eb47d588165c3a3ccc5e30e811a8619883a509711a769e9864511491a3e1d3970a8cdf17848a088408667144c2c38333272618d494043338f520cca32bc6f30df6343a318cccd07420ea469a80a317cd14de37986f91ba90d5e1d2839f074e33bc0518bd286170ea41ee4169adc237b42cb8b92806f0e941cf84b9014633ca003c6ab006e001c01d816916b610142d792bd0e9a03943d2851d23b2002429b8364846b1c04587403b8be6378a003c1690cae19bc387870d0e021bc411a803b063a001c3d4821d0a0a0c2c318835704961a3c3568c4b194a323c28985e52586250c34583a1177a13bc640468f863a32a465b868f1926144c31b82750bca4b0c48f86d28caf19bc01d831d00420cf432b84c28cdf00dc32ac5eb24f50d5e918803a82d300ec18e8037000e008435587cd0caa19bc3808d0b06ae05a413383810c7e008416f82a08d1f0c743d48c4f193e32a464985e507e2250c1d09323190919be01d86ab1ebe00843e6824b063a18fc12982a08cab1f3401d831d006e001c01086ab2462092c12986550fe61fdc3808d0b067e22a41f0945f28161a3c1788739161a06a4319465580761aac31f923104a6092c3e680370cc616ec2368b6d0262291a1abc7cd0d5610ac67b945f281613e4a8e403b800e00ec1f1823506ad18c618587172341141664d86ad193d05a631f87cd28161a842148d368077141401d82350d56001c3e687010c7e27fc330803702d21194230842b0f9a008410880250caa127a0b4c03b0e1e1aac00387cd0e02141431f823513fe49cc33080370b4600843558211044218c40b4845f0852038c32ac2690acf0eec1af421d833a325c2c78b44833b161c2ca8b4680771f342828a9900b600841fb86930c7e001c01d82a100422a641fb805b0d2618fc3e686ab02b206741b08365102a273a01dc505006e16ec0108a9907ee016c349863f0f9a1aac01d8b61113d00ee0108a9907ee016c349863f0f9a1aac12a815900762e8c10e83608a0b1aacab0863f28d61f34003802105be0fdc349819d0541099664485e9176d097e2f28bb4846b087c01b419d8f9a099c01d89a505e60d8201bc235080a06742e682530042092c246966521f600da0cec03704be002411a869d04ca002402684050d5616d44f58b3701ca1fdcb4c8719033a1cd212fc0070d3a0f8c3558235080a1d342da8356846b08d401b90fb04be433c003869d04be08d401b800913b604840ce835f07562bec3568cad193648dc652425f800e1a741f1825f06af0dc4082425f806e08d402680070d3a0084355835707d60fdc33086930a0a159c47587b107c60cec688825f190a32c464f8cb719520c6428986010f3219bc85745678d3a1aac0108037046a0134003835707ee1a4c33085050cb21004004830b2372159c1da949318760d7c08a889e8acf0f8c19d8d1104be32141cf8a4a86af001c34e8037046a0024026833b00421aac4138b3713d643948b7870d0d2643549918a0e846b48c4003869d06ae1024355899728d60cec68885670caa08d4b6187b1141e0f8c051835b0d5a32b46528c4b074a1d021adccb1193e32dc654835b17810f8e62f86ad18c508d601080070d3a0d5c1fb84090d2600dc21c86ab1a2205ccaed90d525721414a3e93ef046a0eac37885ff26461ea452087d522890d5e35586670f460cf4355866b0e1e199c32280070d3a344401b89c5265a282a01bc0070d3a))) (q (ReplayFast.packedGroup 6 0x48e20286ab241217e4945870d213a12d4565869a808b04ac608928b18421ab402285df0bce30aa022cde90bc6307200ac01502564a2c68d40158256011400a8123061f0c3c5f085e517bd0c3e2f385e91a7907160e28c1f0bca30520e2c5e70bd23712091c0070cda0052033ca0f192100560958015008b101428d85ed0d1a4af46f19382802b0714284801500ce001c0918045000e048c1d4836f043e2d4a091cb371981019e00383a7295d00562848d370d5a0714a37812b0d5611a463080150b46227c3998d4f17ce33346c98d43012e3b6410f859516d100560e2812b19f634dc2348c610a121ab4271800713d60054022c36f043e2cb200ac01506de087c5b1401598c21ec435687a912b2411c97d891b0e2e0c3ca9a836f068e0d2c00a821f16c900563d4895f11c62564473851309925ca43039465127a01140918067079a106431e801493d71ec43d48945103e257c4718959208e348468f8d2517b6132438b92fb07d61d5c1d58a9905ea0972234c36d0d5604ac4f5889f0a1234dc35681c519f6138c0038bf908d2366244fd56d056a0bc450244698f52251440f86ad000e1c5c3ab87d90f52256482395350bfe246c2d18371113e11a455885110f26533c3cb829d19bd27ae1b680070a1234dc0e2812b19f627ac10f8b2e979f04b4b9449eb8d5a001c35587d906e213e444fc21f16e1142669b86ad038a138c09586ab13a628142848b152ada227c63089eb07522f946878be293d733246878cca913f0e9c1d28bcf17aa343c5dd45098a1204ac4e98a051a6e1ab40e28cfb0f521aac1b68c61113e55b46ae8cd52992350a44fc7b709c627ac44f8bfb8b22161c6ab49eb9a9a343c6a5489f8f52251440f895f11c62564823871725f61d5c1d582f5113e355c6ae925d04ba416244fc7a91a1e532469f45098256274c5028d370d5a071427180070d56227c28483a7166e2f1a44fcc611a463494687956d1a41142609589d3140a34dc35681c519f6138c00386ab0a1255b46c18cc317f204ac67d87a912be238c35584690cea09041f595611a351426284889f17ee2fd46878bfa913f1ea44af88e3025a13e4b9485911b1514266c08d851a1e35fa27cc7a912be238c4f5812d08d20facb9482412ac236321adc35b06da318a1add4a51a5107161ad86ab0e1e3b9427c84fd0a12001c69b86ad04be35040e2833312fa282a0e2c6ad0e1e001c3d480210d56318462f8baf18a618fc38b889f2daa31543fd81c48667001c355836d0f622ec46368c6b074e0cca6a0c6f3237534de0958c2f18c534d60038c7486b704ac00386ab06b625f468dc3e3000e33be68b94a486b71c3c095800706b6267c5cb918907c50d6e0958cef25160f8c1ad8d178d5a282a677c12b000e1aac4e98a0519de0f8c68b86ad2a0d345e095835b07c533be38793ef0c7e33ba687c7172a5930be003812b294930866178c210bc637b2617c5df0bce30ba67bcdcd0dea38224bec42b27de18fc4be82b499df09ac44a86a28d1b17b441484cd0d1932466e385e91841281626987388d3759fc502453f880a340a099c5b50a7e16d434d8132986b17045274c098d560a92574c1c915d2175c3d28eca95d307242ec41c58062006c457862305020714071412b95d204aa534c50b14d12cc65df8c4d012e324254fc31b2761282e505800718e128ae38384ff132e10048d9913f000914363d98b30825714340958707004217ec4c78405153e213e3d08a2b116504ae28682190a1a1c1c01086ab02562fbc8f38865049611b401888428c5f2dcc2ca8d80825718bc2868707256a04ac4274bef8f460c84191891f8b724b52427c55d123d18be82b850d8d5604ac42788090a0e4b9c383805f22ea137410f84df0c5e14324aec95d06da3502505c36d18bd213e355884f080a340c4c786450f461e843838a0a97a72fbc5e983a319dd2fbe1d483a11811282e355962100422ab400382550d662bb2427ca0b186a202c09586ab0e0e3b7c2ee86df17de33dc5b58b61109d33f61d383a51759213e53980070fa61ea4493895912d6246c67e932b109e23ca67eccc306da335267bc31f04a6092c84681cb08d92fbe35584d52c1e2fbc3d181cb2a1133569538d4e998736442c88d82982f072ca9d4679865a19e25c7cbb1075230fa5b6cbb50dea2efa505ca0b182e04ac0038b8f16da0db461dd2f7175d2db659b8c3e9417305c505812b000e2e3c667836d13fd282e60b8c110f52256448d892712d6001c0958c350db602d4383880b0d56597c5c78a0b06da2adc62e8c57175e317c61e8c611ad2025c9c58c5b069216ac7624a0b800e31cc61f8c712656282c3d1832d12c52d865b08b6c881b014c2064c358256305c61a8b8f8db61c1c40580210d564f24129824b08da00c419188a9067e043c0898c3b0ef245d426f8b8e987729e431385da986b304448fc0070f52247c5ca8c7118e6319c9d68c3e871f0e3c1008c1b82ae0cfa60bc12b10161aac38484ff23661de48ba84d9132e100489f84ac97e32ecc1d48c4097d705242a5833f1747101c1fa87e2972b2e541d0839f19812e5666a83a51a352e3610a8aec94cf299c6ba85e51b01299e2f085df1ae117162e28521158e544a392c6252b0115de3d283230aed051619e8343028a1f8a1a0c069068104ae392812a938b1f8c034833e923f) (q (ReplayFast.packedGroup 6 0x17a4b964885aa8622d2421c7052891208e18e95da90271c04add474792ea208a217c6c3085d02c64d780b08e83550c46b469baa8622ba31ec843028918be31783a3122118be60183a117991736b35963b02fd15162a283a90742302a2e2c3a3178d151667883a317a914264bf87468a0b14142c3859516f514165bc858f1b55125692289790b89101e538848101be0fc60ab8a8c87c3011495e426b802a4a22095d17f0c7904764bf8bea820b545c40985e91b9d011620383f508861234b464015800e04ac0228015181233bc1f14015808a1aac00396c7171a0052072cd53073e36ba037cc63073e3212022c04500de0054ac48a4080df0114095800700de0f841d480e5042a1124095806f008a0f841d480e5042a001c3568c7106de0412037c0070c0e1514945863f008a04ac01086ab00de087c10a833d085a0cfc125908d13b604c423685b9006a04743f9842507d211ec57088ab00fe117a037c06f0432011403780a3000e03fc1b78b3b07422d0207fcc67074230fa037c0070c0e1514022842d01fe180c1359509039601ba07fc045085a001c30385450256008435587d307e209ac40a85c12a12072c2dc8035084a118422d80ff222110b64d28bf087e3181c945863f00421aac2028b0f0b9a1fdc125848d049a110c21283e908f62b8487d845e87c3313c3568c4a8213042447b433b93a6281217fc7f70f4e567c17f4037814600dc69c83a119a10cce1998c0d07422f5a199c3a3075233ca022c3e106760ccc3568045000e31c410a842c87c30cec09e850886771254003804506661ab463886ab000e0ccc022812b0d5a18bc19d85050c0e4a2c3d48c6b18d215142f2894307c20fc46364505800e180c54a4495808a001c54a433b86661ab43178045000e1ea46378c71167e165c94594c918d1048e38b8840808b1414022833b024604f455b433b808a0cec58787f71bc61aac2029561133e4a2c31f83330d5a18bc28280210c0e1a6c125848d049a19b4b3284430b0610941f484670eba1edc3d4895f119a0dbc24a8741169109ae125893a808b0cec3558505000e00840228099056a10acab682f1082a09ac00e802f0c7b148449c404586661ab4317850506764a2c2ae80450f520db462e94c918ad0116003833b0c0e151419986ad0c5e141431e93070089205615a95632ad918f63d489430c7e00841b78b45067e0cf41f8824b13322d1a19dc3330d5a282c095836f020a0cec5cb85b502861fdc964433b866604ac35586ad0c5e14141b7810500421ea4688833b12be240c4aa8cad0e16323a317c6f3196a4a2c6a04505910a18f42828603804210145ad92bd0b9a04e428e852c8a0b086410f812b0c06097c94580e50bce1412301c7a91286001c010836f020a2d14303854507e20cf419f8b470496053c1ce85a3085604343014333825634d419982150c5d0cce40a862f127a0114199493d8c5e14261eb801486671aac010862f002a18f4284812b01ca205465885e30f6e0cec2828cb70c6e0a941998ca9127a2556200970f132e19143218253115124f62d5812b189e03943558c931576025c39991a11db10cce3d48332910b086400a4815843e18ba34dc149110a5a9c1298b008667144c19989428b8b182c2e2468d84124c7a224cc7506de2d3a1f0c5a32ada10ac44f933910a90ae615c9326823b0474296803307c21122336c4050a824aa432184428c5f04ac003862f18e918f609586ab0c7a20546b3824f132d18f694596c719f518be1b7812b169d183e0bf966b0a3e5182216c21f008b005400386ab0c0e1514022956d0c1e0ad2022c007002a181c2a2842d251604ac35596c719f618fc02287a90042026419f833d024204c4125852d0b72109422487a707d21ebc233894312be237c46684952e521d0464c44959772322c6518495188d151601086ab099110b600a86ab0c0e001c2a2956d056a10b4307c2f104d6092c19e460784a60b7a2a2c12b1bfe005494586ab2d8e33ec02287a9128632a464f928b02561aacb638cfb000e008452383f104a61322284c12b1975132620a84250fc50cce1f883151279005600a80070c0e55f200ac12b09920e9c00a80e597821ab45de40158246005435583330b5e17cc2a2821f01c90cce26483a5074e1fbc3f680070d562eb44be870f0665132600385090d5a541c35584c9024616bc00a85f30a8a181c072c5af16b618fc07296948a130db400385090c0f087c09144c98992345c61745098256183a264d28b04be30bc1b6928b1a82048c00a80070f521aac5d88c6b025a250c46f972918da1f64aba83eb07b911a62f28b32879b25546f285951739048e09583cd08d2048c1f1899f187511c64ef8bc507422f72091c46902560f8c69b846918c21bcc00a83cd02461ea458787f71bc6317462b8c5b0b165322234c3cd000e595c8c443cd8256346c94583cc814b17bc38884b5095602ac052847108d10f361e68baf09920f3463080451a6e001c35583a918ba315c61e84e712fa343c62d44c9a51634dc1e687d9099113e6ac28c5c8993317462b8c610de61ea4a6444698ff6235a1e6c3cd074e001ca534419a4ba2ee21e6c12b1a364a2c0958d1b008a34dc35680070d560db46a087d30f5231bc6348bb111e631ac2738371226613e45588b3f0bfe14442d594ce868f18bc2c8859716e1) (ReplayFast.packedGroup 6 0x3740134d39801a3ec269bc7070d86475a671ca2d16a232ac2c68cb2990b2f0c64a809718a1320e5a784e7168504fe098813f006932066239729188931ee6dc8db10b0a36ca05cc5f1038202e259bc50d002a07443ed8951103e1574352801503a22cdc07f83a11906312249ac0150d4a31ec6408c7f126a16444a6929a952b247449387ab0f0e37e454a86d299071edc1b78b45127a2cea15cc05305712e4e2cb95e896fb16545be4ad595aa165c5c945c586de2ca21f6c3ed07421712303cce30dfa35ea264c6070d76132249bc7a9126d31066208c7f19061c945d946a5990a31fc6418c8111ee31e2137cd35197a32e463b8c871956328465f86370636144c3d586a4848f09bca3c96c880eb319c1b78b40808b16bc0228cbb00660c8403a833d048e2ab269acd351b1e1efc6cd4d358f821f0c7034af18b0647620f9c3430242345c608850d19f600543d487db129625444a688dd123a243c40f8af115a22cdc19993992e522f4c2a2879303e53496125891e972f1c041378b9702b1310e6218c4f0dfa324a68dc405095d28b65168ca30b1e2d222c3c587168924066448901193d1dfe07b946f0efd345e04c8cb319561614650491f9166247a67fc6ab104e00522bdc57b19fe1be468c406b80d61c2a621c6fb0df2310a0f0c5fd01fa11d493890992b460784aff93d89a232bfc5728c0d01b1343e53684812ae2037c0ab85d499e7025c6d44cef985600d22bdc6fd0df637721cec035073a04342bd45738ae6117a551caa3072d15ce2b9846099bf0bf43744c2b81fa30aa255c4eb21c6279a221c4df0abd017602e84aa80c339740a584430e060182235c275035e11aa666c0dd29d933260e3811e99875aa4ab88a6c9983071c2ea4cbb82960f824adc0fd0ba9064e4ad8192996f3d540c68e6e9923070c2f88c8f8a4e11fc2ec4a959bf22a546d8474f9b6a1d3a61dc6730ce23e5a604c79d0f360fa21aec64d06ba3022617c0cd019e1cea146c28d181130ae23f83e887bf0f7c210855e98435bf416146eb8e06488437586e6964b17748c88c1091d317ac56e449d8baa176c3fb849d29be2c921f0c48d07c101b647482fd00d9307e70886011c0d30761fc8f4f031a39aa1fcc1910332394a030c3f900c2486260dce130c02382a17cc2f90bde57dc01a4c0dae6e2b94588858515fd302e1488b70981311dc9104bfb8b3a0fd45fcc42308c12eaeaeb85d490e721cc5d54bf183762fae1dc947291031e7c3d28be6820b0414440867d29ed2f9eb79857a85bb40cc7b78fad20460b7480946898042024408486cd1639115e40586888837115c20d8c0e86672204199928897c7139cab74bdf8a5a58843fb96048d9b40943668fc497bb0384067831297b70ea45ebc0972b912f565a58b4f16822d443778b3e83673f947c38fc51ffe3c4c0d98ed6938f1bfc3c144fd8c8e271a0dac1b509f9251e29e87f70cd10bee88f8946840b18fc10240698cce0bec322864300d12f161b78c68956f2d4455b8c76973b251c0cc81911cb52e5eb41841f14b9008e0118b3e852f0a4c14b80cd01ba03844554b8da1d24e441e44023804631a25bdce5d0fb92de686e8e3d09192ab63f18aac896717e425942dd869a0b725b8c0030dd12da65a38b45246e2d22375c2ed052101b637486eb012601b25b2d66113c92d8e6238b0918892b8e9d98ae2893b127453c4b5796ae0d341a48f4e96af3c9c7cc4b378a1a4a22599d0eb21da0f22366c6cd20712cbe018801f029d2c06907834295e3252c46e894d0a6a2b4631789429597033406e82229577040411180dd0625016602c805b0685275e26683e88e971e843ce89d68aab1c5c2aa4109821240e47f2874b20552ade0af8caa956331ac0af8c96952b09e468343bfac5a137c30a420981c244aa05dc209017603841df4969867a0cfc02b90668cb7180438d915c8b4f144c98b86a6890b197432d8485067913063e785a702e625a20f9c9e703e61c542604a8d8bce1bcc16c4a718be2507a523c8b30d264f5a0a3c411028e1db2427ce3d0816213a507c1c100690b6616c928894171ed42c5928893d70eb44f049df8b2257f2126d42708165bec128824c903b024404682c6902b493460d46cf849e1b3a3a8c6bb10291c8e2f68de28d9f1c3419e87a306460c8433483fb081e00d227ed6050ea21044367425b8e1a16ec94584010e4613f412d967f103a11724e9cbfb1a96162c6a649b99a5e177c6994833849e26bca0b833d07ee10243f142c1902e14b42a54045858201141238832934b16e407749998dee1bd45ab497f8d86265a058c24f080a02c24bec70d07f61e024bac7e30679255631f89c6927b0e84a2a493b8d7625f249cc6f5188524460a3813711651d4e37987170cfa2bc4a9a8f0f0ea523de38a834e8aef1e7c2bb84230fc521964d7870f0cca1e8c43244698bce11a2432d1e710c91306260867e8e4b1bdcb7c40b19f2a02c407787a300e91a3eaa187248c371eb434742e585c60b922a5c8170c351426284854a916f1aecab6453f8d8614fa2a7c8b70a9d0ad635d82b491d70e844dc41eb8d8a07aa17cc5ef05f11e3e018878e902f190c4754051810e0142390c5910e411e160328816844f1c7c11341638bd2058a16cc78505b1235e18e8ad0916b1bcc6f848ab9cba22aa370c2e30dc1030604880c0915f)))) (q (q (ReplayFast.packedGroup 6 0x9941fb869328d61c04361841107d6190407f8d0f05860a1c2dc82370aba028432096ff0be203f415081c10f5e2eac3ed81b9129601bc09088dd0a6a240220cc493095e1024b7f826507ee1a4ca3587010d8610441f5864101fe343c1a98c21050e08dc3d887db12962374608806f17ce240433a8418892712bc1fb840928d61b0c208826501fe343c24987b10aba310c520928889270ed4991828f110910763e7946725991046380865487371d8416442658822099407f88f707362d7409e918887370e6c68d841188221f4c47b88f309260e6e07f839b0c6223dc2088c6f06b631cc6348d0f0839124e208839b0e1e099407f8d0f095e02841e595a107d627dc2498c6f06b631a46338c6b0df20e7c39044938e1e568424944118736099407f8d0f0f6e0db447b893918c218c4453841107860d6c62e8c5718aa139c1d68554882323dc1b680ff09f203fc47b836d12720e6c31887b71a1e1f6c4a9890306b631743858c568737099407f8d0f0fa623dc1cd8b2114ce17ec29f84111bc604f4671441181462e54670841106e22cdcaf285e1042a2dba59bc21516e5104663084111a51299e47b8b210fa623cc47b82650736028c07f8b21172a299c6708bcc964309941cd88f701fe343c1b68b2116ba028c1b68ccf0f6e1ea43ed894b133223ee52088fb18ad2c861cd80ff11ee0994051836d199e1edc6878c5d18b22904a2a439b895e101449c88f7073627de3e988f28737343c07f88f712720f2c3038a670f620e6c5ca95e48737343c13287db1292411c1cd44939a52124c9d34939895e101447b836d127203fc27c493981fe23dc1e5836d0f6e12bc1f58d0f17ce1f6a47bc21904c920e638095a088232d7420843c38e1e17ec1e147598bc21d62249cd1d0926348a303cb370c0d1a3e38789ec88232f4468e43fd88120fdc44943c3a47e5c8c5f283fd08222c8414282c307861a6a318cd79127220e2037cbe700de0e7c34743578c620e7c1d295ed06ae33c447b8ce68c63318405f89f711ee18c25f3cc6318ae124c62e468f98fe124c63c439b8be212bcb7f81c3192212ec347839b07564abc2ff880097cb17ec07789112c8d2d9e38786451166029cb184b5d8bf6378c09e8b66951b101428449f7998a0e8469649398d86594418184d322f502fe05f8cca8927254440f894b1192124a357c93919a21bf46a342658d5e27dc63586af13ee03fc68787d304ca2d741ad8aed176231cc62983a7025a2a3410f88f297a3266420ec7b10fb64d544c642658d5e27dc13280ff1a1e35e41e58bb118e631a4629841d074e1bd4a2a899917c257925b6c3eb1a0527de35780ff1a1e1edc1b7836d167a2ebc62c8b6d16ba0d6c6a08be513ee16445e849f798c227ec4fb87db12a2252440f90470ea52f961b6836f167a1edc1d4945517a3087c4cc4b6d8d5e03fc1b68c59175e315c12f836f167a343c6bc8c5f079631845e883a9187a2fa410f83ab16da30e25e8c36d01fe318437a87b71a1e51544cc8bd117c3160c42a4bd181fe318437a8bcd9a1e57925b6c0ff0b22317242acd790e0e202c28386c30db645b43bc873d0a0e137410f885496bb03fc1ad84af07d61abc07f8d0f16ba2db48c48c6b18d22ec437c83a7043e1c844cc4b6d9a1e03fc3578c5316bb1edc1b68c5915da315c10f89990b221f6c5a9c95312061c2a59bc6fb0df2335a357c0ff080a1abc5764b2d98ae318c63088f718bd186e62e8bbb191a186c6574b2b86da31b2512c3a7124d2666aab8c5c92731be437d8cc492572db44958939189924ae2b88a24880f0a5420348d3901e2f9244fc89f0b2a234c1d383a51799234e66383a917c1227e44f83a7074a2caa44fcb5307522cb2426cbd1074a2f92407c3a9101d210e63083a72a223182407c3a719950d4e421805506a5060e0d681f903051a7623c83730abe30bc26988d28927124c1a7813b88ce500207fc8330047008c09d907b01fd0a2e145898081ff48c407f884d0a131aecab044958d76227c40740ff9332340c91880fe828b4f4c321869c81ff008c28487d31c7e0d0449580ff067a160c0a28219003e15dc0e843418f46190c322834081ff266425780230a12343c19e879f19f61f4c5ea8b37092a1574af2836f01fd2cde3e98cfb04322cda4ccd231109b38fc01183f70c791dfe05a88310efd150e290884c86432d3459d8b4b169e0ebc5a04023a462008a0f9c99916b9008e83d8e3f0fa6008c38684012829008e0f985431a1e1ec412f842d067a0d0c262879f0f460c841918bef2d9616e462184af0cce4a242c1910b034e2f9c2be85ff084625e421e9143027e008c1d680749a1f1aaca3580148a8714647ca882b080a16740a588b3128d09be2c68d1483e707cc2a1891708360cf41918321099216e45f784af04dd2e8e1d693a48a870cf43d187a5174619a43fb85430286352a580c21f182107ce580833d06460c841eb84c90b722fbc257821f03e52c0619e832306421e8c3d285b9095e19a43fb8d4b16020d0c00f8d0e9a971e8c19183210b7219a43fb87a50a8632ec115809b1369081e01281ff040e037c24085d69a8731242ef8c449a2332cc5a8859319411a663da8698959b303468886a725121ed45664239847222cc069826c9a73024469c4d3f91660a8269cc021011a34e2681c6c31a050f9e3fa83e69a7b) (q (ReplayFast.packedGroup 6 0xf410c806701fe343c51d855d082200da082c40907ee1a4c0a2403799f61ea49d3803722bd03963a7875501c903d63f688770a6e497467b88190de6372a033c215007b01bc13280ff0fa6019c01e83b501ea18fc6bc85090d7627b420296c30de230442388bcd0b06041424a81d0820b0994037806701ea14242028c1113da1bc401e83b501fe18fc35d96c308e22f346bc809902e622dc21596af28f903d607f806f01ea1014132803d076a101cb2b80f5807a0f04037810504ca00f40f9806704fa0eec1de80f502d21c6c3d88c11076a0eac07f87a912c658bc2c88849274907ce132803d076a01bc0f982e506431c3c56982c285cb07cc132803d00ce041403783bb077a03d460883b5075603fc3d480990e821f3c0b9896b04360b8c33486670fee56ac0e682e527ca109c95f947c85cb05cc3e790d50e6a22045498261238d0b8e3d084e083e707cc387839a83e7099401e8067020a160c1dd83bd01ea01bc1da80ff1a1e29cc87c8099140607cc006848a83e705cc228865110ce06b2082c265007a019c1dd83bd01ea304403783b501fe343c3d493a7129624743a0870f058609d48f5872110a227740ad893e81eb1c1c40586c30f0634e450d403d80ce099401e84050a7e142408285830e9a07cc07a82e3157503d601e8405020a160c07a41f3880a1d3428480f503e61fdc38c853d033608a20f9c8a70cd1041668780ff05ca00f420285090a7e019c3e993a7129601bc132832105ea04140f9870f05c619aa0f9c90103e50c8601e84050a12099425c803d0a7e1014033806f01fe0c8438782c301de1e843cd8acb04750c863d4875d0e810b96b2b803c85c71c3c45380ee81eb422412e95d30a7900f6132803d13da1aec31f96c31af20b9412e403d80ce00f41ab87d315aa07440378c1104ca03fc68782e302d20c8425c896301ea0bd431583a3126903d612e8acb21020b24b8b82c301ea1ddc42992cc86431f4c0e887cf18221ea4539889f299a0c821abc06704ca00f41ab80992b524384a22435784ca019c01e825d0c36026201ec067182201bc13280ff007a18fc35d89ed2d861bc433a8471179900f601e806700de099407f8d0f05c64e9c4a8881f23d61c841be835705ea24e425cc325264641a4a4287cf15450d5e68780ff04ca01bc033803d05c60d5c38782c9058641a41af908901ea07e4573437d98c20e9c61b8c2d186621fc60a4357a74e252c48e8c1119f607cc39093230972210c13a815b16290b8e1718264807b09940338c1100de03fc687803d0c7e1aec4f687cd2d861bc4a668356807b019c13282e3182201bc07f8d0f0f52147c17a803d0f621f6c4a591eb166e249a01ed2d9264641a401e835f02d60df414289a486fb0b845ee837c8a3f019c13282e3182201bc07f8d0f0f52097410d851f0f621f6c4a5874105922c649378b8b0dc91d0667d8471124d186ead4817321c24ae4b0d826d065219a406985b88a3f099412e806705c6304403780ff1a1e4c8c83487b1007a1f6c334894b12a210241fb861b103e1d0459691eb19fa4a22171c707101627da033c26501fe0b8c1dd8067080a2d6c95e85090f3a1e843d2851f043e053400e826d2d9d019e17183c100de099417183b500ce1c3c16195e70c8a0e6c077406781fe099403780670b060b8c10f8855076a0eac2388cfb0f52097c3eb962f124e16544b58b4f25f620465828c6085c7099440884050a7e4af43ce87a10f4a03bc5338bdd047e4e5408b82e3043e5b3a533cb5d102309944088a670c7e1aecb618d7905cb0404172831294cf299c408caf510210d463348351007918aeb1785950c562d3a4b1c8770b2a2d3c37986f9170d204607f826500de019c5f09167043e2c84408462b926e258c3154811913e33ec3d4825f064358bc4ac859512360c82033c26501fe019c20285f31bc62d6c95e85090f3a1e843d2851f16de087c0a6801d10212dbe0338405257a1e84077853f04ca2dbc5ee823f272a045c17195a696df019c5aec405257a1e8412e8668966f277449cc67d10a1019e57a806705471c1c32a40678546168c2dd893900de099407f8d0f05ea019c67d87b111ee11c494449f78d86304cb0787a30f3630941b042a392720bd4037826501fe343c15183b508e2215467d80672bc90a8e49c80f700de099407f8d0f043e0a8c67d89f716430c94991953d213e00bc1af81f906cd0a8e38386c31826017c85282a295eb1c3c32a4a6784ba27b249cc80d00de0994533870f12720b0ca0f839b21122b4e07786452bcd299e69b806f04ca03fc6878cfb22ce0ed44fbc4710e41125645b849505be4ce488849638e2e24da49cc80d15a524b684492c6806f530c01b41c5ab3e258a033c1c50cfa019a480c325076a533447b879b27ad23de19283b52646427c55141f383e60d5e23895e483e70d5c0f9430f86e20c3a151c1511f8a3e4476b8f1305462aa2475c6690cd6229eb3a803c880f101c3b6447188e223ac1d3892c8e43097caf246b1864e1ac233ac7cd064a0ed49919493213e4f4c92b96d686af333c37b8b0483e7333c1b881f2806f028c1ab80368aab0ed4af3449395ea1992037c4af080a01ba20cc7a90f624e92208cb9f2c5d01be132841100de12bc32096ff08120fdc425809880df01bc249841903730f1c538406f8926106425784092dfe) (ReplayFast.packedGroup 6 0x6fc42643b38f520eca1fac7db12a2207c25541bfa9264c8c05181bf0181051e0a3884f0fa90eceaf2892707e909de1d7815b04ee0eca4a3c6370f721c6c1d286fb0f5a0c641d78279276224849d081af12de1774afd87fc927f192449f85df1bf6341c6f38df51b6237e442090fd075d24fe3248dd9124e25144b589212b2e216c4208c1f1836383468483af1b6524e662e8371169118ae3208b70866f1c7c630420791ba18ac19b86f7040d0cde46e87a90c56310437b8319193a329c06b8bbe840f0cdc10349358c761bdc40845a18c6e4e82095c12b0b420b4a492c05329c124461f5882692034b4495944fd89fa5794ac380be91ff146c47f452788ea149a47fd4f12a3d23ee520958716c112de36583a5096e2d7a381c3a50e06341a475c64106e5234e30088c18c3a4c2c6de48a78f5a4c6a34ac22d0d29228e331866500b608da44fc6c52145224669386fb0de631322a7c0210e2e26343aa8ac905ea1c442a74881856e49523c0c29f1941149e29387810bde57fc2e9460d8f9a183243fc1d110fe0e8c6188b3918460624614487f83a236e45bf8db1031236ca43bcb5119662f0c1378caa90eb1bfc17e877890cf1bfc39395648c3f01c45e1861f1942345c655812d01b1219665985e31785215665985df1941214ea31950a908704b465048319a0e04b45ec4647864a1f343238a2890372314a7b4819a3520f220c4c5df0f7618040c446bf864a10ec99183b50f9a41a4551461f874e0e7c5e19587190d07be867831d0f92201c85189bd0d7e07ba0c4c5130c3e431447f81892ae51f5e6b085df1aa50f566238c4f1aa2312a0bed5df21d24e141b180dd02f90d861ea81ef83de57646af95de83df0d8c1b081ef004d05e61de817906bd1ecea3182192a162fb23ccd4510f9e23da194c3292c51032623c85ef2562175c3ce87a10f4a07fc06483628e9b249c547896b1c2a36f4708426584560992390cdb91b7e01ac6d441178432045a381c3a5066a344c6868d091a321c6c98e46e592c234ec1d38c0e8d971b2c66983a11a751b2e1d2839f19e91ace28986a08d63285442046758e364ed2327c715116912ce6b1949d1aa901762fc805d0965193638192b108f2110a1f9c64f07e513f646995e483770c941da93232926028c0dd81bf06ce41a43e684fd0c8e27e231dcc3d06e22cea318c8fb18b918ae6408c45025a2eb21bbc37719a9186e3d8860121291836a69810d2bbd080e3818479213613d42af87a12cda4ac410195fe8b37598c9e8454f8122023416245379782318c6548bcf193d130600395e488ef038c456965c81bf037406f873c8267123409943f38e0611dc1f98a808887110c37342b389821e8415945318be22b1c03c451f8e0611cc2698a8087bf10941ef44f7889a114c73144e181c6193caa844c188f25662159c5fd08f20dccb5f81c315d20aca25ccb9316fa36b2258d3a71292411c3d892fb2c9219f2252c5ef0c16512a24acff10cf63e72245c4f70961100e05584032429027e23c808107a21e8404f43fd87fa339c1d48c0087fb0e841d18bca87272fa41fe93b303f62b2c8408a1b0e7a0e4a237cbc5168511a666c83a917e5114628c8bfb2e1a1f2c83a86b3006901062cd80408857119c13a86ec808313043058040880f1c4cb6943fd8d7a2b8a1fac96b126611bca9343c398ae0db4634439d8bfe216a0cec20f01c5065e0cb81d882e311a44928b34829b0674b1741178b5e17cc40687cf1122153c40d92c107ea05340178029021a0e74438860d022d05160b88144817f57b405f439b88162de20f2c01b03c90bfe38082fe851b193414642ef849e21920f5c1eb05dd0de6205837886fb1eec3cc43698df24b7a1abc7bb0d950c9e38784a486431aec460429f8b120a7a0f2c0d1139d035e2f3853080f3298403c409f813e079406b42ff81c2228a172c7bb0c7504960e7812484fb0c9c43a42278f72089a020c5ed00824b72132c1f7136908e61d3839f1765081e6538b09193907ce765861483e31c4cb2241698e2e07c20b0c80b25d10516309947c81ef03dca3780b50efa271c418412b8a3216840b9840505c6251a082c7b50f662bba07ad3a9158903be28c85a102c101be24881d8807b1e6c3d1836105c605ac11c403784ca03fc037803d006e18fc28486bb05be27b43e684052d861fdc10c80a301de43e435880f5042a340207ac3f70d260bfc2dc40ef8fee0fdc20287cd0c7e0854680869305fe16e4095820704ce0da201bc03d00de00dc20280ef0e1e0f0c5f2802b011a58c2077c037080a00f4a12806f0432028c2fd820d01cb146c3b6809b1755019e3d089112d4d00de07283c100de1f4c01e803704ca039431883b507561c3c03382c32e2e0c8413a821901de04140e840ef81fe343c9d3894b12a2226440f86a523de52ac63040e580de00f401b870f2b4203bc03382650fa603940b481d081cb01bc01b80ef061a00f438795a10aba051417a826501fe343c9d3894b12a2237440f88eb07d607cc07a87b12512039429a925d066a318433e8d5883e7099407780370e1e01bc01e95a102d323ac2f895f70209051603384b904c903be01e80370e1e0b0cb8b82c9014e01bc10c906904ca03bc84495a7041a07745d540ef828a05a408280ee82d31f3c3d18bc916cd0516142889307fa190c077403780de))) (q (ReplayFast.packedGroup 6 0x1c8c07243c7895e58c21b4c7cf0d262bf401a433582ee045c438826c81cb595c0724329878a0f1c1af906906110c863878645049219a2072c6bf0bda099420280e4861f24e46594309961a2c6214ad0fb15c211720ddc7b10f7632aa0d2ca0b2a42162c3a19096829b17bc1ed41178f9e0ca205fd3a71292411c4a8881f1c06288c575875280cf139c469404183a205442e0888700c603f4320864c801f010410f800e808f179c5e74041801e086400782a3017e2d843d8863b000e003c54186fb00ce011c020860b0a42045c94481290b06533c54840478bd600dc939863b15061bec003804708e20534af28691022d05362c18737029904a63d892890b061ea4493896b0e3619d46de89e1126e138c2ff83ab05ea24b2033c00f025202fc386800f0bea2a0c3d8800716ea053494584011522019c095c3f51021045e1878170817f003c10c80be818344dc11440bf801e087c05f40af815e006c029854a817f02fc00780c1022e05444438c5102520f3c0008bc3012e3252094c5a30949030605f800f0f660304151880f16a232ac3c08bc281e71c1c91140c1801e088410885f3008e03041dd80e307e22d6a060c211080a2d6c95e8027045102fe423800e80cf1c34320869c80c719243998f14808f49ec38088f6801f011c00780c1001e03cc03185df017e011c2c887cf000e10bc9d3894b11ba14bc03388bb1269019e003806680c7018c02380c12c5d03ce02380c1127102fe0078063008e02fc060c5ab03760b4c01b40bf800e18ec2088a830df6019e47d95e480c7011c9048de3105600dc03185fb052a015c9398a46801f030400785dd29fd003e02380670182042c04c800701e61b0c00784ab017e0f2c67c95e481e7011c03380c10216026400380f3274e252c48e800f09561ec41e58309199e31843899289162a18dc36982752646085423840f3808e019c060810b0132001c3d4812901e6003c25583cb274e252c10a892a8183019c0d28047025632c40608099000e0c8466586fb09f90c860948c490df65792095c12b00ce0696b2b821513a904ae02380c10132019c003812b18861ec43ed894b12922374823928b07aa1bec10a85368257011c06088fb01e504a61d2833516c503ce04c84c08183595c033c047000e227c49c8a2d274e252c4a988dd1206019c541880b0d8610bc38386db001e0c8401b962f0b8243942ef852f1a16293c27189de80cf28b400393a71292411c4a8881f0f6224e431d86fb00ce5154944962f080a03cc0608a9081e7549c30c8dbc80cf18ec37d8a2d000e4e9c4a49047129624e43d483a500ce2a443e6928b087618c2060c6bb1532209c3f984b11021019e6a88c5a80c71f3c0944047913e32cc095804700ce1f3c03181730b560b4c25582e31825018e09580471016019c3e7889f18a21b0c38380f30dbe018c6a483690d964c8c3cc81a501810da637e8a6b12be2174a0d8bed110e52da031cc511942018c37e8c9480c70e9436d870710160da4a0d8b8902a2221c05a806316710da63d6895f11c611542c992ab04822db2079c53f0a3220ac2ce927320ea03ca095c89f19661774033889f0bbe378c6504047913e32cc44f804718c904a641b812a808f227c03387ad008e15ec1b48129030a12dc4af885d18a2325410a8ca1115e2f0a094c89f18a20e941b48ca1008e15ec0338cbf16a2164c22a812907ba09041f58509095e32e43cc8cbd128e321a1b4c72300cd011e44f880f113e019c0dd8c51074a482465083450f5a2564484904712be238c9458cbf16a232e451a859308aa539c95587b90e36278412080470f26145428b8785132e1aac34041bb88024a2c38687cf02e616ac17182d30cd1019e44f836900ce08540dd406786d2019c44f842f001e0c847dd436980ce202c44f83690d861c1c36d810b001e12ac2328def1ba6358c686941b186202d4096809700021544681849302d62992232c215001e042c53587070d86202c2328cd31ab612cc6a48b1317d9119600784ab079654cc23244ab8db61b0c3958d7929f618fc939872d0b72038c133816e88cb042c30f43098e0e1b0c405877b0ef20c24370816f14350f2e36d87070d86202c1e586410d2a272c0b78a1b10e9003e38386c3101613fc945840112fe158c8d987790ec6209c3d0879b001e037cb4c8b1e82171c1c361898f0216588455e436980ce202c44f8cab19661b0c2178707064207446b488dd0c8d0c962e081d102a2221c1158f108643549429f898f24e61e6c0be41bb903601c2033c1bb00ce227c65987e90fde595c0388fbb2b0e4a2c2008203127d06ee44f8cb3113e06ec2bd8dd92516100410141bb8376227c9458067064229ac65f8cab18ca314468b8c950c020e941b44321a5161aec31f87cd080a04f42da8a8d161e424c19087f70f4a10a438c8ae122d6119441d94d28377227c033965718ca1c0c2554067913e203c659832510aa1f5444f84051966203c1928cab0bc232fc4328cb918ca32540dd80671aa24aec25f8c8712d60904090888909e5203e65f86fb18a10c964268325101d213635f86ca901f29ac4af88e30c8f32ac5a88c6529063282192c80f0d960c9499183b511ee2a8c3239068901f12ac3eac7cd11fe2a32255ccbf195632e44538c6484ef1c7c37b885a837f172c0ad827710d243da05fc0bf101e) (q (ReplayFast.packedGroup 6 0x1ac129824b007a01040a183e1080a04ac0b78701002d05be3d88ce30eba029a0abc027001601ac0b781a102ee160c0ab87f30fee19743308b8d15120ef41da838f02f2087c0d38b2f23b1055e0d08177017e002c020803d02de009c035825304960c740dc8017034604c410788b3043e0e0415087af02ae00fe1da803f03360d7a0abc41b02ad005e12580410c82005c0958106837306840bb816f004e002c035824b007a0fdc09f81a38caa07420d0c027001601ac129824b00821c1c36d880b0d8634945c68a89006204c4089810f07760ef41da90a1040a286c66f8539093905de05f803d02de002c0358027063a05dc3f987f70e022e3454483bd076a0e3c0bc821f06c2235c597879d198505e61c08baa82ef195448b80c882af245c2bd864902ae2a545d5896b0fea2e347db8a88802f094c09888b30cc6092c00b8cee82df10140b7858325d905be005806b04a6009c09c8d25017e00f412583e129ee0322095c31d076a00fc5514107818234f460540c9992a32fc65c8cab00ce32ca05fc027001601ac125803d00821c3420080bf0192041c095416b9a0a2b42095c70d04a6092c020831d12d208144c885630f62001c4ec949303a203044ea80a6819302fc200870d004e002c035824b007a0104064810784b604fc10785268193094c18e8969040a26442b1870d049601044ec94930b82074443f80c10e661924719893f1965030660586950acd02fe200870d004e002c0358253049601040a1839b06f217e422989250969029e3ed894d0f5210b4448894280d748c40054041849e48c201ec00b004e1f240f5831d2c9a0d82013d0cf001500963cd82e2801f19249d2400b80162bd400740178d7659fc36183df0c5a4aca005c00b042a005a005c025001e1c3c00593ef04fa009c31f88a2804f4fbc38780270cd6198c1288062804f10241fb83350b71002e007889f061e009400b86bb0d8600f4190802704a2194c005884b08465394615846708f6059414a86ab0b06010464a806b197d01065418a9113ce2042005c251064202b427b949b087a002c0bb86290069009e09583b5004d00f6012865108120fdc425402786421c3c3348041014e018a012c017042a003c38780250f9a18fc4f686bb049200f2012c00f002e00941e28a70804b1c3c0dc820d2112009c0ee8bab0f3a1e8401280c0804f0b14834835f03fe009c0f340418e1e0f1a01fd0692bb20e5200bc00f002e00763618ae2802f003c387801d017e007431f8017001e1c3c4f68a9904a20fdc064401d802e00fc00e80330c8a212a01fc041002e1f3c007870f007e05e408381730e6a0ca410d8a9308ed041e007870f0082005c01f81790f9e54a40838acb23520a64184416582ca1922083c017001e1c3c020803f022e16e4083825100c600d42118c2a82cb2a0c38d8a90820f1c3c257812b0aaa041a020c017001e100494583210082018c064847529c90326349823680c71e8432183688083094403183b50255005e007870f002e010405fc24913d9010600b863f0f9a003c38786bb13da00f613e82510541005e007870f002e00cc01e803f0c860fdc00f8031008202fc064855501cb0f7c67740c9801e005c1fb870f006600f401f80410436190c05f80e50cd20ac40b780312b4e422406440e5a92654a414080f108f6108460440c9839a2eaa05fc16f020e0c241af95a7115a068c835842113ae117201ec00f0e1e005c1fb86430cd200f415b8628807b005c0198031003e4c8c17c401782ca003c020803d01ca59344ea80c9017e0ed41dd83ab0e1e00fc0b7821b020e038c13a85550c82209c25780170d56094434980fd054211f43d785db256606bc38981a082cb003c07280412c9a275401e80c9017e16e40b2855504ea1c3c01f89c30f5e05ac39a9655076a0eec1d5816f14d6086c00b80e308fa176c95981af0e26068400386e5192a32fc6598cab0df219ba0d0c1a10132439a0d0c6e517fa0e1c63d872082cb1c3c083c3c106110326b268a6b0e1e007412493ef064200dc61086ab050a0a1c3b086e50c9258cc164892705ea24cc3aa8ddd1c1a19bc70a40bf8e1e00fc1af816b006a16e4128812a807f41a413680cd060a2c6201ec00f0e1e1004190803d077a0eec10185ef0aaa4cdc270403d801e100419080e500821c3c14d812b04a21a4c01a803d02d6198c1b1835f0f5e06845c69069270a4e44ada80090fea4c8c06e80e1058a10c430a8095007e5aa40d6403f82d60d7c83482570d5608a408384012c9a06141a2858308a606a435488c708ce06bc01f88511962275405f80c90fb6252c300885703aa309a064c6011c1902fe84a86491ada29bc78b403f93aa02fc01f874f0c921f6c4a9890313be212406495e4807f40c48048f711cf640542a984c7007d02fe53580bf10920324944874d183e089c60d40bf89d213940b280bf212a1924801416582ca02fe3008cab017e0fd46534165a12a19247bd81651f9104ae190870f06a103263798745185a31840968dea81574fbc01a82510a95018e387801d04a2103c05583c68083039444f81d1061e0104031800715062a449d3871b12a2548440f834f1915018e1878cab0c020c92020c00f113e06ec07281d10b82054438784010642032444380410806018a064c00715062a4438d90490bfe03242f7812a81cb) (ReplayFast.packedGroup 6 0x2ce38380f5104e111c01690b128d60344285803f0c82263c225805b07b2024c05980c111f203f4150867906f604142ea87f501da29743b582c516d503b60a980e9a6c21dea060c82728d602cc494822d035a07445ab8013167d02ce02d83d90c82024c383959f0a5a00d4532934b045e082c66f403f80b64e3c93482490a6100b6285870701ea19044c78827088e112c219946b00b6133406886c901261cfc3ce812b287604c40178225045e092c1248a5d19be02cc38987290ed606f453281f7005900f6b568142805b1e740de80932a0a1ddc2bc87d10fa615e423888792632050c016803d007e31b41d68c7c807b00b40d980c1007a1ad41688913122a4484441827f060203a41bf80ed1c75050e5a18b49167600945a34131886650ec3ce850b088e133404988f9026217543fa89cb0eee15e48a687d08263071c08a8a1b0af2272c40187d0825743ac116827311f24f34b0187f5198220d2083c3ad16fd04163d39075023623e207aca7916061b72068c5c30ede03443b38ede81a31c1c405877a819325e432092d481833f94734969d1d9d02fe117829126c2395c39486ff0ef5029e3fd8396811f398ca0684e309fe119c3278d9e80a7100425786410ac64a2c386855f23ee4acc06784f50a3e12b4029943080e3161430085df261a2102035cd2b000e0dac63b4063868e2dda020c56f0ad241d201fc5890b1a326201ecef31cce061c799402d9dfe063c0ca818b1ca5009e637815f1945009637e866e803312342a0401789a61cea005c5f11755001e005821f001600644e88019002e433c090800b07ae593486880071cba0c740108c0d135e342c9458511136e3044afb87f7153200940138acd0c5e4e9c410852e804f303457f8b110b4e2b92012d28b0d765bfc06a80d3018e024c39c83130a1e517c21a86888033005c867812100160f5cb2690d1000e397401080d501a603440638093011a0244015808f10464f9460686152dfe26bc00c873d2c561b0c2ed8735033e3b5c3668b30803330340108029003200ac52c8025020a57dc17c85dd02d500966068aff15ca01c420d80d8802f009400b8007004e5bfc06a80d30e7222da00bc00700160094013821f002d009e00c802b27665caa00bc00b042a00943428007004e3034535808f29265bfc01089d5005a4e9c4a5928b002e1d04af2971710a2277417a867c805b2a1457f89ef007a1acc5724027a76e001a012c00b000e023ca4980d501a60344063801900564f9401687cf02e6087cad480250e6a4edc45885f1004e4ecc12a8c12804f16b4b7f8029003200ac0aa80270b5615f40d682f9088a10e4b428036804f29ac372802707825c5a016c00700160064015802d27664c0412a803f0a06010201fc007003200ac9d982550a7e4c04b7f808f2926085401f4041806e28da01fcc0d138200844ea8a37020a1f6caf2894b040e29ea016c00b043e001c005808f2926227c9db82152dfe30344ea802d002e17bc72f403dae362c9a016c021005a286408292891092277411c8d932a4100b658b86e5150a2bfc59388a71621009e52c8b17156a2c8c5888a5b15ca192431b82790bbe4e82005c0072dfe03540698029004e18fc342800b063a433c35d802d2966255439c88d70e0e202c992402d800e009c342800b063a342c8678019005a0864482402d8d0a001c00580d501a200a430a802d27aa235a016c0070d0a166c0054027800e031c01680290032009c888803d101a086446b85af0be610143fc8de3090a476201ec027000e26bcb7f80d50052034406380d327ca0c741b395d5075600ac0f79231011e524c01e803f008227d43d880212796282450f8a130dee24f2020cb17156a2c8c52d8b1115ca1ee41d086f70e3e1eac2ef93a4807f001c9eb859d0ca628dc01080930122261c9e58a1f0b2e1b3201ec00701aa034406380d327ca023c04993e70c2a1cd42ed4027800e227c0054017a75203d437a8b1c801727f44c38371146d001e00b8007001618fc2619230802f002c003923105b6092c03184c2800f002c91882db219e005c0988d2500160b6c00390cf002e04c432592310f9a092c35d85b90a5a209c212940b128209a45028a20802f001c005831d219e183413382db0f9a081415040078342002c00b90d124620c74867813502fa00f400387c90f5e1e6c09080572cc600fc31e8041049604ac013806b0432157467d87db12a2207c4a588dd25121a941d08c8080d71c04083403d802e002c868966324620c74867813502fa1f2401f80571a4a00f201fc21903a100f6005801721a2598c867923100ae0c7409a817d0f9218f4125802704323eec06440278e1a167c0f0401782ae001c013800b00d6094c00b87070db6202c3618d25171a00c40988a8907560eec1de8a1b0ef2293c389858321cd005e005803d02ae1ec400380bf004e01ac12581210082050c00b87f30e021974330829704be4c8c01f821f02dd00fe3d88b2f034e2bc405340178286002c01e81570f62001c05f802700d6092c0908041018204c458085b9002e087c01f816f9a2e05aa01fc31d007d05ae67d95e50fb6254440f894b123a23744a687a902d60ccc5e983fd0a8a3dfc29a40c18f62001c1258041063a25a4102812b018233ec12f80a7157214141e681d12b360e84094414382ae001c05f80270016))))) (q (q (q (ReplayFast.packedGroup 6 0x19dc80a401789ce122400b800083833ee47be90331db60d342448d7c837b00541ad83c3230226620ddc547197232b400a835b0786139c16e411781de112c0188029005e013436d8303009e22a493940efa1f601fc0b6802f0b56002408b88270a4a0ad4026941d035249ccb42870f15c618d43cd8e811e062a4c209843f0bfe03bc3d880150e660d6c0dc8e791f723df44b6834d121a19fc63841b98e361c5c65a40ef809a06a49398ae3005200bcb428635006203bc5358009022e06e40028cbd18ee32fc6508c95100a179413a8981001d06e60d4927315c629ac018802922e2260410f8023001f32f46328c77197e321c379839f001d06a60188029005e22a20d1c65f08c505460a8814f00ae41ea0d0c833062505964e984b282b306a48e4411182b2558a055c24128d5008e2ae8007022227540b2829b034604dc00385bd00461774a7f836d0155008e38680230c7a10041c0897d0c8611d444a83e8815727540b2829b026e1f5c4dc83ad01560c6c0d08c60834721542ae85dd0e1a4baa0d0c279033f1c5c3f587ef07060e3444e878d12e64bea0cdc00718ed05964ea855d0016350a055c8eb0e2602aa0b0c0fd2b6200d209bc2b30145044663585df18dd02b612482511a7d02ae3de87ef075a1ffc4b588992d6611ac8aa408f8a5a03fa03ccadd00e6190403d828f081e01e200bca6f1ad9002e05685fd0336002c0b080ab04a2092432f940d042a06840f3801700620f940cf40178bfa02b400b819b01560944124800b0cbe503473184cd041a22b454e821701c606840f382e905d6086410a865302c21aac01a81110226043409b8ac7029a2eaca7f959f1aca10742b0816503462bb473184e3281a119c65c8637116a023c4398b5683470c3c5768d9d175237e42c98b56834318a4507419f89ee4fea055c5fd01561a7a0b0c19b0d9d02ae38792228017066c00b80ad0bfa1c3c9f788170156002c00d81612c61066e049819e801717f4387800b24462a72005c215041a205c055821904a24fbc17780170bfa1c3c13a819b05d20bb4b2883db033e03f40e08ac7001617fc08b949b0936198c31a8aed197a32fc4028c76833f1004a06419b847a058689b8892802f17f4056870f23225bfc0b0928b2446085c1068a9d0506038c2398fbf002e4aca0cad5f31631063e3618a1b0605003e3de83ad001d062e0a484be830f025c37e943c82ff1b0c515417d9316253a0bccbff025a36220bbc601253a21020b7ccab06da316a0b5c4f109d9055e459970e8287127c21385a308c504c64188cd28257086c07841198886174a076c85328c62fb2075c64101420a24257807b06a5034612780fe81670eb41c640758d860092016cc77244a3192012c02d004a390201ec251049200d2012c0250b9253fa012c707007a1994012803d8e0e50b43d086412ae20f9c24e40258e0e50b4059802d01262a5c02d80ed0e2613643b4848101a2506cb298b251466152403a802514ea00b41818707285a016c31183eb04820bd4059803d0a8e1e2c075810796a22ca459d816b168503ae436939126c20fac15c824105ea07e460e819307f2041c21a812101d604640b740eb83d24dbc7a88ea91e4a3cbc7a580eb097a0b54131403d90da0c0c15c86db27221c1c39f8a4f0b0617043e981f925fe1e7c01e833f024204c41f681530256390c7108ea9031a050a098cb69020e1ad448c882d02324dbc7298ea9007223ba08cc18d069a3982083cf53031a39b201ec55108e2064c01e40758db628cc383884b21460f2c61a4025812603b426c85490e0e1da4b2986db005a50b42408a33283602cc59280d10e262a5c02d83eb004a092c45480930e0e50b401680b3152e0fac02d80ed0e261da4068941b2ca613642408b25086e171c51986db0a9200942968bef06f60c0c9c882e70c460ae4233886d020e01d43c58777067e048408c83ed02a604ac098853511c22394465885f092e076437e8bc682632fcc6c08d7f03b2215c6b4412b82ae04ac5f9809719b104ae29a88dd11fa57f424883dc82330eb409881190256025c6d18da50d623682095cceb19d21ac46764075a7220ae41f5824105ea1f440ba8cc9024205bc1d6813100ea04ac6798c0e82df0fb40378bf31b1233646b8816b8f520aba037c53511ca237442f88fd02d60f74237957f0dfa277c0378bc682d72ffc67294b71af9041e2c186b929a2041c031c063068e36242c98d96820f0eb425c8565020d04c61a58ea2804b0c0c9c886230572090417a92730aa204c43c59319149e21b40bf8583004a04941d68d2f1a6201c469941259a46347c0388d20804b11c40128001024a054c5aa8245092205540abcbf7012e33720aac7ad0cde11546bf41258f8e0c5c1d68339111a238c29a8dad0c0236aa012c7ad08e22aa40aa83ad024a30046038025180905563d681530dfa055433782af17e905563b88d8082a735cc6ba86b11ae104c62a882b9041e2bb44438c85000104ae2508ce48233301460186b1180d03b6383802d298103462e18ede816700b440492e70e0e17ac911402d8a0e001c38380f5104e111c21980d1005a532c049870701ea1904a35882707b2016c01681190166111c22580ed021a1d6c2e394fe81db209ca35805b0c8203b208cc38106f503b60768625018103b63d38119030654ba060c2310b31) (q (ReplayFast.packedGroup 6 0x91c3e8804b025f04bc09bd5e12d1904be2d7814b1976069c01991d912ea08cc0b3404ba0c60dbc10c836b18ca001c2e68cab156e047c6508513024e3abc2c4937d11b617fc82388e70ab217ac209812f2d52053c0a88059190e27ac65f804b0ae504be77686771db9047e08f836f1785047e0038bb081df001c61f40df800e5bc206dc8b9006d0206320808104920944b80847f006902ce1f58cfe80ff17fc298407d85020edc1cc406d8e1a002cad0813680d3101467f405f800e0d6a027c6f30e2e4daa024c6c113ca1e6c2b1402b800e2bb2014c1b92341005e83d92d30a5a043ca84400f8dee09e418d80b2801b0024116800d000e1d42006c009000e51e2004c997006e50740068c510012340c00784470605003ea0e8997006e0024001946b1a0635e4383840907ee003c0068c51182628dc4598645002e10cc581850b10d613ec9498175022a0c1c8e388a509525b1200bca3708c6109c8ba87f5002e1df44978306802f1da48bd82c2801f141c2d18809002d00364cb8037283a3254004853f194217943d58d030812304c51b88b328d632f46bc8cb90c6a003c006401780be5b748ba400f946e0e941d48c6506822f0a006c71f0f72325437a938b10b64e841d585ff04f20094b8881cb190d00264cb8037283a325400b866b0fee378c65085e50f56199c32287a30f4251ac65e8cbf001e32e438a863700123144006963301b606bc014806909de29049d58c86805300dc33387a3190a2f0c3f2833d18c9005ea0e8997006e51ac65e8cbf001e32e438a86370012314464a800d07d6102420283f719421eac00b8bc3197e058c2339245130a32ca00bc521006e51ac65e878f0be222cc06d884b035e070c63b8a9f190d003ea0e8997006e00343e588b70a120b7c31f82b505e20fdc29088d504f50026a0e8997006e0034a3593ef281e5b0c38783eb081210142dc863f19720024007878f1841003e04a963304ea32f465f8c951942056c2f28923119a125c24c846709ce491465940098e1e4fbcb61863f006e32e4a3596332d8a0b1cb1882f504ea32f465f8c9502b61c54490891d12de24cc3ab8dbd09ce17fc4748cb2800750740018997006e0024007800d812202340c08021011a02449ca800d14b5003e0048003132e00dca35941d002e199c3358509281e1e8c32186450fee0cf46f18a6b0052328464a85e501f61e6c3d080072222006c8df800f12f255c42c0400f8f4600ac003800e80573334ac492452d8100a6a0e8003002e19ac33387a3067a1fdc6f18a6b000e14244cb8037001251ac03e8355034e085448b82bb001d005e00380090006265c01b946b283a112c21c8409089e00a438780490056087c88a85792ce2005c12e96af116e32e4138864901dd005e001946b132e113c21c8409001200a4387941d005601fc1fb91150af259c410a81a70fee101418982e117ba4cb44c082b5002e150a015c0fb009d00a62278439000e000c33288451d0100260018d03182610e4204844f1d020024459816d0db64442004c003132e00dca0e8a368007002402682b5000600ac08f80030e0e00a400482b5009a22cc1ac891f1a4a2a5c117844b0872113c36d911105a6037c0a2806c81bf202c06f8539027d047e00187070052013408f88b3152e112ca60411f8006002415a804d0057031c88893b302ad000e00482b5009a43ec2d5802b0872000c0ab9717023e5adc0b98734823f1f741e09542800700ac330865907ee101420090fb0052002415a941d0b7200f42968003045e1ba42d5807f089610e408f804d222a0b4c2bc87b10bfe087c0de812e823f1ba49c7804d001232e4324911505a615e4b38821f01df06ec08f4003805600a42dc822f0cc2196400482b501de0bcc00140ef805200ac2dc8231045e0e540048405283a0fdc2968a6b21f6100401e86610cb210e41f585ab056a03bc2bd86cb19721c4c02687b9043e4454011839d0af103be118822f072a4384535835b0786000c39982ff08ce087c10a899908e2264a015d0fb00120ad4077804d001200ac0ab824f2d0a1e8c86a95ef0fb9055e01582551cba0b343ee40efa1f600a4026815701de10fc03f85ab000e05ac10f850e82d7134409fd1bf0af103bea0e804d00120ad487d807f104e00a40ab88b306b2198c3fb8de30b56116c213842312f200d4296804101de1e742e940ef8fe61fdc0268035008218cc83a856d025e03bc0ce412f804629ac67d8cb9162a00544938933000e32b41ad83c303720d3a077c02314d6013401a823119f6002407783650516003a08fc1c1204d03be011804d006a08c4004801506ca0a2c10a847106b60ecc4cc402981de045c32c8661080a100400482b5283a43ec2278439089614940188029005e00240b6807f2d6e51f4a9c879f023e043c097813f0aa249bc0ee96710e6605ac7d081e10c92070410f81ba83c300540ec835b07861c6c2448eda82d705ac65c41dd8886135c30988ad01c60a0c58c416b82d6087c0ee416b802a5174346816b18e10776399835b0212541c1bb411f8872113c0b695390f3e51f4292804d0012047c2e78443002d07667d690330cf6404a0ddccb3192a07442738cbe802f1ccc0b6843928fa149422795390f3e047c2e787af0bfe5adc22581a9043e08543af81bb1f4206f432481c11966325400b81d19f5e) (ReplayFast.packedGroup 6 0xb441980f3197e041c24186f909ce0434628801f023e32141d4939f268a21740cb401f830a00b4419800701e632fc08386f909ce04346288e3f023a18f46888ca1006600c400f83f701c211b454c8cab1972131433a88c1074217fc9578c86821b1eac0c280f3197e041c2738483005a20cc650811d161e10146428cb9282a1c6ca628e251c46134c565873a820f061400380f3197e041c3d58789192a328494592091972338c55b865b1955041e0838185005a001c4198e3f18a232541d483a1023e321c31e8bf101460a341f94107800e03cc08386ab0d7631dc0c28007197e00b44198cb90e361ee471f880f192a251498d93a510b6243c65583490bfe13142e592b11979041e0c2800701e632fc01688331c7e4f24129824b101e3254493928b0582205c47e896b19720c8c31e8aad10ee36f419f89910bfe4dd2079c185005a001c4198e3f0d862fbc9e4833f04a634940908c51026a04e408f8ca107521eac0c386df1929003e3c3800e81bf0e8413c831b0f8218dc38a83af29ea0e3205ec00d009602f406c836f19650366003957f174902f600680bd06d6012c5a440bd817a012c62e40bd80962d24006804b14a22794403906f16ca42e4656879d0f3e1e6c2d9824119460cfc0118c9902421eac9de88e111b6237c43e9047143e0a944d18c49191a02f476f87070be2115c5dd82f517b502f665889eb0d1631fc05e8bba80df001cabf40678b66008a006c04b000e00346374063823a047a02dc58d0c02494a00bc94f12cd003602d8007054a38fc00688170c7a005c02cc80b02fd005e02d8007054a38fc00682c106460cfc08780670096205c4cb825304962ab4031863d0802209c00b83ed00b2047c94580df00de03bc300826f024e23f46c48dd91f4d01be200870d009643c456580050b624dd2006c06700b6001c1528e3f009603cc06c84c5001a0ad4083806300de2fbc086406f81be016c03380f301b201bc003804b054a38fc262810700c600241258253001a0ad419f810d0db6247c09a810f02b2088c0fd80252e210436003860718ee31c45f18c7480df001c1528e3f098a041c0048253000615dc19f8121024a04d40868059023e001c0258063054a2e7409783eb026e55dc5c7806e826f018c6728d89075201ba097c00719fe31da092c0090496000c2dc8bf90a59041e004824b0b3a19b206cc06700b6001c1528e3f01be0164025958b0b9a03bc30080d90b1a047420295550756041c0a581391166263c33187f304ba08fc40c4107867e0d0c1918bde81b303bc00380630b82036409083430026094c8fa40f3800e11bc6be40d9800e03ccabb80d9187d03ce0038ce51b12036637e818901b103be0038c6c80cf016c00382a51c7e037c0258a5113ca201c83781eb283a2d943cf879b0b060904129824b067e04844d180670e0e4a8448f92d508ae04d41f5844705ea52ec389815301de336c6bf8bf50dfa0c2a077cd6900e221ec5f9846917ae3362033c121000e181c03385a718d9016e06f8059025e016c0168a5113ca41bc0f5941d0f36160c22392d5020d016e016812f01be0164025800713ca201c83781eb283a1e6c2c1813715c6304c96a94bb25ce1b6c120805b07d60fdc38980ef01e60f040ef8623172a054c09286fd02a904de8378583283a07ac528812f01be0164083c007026e019c0c481071a41019e6b88d871b06019c6bf4137800e04dc09f810718d504fe68e89b11a51041e003810718d904de3d587ad1a3d04be38684010cc61e6c4f2802c824f143400a9094820f164c30090c9290503860c4897a81bf012c01180590bc2178c06f80e10b6641ba070c0230bc61784003811f1afa062c01640df80b21f4c1b8811f000e04740a38d1c80d716143d5897a80b3001c59f404b809600848318b508097008410c80070f521f4c406804b0f62167c15280ff08de38fc1208b330496531412983e12aee05c402c85c51676041c1d480970dfa057417a8fa712be061c1e48d3712d6217409083ab169e20044f092d303aa106417b8749168206c426581b71d8d01660038021167d012e3e9802101bd011613c819f2711008602285a5004200b60038aed0059008602280070b46008419f8343064643ec009821102f5008602285a3101a016487d804b173a0084108822100d622ac431406b81c2050a02cd07b10c5012e003910a808b01642c1804520c60864035812f0096047c0038c7719562adc65087c30a263abc9be88db0bfe239c2ac85eb0826105419f833d2d522b0202cc04520c6086403580070b9a04bc08f8c7719562adc65087c30a26049c757858926fa3ba446d85ff11ce15642f596a90826053c0d3805908c10116831821900d6001c2e6812f0b5e04dc0d3814505f6008411080452a2a2dd455b8c85027d05160c88199026e16bc51b804521e238e49778c8480d704bc831806b06d6319209fc60f1d6101ae0979063000e01aa097c00715da04bc1b7821920c6047c003813f024e31aa097c36f000e00ac636858f0289012e0259063000e04bc576806a828b17cc2d792c90c06069c17d413fa0c6086408f80070f5255dc2f3859f054a31a461f8b8f030d04be0038b7b20c608643e8804b023e04bc09f957718da144c2cf82a518d230fc37e8b8f072104fe831819b0097418c003836b06de32e469a8c65146e))) (q (ReplayFast.packedGroup 6 0x25ac30e87fd0e8601aa0b8c8dd1f4e4974378905882ab178c3008189034904a61d1871b1aa225b44b8894d120604a4137807102aa2e24b2b8dc882ab1c6c6a88971120601c413781eb02ce2e02094c7bb0b1606243ed40e18c8221bc3158c2f032902f6405870702a64ad2054c8030d820382030c80b01c10136468803680770eb4aad402b805601340308b5100762cf40688b3b07525baa01dc02b009a0e9c1d28b29167620342fb941e805702a40308b5100762d1c02682a30c2e261c00380bd00561aec07f825304962f541f08586815301845a8803b009a185c4c38007017a00ac35d80ff063e094c12587d10ca60a82030c137009900ee026803b168a42e403080a9168617945a8804d0546030c30b80bd0d561aec0948b4a8153167c026406196a2013415180c30df62cec068802c809b0184362804d00c2201c3f0879b13450136054873f1692320c026858302aa008c0308171168e234c0a1817716962d343898827086a1f12054c06101862d24026812f0f162d1a026c15500462d140308b49009a030c38394d110061b045a387df0a2616143cd8d690cc6237497a404d80c2013486b873f1692320c0aa8b4502e22d1c2c2802311a62d2a026cb4902aa2d140b88b470b0a1cfc03090d70d8a230c2008997102e00a4399860123b240dc02680a9222105c685c806082ab07ac030c17100c21c8c671406182e22d443d8802b00c201a4942406182e22d245a887a9130e03fc068824b04a62cec246811d165215c4392815516862d3420580612881055659d89870ae21c945a18b4d06ba05520b8cb5102e600dc5a18ba100462d243d48987000e00ac068824b02e22cec5a386fd0ea22d2c0ba8bef02f60cfc090813516520ea40c341758186320cab7417396a22e8401187a90f62001c01580d12516100459d8b4b19fe1b7c3ed80c317aa2534345927f16520eac2a6417196a22d242a38ce302e6008c0b8840119fe186a0b8cb5102e61ea44c38b43006e05d41f5865f07ee05c446f802b001a18f406885c501d22cea0bacb51006e2d0c2a38b4902e617043da8ce319fe1f6c4a5895311ba240c0b8817507de030a0bad4fb0d864b5432191d91142013476b9111091e142c8154173809e58520b8cb49168a008c2899494825f030c36087070b06200c98081eb0092008ca8d812f16ca2dec120817b049e092c12987e125d600c44e2879b03022a5c17a83eb088e1de43898d690d6221ec6448c4517b62eda097d51b0b7e4c0409781eb004616fc2c187bf03d621e498086c10e0e200c6b4817102e62d141b58c6a82e72374289948324ba2cfc1f58317117e4b520b8c6010d821c1c4018c53167a316403885130e2642fc430412f98e2317c1b58b4a818701746318007032231d465f836b169e030c02e8c63032207ac65f40c38b5a32a40b98cb1025e2f042f180c302424c4464f412f800e31d410a812f169d057e0af8cbe8187001c0af8cbf018617b463a80c300ba318c1b58b4f0b6e50ac4d440c380ba030c0ba415f80ba017a061c167000e030c63a412f80ba0dac631405d80ba32fc0038c750d8a07ac98c80c3993e057c5a7405d800e030c654812f00d204740b98cb10b161ec402e87da825f030c6548c9f0a2605cc63a8cb10b161f4c3008a2f02e22d3c07f824b04a622a41fb8cff029d030e3e9833102e632c4517812f178205c42f18b4f07ae030c07f903f049613141298a4b1152190c21183f707d233fcaf28475188504be10a812e81035bfc040419f8dbe074a010d5ef0041044620f8110833b001cac94199800e11ba0cbc0072aed064600394a4828b38f40a2402f805e07920c5c05f1ad905a637981688313162c1be41818fee115a0bfc5312b4905ee1298d2482e705cc10f8b4e82eb017c65f4173826e05c60c2812f197d01760688c4f01fe092c12987a9178228bc4a680e919261c34205815508ea01720afd0b9195216240af87c302e2144c46d88e70aae180409b8cb082e342e4654951b100e3abc5e0941b0e021b14014906300e232c20b6c0072ab105ae37c84e70eb10386070946a82cf1b1498c4163800e26620acc15d0856058a0abc3f71531055620585f9091a2b6a0a9c6ff2835020604080ea829f1a641a5935c80c3052403040e9875203a20a3d319017905162fc824c82871c5c0bb404f809e16cc2da8b50809f16d40279501025d04fe95d8036825f001c22440d9890600da027c5af0b6616d406c85b50b061ec402780690fb62524823812f027e048c6a88b8725162e9a09fc4050b3a16d42c18b83173617e4386928b07ea2e62097c4050b061ec403487db1292411c027859d0b6a209c35d8b470c8254846a8871306e62e12027c6f90b06139cab785e10b3a16d42028cff212e013c3008b9b025e2e6209bc6c520c504be35d8826824f4ecc00385bc821b57c433241078b76012a079c6430cd103a62f486fd1285038637f80e914b9037e85a93cc80c700bc60b401f845e007a019d1cb2bfd00863fd8394803f0a4ca9e8fd0801f06140168833003e1fcc383870d0e0232fc0cd8c51192a32f438b8033004202f42f084e7001e321c83d89db0146531440c9081190a5a5c5708ed4801f0c6c1d0800f27b900ce3808cbd1066314437886ab0d76197465c907b01be321a00fc65519660614016801f0bc6018c011401f830a) (q (ReplayFast.packedGroup 6 0x1c1c37391f700a2455c409880b0eca0f2200fc067017a1c1c40580a901be1b7c01b86c3003d037e03380150e0e022c04280891f863b2435b86df0efd02a66e0819e8143019c53f836d154101c64a5894d000e226442b80670142034405488cf00e2297a054c70f00ce034404380851566298c4058385283602a455340a1913221ec03387a901422acc51f880b0e0e506c4e480e90dbe2a92050c067014203fc12080df00e228f206fc087010a02241d08389055a0a9c18d86fd05ea2a84545880b0d8646ca050c8cf010e28e4ae88a5e80db001c0364071810e022493c406d80ce01b414d894b00f2294c39f8949208e020c06880710e2603d46308a5f0076298c05080df01d65c040ab803c81eb019c1b68a0081bf1ccc06dc289013e0382038c0db00da0a6c4a5807914a6226403880f481b7252c03c8641144d01c64a58899119e019c3d4807101b62674ad085dd144a037a038c899119e232442b8087010a1fb43f586f900e2037c0f681d7024203dc9478ad9028a2afa07bcaa5028a2a9a07ac06701a2021c0448c6114be23c493c8a6281b7252c4648899129a019c3d4808b010a233c06d877500e2037c1d385e3128501c60058071251e2afa06fc9e311e2272206dcb0711e231fa036c94b123a022c04492b700d902a60f689c880f32474a3f406d944e021c033894b1132215c04280a914a6190403c80ff006e04fc51c8a45119e07b451f806d137d01e64a490471296232403c8a4324fa195452640798c82019c47585ef00f61c4c176935f00da351403c40a99296232443d808b010a022437d80a913f6036c12082ad07520e844dd8a07107228743ba82b31419036e07f80668153252c43d86fb011202141d282ad0482036c033407180165684552927d18fd019e03381371469019e51a89ab01be05dc06f8071015226ac40380f500ce506c0c3406780e202a403340f59356201c2f182ab2ca603d40c089ab010e021409681ed10b2237c98985bf0b52268207ac9ab0b7e2cf206fc0710152034a033c067135502a64d590b90b664b4c0908a17143a05c45084071935602a485c951b0b66288c50e8a1100e2285a054c0f501522c2c55980df000e2a8206fc08701120c6c1d6838b113a25cc8ac90b915f102a640386ff28364a3406f80f70d82190454b928d015226ac4038083010e021404480490db6111c93482fd0606204c05f802504023ae207bc6c1100e020c043808501121b7c5f7824f02f603dc19f80bf021e3ae207ac9ab100e021c04280890312064407a951b25fe1b7c2d985bf0d8e0e4c3cf80f716ca0cfc72b825313223ae207ac08b011203d462e8c7f160e233c44d89210db2053207ac0f51392298c55785e3074e1eb498086c1150e0dac3de89950b5a0b2c5558ae31446180413b8a3e81eb03d402480f92602021c04580891b76318452f83ad29de05361658a2281f3178c2f089cc81eb1bc43608195029a0c34b28830327de03d4193900d01f20b5a0cac6c126021fac37889ab0b06201c0ca86f718c22a6c467836b113226b46b485ad15e5065636093010fd61bc44d58583100e28e451e88cf06d622644c48d690b5a29220c8c189010e022458589e915662c6c2f183a3032229fc6dd86f70dea295c0a68ac2832326ac40390b914aa16cc2df883315f22b7c4d98cfb053d0626403808b28361bc451d8b0b163642e4a8d8af92a1a288a033c0670555061e2df8982830316fc4cd41778b7e269a097d3b30121035601580d50b2a163c64b40d5805632842c48caa81a7034c1b5836f001e26ac06a86172172316c09780d306d60dbc00790b918b626ac2d98c592a36317c03880d581a60dac1b7800f026e3172069c0d3030a1b1400640d3830a00b2048c0910126034c06a920c816316744d59657016200b20bac0350c4a5b3207cc2bf01f249a425392ea82e7087c62e4171a626237447e85df0b0a2bda0aac27128f60f22038c71b00e1013604c821f0099026604c800702aa162c4cc4155800e02645958c5a813301341eb8098809b1f4c671821d0b060134025865d260904a6087809b03b6054202dc3a30bc6180402d86f909ce41dc2a3861702e6016c241873f27060e8c37c84e702aa1c7438d87bb0c02178c094948909ae136c71581711c4d05ce1d1805b09061be427381550e3a1c6c30b85470f7618042f181290e7e38bc57084cf099a38a4716817187a64dfcb4741558bc61804310884082531cfc364871710b604a49c183bf1c6104a671a833b1c5d016e02d873f0746178c38684012516055446186c503d61ccc4d187a10f3604a438d8d5112e2240c137807102e2511c5c841718e3617bc30085470c2e1bcca748173263504a62f786c5134618d43d0873f2516230c39984010e1a0e8c2f186010f76151c30b8129108225ac4b8890304de05c43799309124e05ce2338e350ee627c20b8d319174d04a639f928b11861ccc0f583a30bc61c5c3a787ab113e0534094865706ad055602d928b0746055465c871b00e24a2c1d18155197235444b8890304de328402792ee825323ac6cc405b80b61804094817103d6370c3629319113e2e149be8d7682e3016c0b881eb02e645644b8890304de1a1c5c0417383d60eb444f8d7080b70e8c0aa85e3025232e40b88dc92cae08d45c4805b1bb505c61d185e30c021eec2c2817111fa) (ReplayFast.packedGroup 6 0x7406186f90de631a4639840100e500be00181cf000e30fc37d86fd00be00146344003800e00bc0018bb0801717740998022800700bc00387d301f2314c3d88219027a05b405088f300061f6c0199455074a30fc00e800b01862d4c1e140338f6200bc3e9800701f20864050813d11e6000c3ed803300be00740a589fe80672d4c37d8c69001630fa017c02f00e1000e35580150e02000ca0d402f86da034c91a402598be0344625401997ba082412e401383d64a2c00992ef08a6427423a83ff0eda4edc0128139011e0062012c03325dd004e977804f01a60ffc3b681a707fe1db490485f925de16bc0098149118a117c28082650445004e28d967f1052136c4f8400380c21c0432080030dd251ac41383f7045e04341e28885005e1b9c23e87f52dfe00940fe803f26be038c1528012807f51ac38086410dd208bc41383f7021a5bfc066920b22de18f44548626804b1c0432086e708fa1ba4a35882707ee08bc08688852dfe16e407e80ef02fe071c40a802524160952012c0f10027086c07c400380061fd43808641101647a4b7b807900f60462001c82707ee00bc3fa86410e020434a3596ff00060a8c393802523ee08bc07e85b9110a05842ec85d314da046c0e381150c2a045c15085610025000e41383f70fea1904380810d28d6000c21a84390c5a1374290855f0ab61a6c01f85d5020a15d404d8013802606b4015403f904e0fdc3168007087210d43208701021a51acb7f804123f215bc2dc959f0182004c0154003985e209c1fb802f100e1fd43208701021a51acb7f803f101a01e40018381049618f445486270ba901e623e84df0bad000e413840500461904380810d07ee188ca358695185e0fac39d857f0ab6143c06e802d042a49a4070855108e2000c5d585112b4e01e42c18c43272631acac88ca080f301e468b81b28007000c2d581a2807f01ec01788070fea00fa03dd46b2dfe1e743d285290ba20e040568812807f51ac3808641185e209c1fb810d2dfe046423e86e3020a173c39d89810f3e00fc06e80e901360cfc93981cd042a00b2017c7f50c821c04086946b2dfe205c23c88eb00f60bb411780fd006a59b4958802f0396137c36a86eb0916157a030c007104e0fdc3208235100e1fd4380810d28d65bfc07582b501f610a421a88950872041c11780fd006a0444476810f01de04ac9b0806102be042432a8d16825719540f9410fa662043c19f81ad01f1044637182bd02361762083c827000e03ac07d8439086a10a415a83f7046a297439886970c821c0408696ff020e04443d387e301f10446a3596ff070203e2083c6410e020434a3596ff018214a41c0818304260712060c7a720ea1f8c312832f01822d62075c701022203aa07dd43b0e0219044d1946b0d461cbc083812b01f643ec107817c8257118c32a8ae0820f041c351800728d61d2c20a853b0e5e1cc411a88070fea17040a6812b0ba90536003841528d61d2c29d86a30e5e49b20a5c80b02a50516355940e81931c4c38d80c8827f1c6cb6a413b8e1e4c12002c6c30e0e25fc27f856325161004320840d000903de1f5815881eb0dbc00640ebad065b4200fc8bd003d03a614195f3230d012607481d8808f011c0b6403381a6013a008c01110061b041518049006652ec26f91cb0c2900ce024801110061b041518032809307f4008c6c126324c0407a831110061b0438381eb00920b2c07c8b6525fe2dec129817b0f3a1e7c3cd8031067e198c31e899101ee03ac2ed94bb08fa004401240f981a600aa06fc0df0da103de22387e681eb1b0440187e70d821c1c4018783088e48ca077ca6112b503ae24e942d0bb503a60e886730ce23e8a06fcc3b0929035e35d8002803f007c41f40c5803e0312064d6d1197102f65b2816721f502e622f81ab08b502de88d8afb055d02a63618ae30e0e001c00d8e3f02f64f22050c00702c6365a00dc01b0351022e1a490e68113210c6324087800e528a042c16d18b101e600380790107057c63b86ad18e101e603a815f1a2e01e41b683e280f332846328bc30a260c5c35080d70df209044cb8c9480eb05bc077407186da2eba00cd3b70032052c09c80710a3a14b44ba4019880a06d4129824b0032003c0274071880a5994036c00f0055019e27386f9095e51ac1f586ab132604ec9da40638f564802026c6f3124d007e00f800700ce28041b689fa803f007c36f80670f52020c0448a0d01a203fc0bd89f3048202e40ae89ba803f007c033808b0112001c3d88063002a4e9c026805d1402289c07f824b159e01e43a883491216172c5114063800e019c0418a0101fe1904380824b04a60dbc01581a900a322a42dc80e4803f01b44a490471296019c3d48083011201c400f80d101fe0c7c120824b00a2295c1c0806300ea4b14561815d13d202e4648852c80eb2c2c52b80670f522c6c051872513d1018e52b80670f5202242cf865515861c040ae84ef13d1014603380ff04a6092c068808310161c1c36d817b0d864fd4018880b0106072c031888517d601441db890710e9007e03880070142007c405830d01060f241db83b9031d007e00f86df017a1c1c40587f9010e021404480b7015201d42e48eb880eb02a403380bd016e00dc14786e324e623e4a7d80c901be455c03a40df810e021475d87471d7d02a605e80b70c82)))) (q (q (ReplayFast.packedGroup 6 0x397405b40fd8e3603a2072c2150049024e10688d880fb148404985d4807b070c2f8803d283e01f426b8ad70bb101f601e82190be2070c03e82172912024e3098611116100f62f881c329162b1c2ea80930f420f943878175007a12ec33440018aa2039400040af8e36030a053c13701f50226044809e80431b0c32096ff0e0e1354086866307ee1894010817b0396202c0578867014d0086b7f87070c82043433183f70c4a135400e881322de11f4057802081f7087c01240af901629a200bd71f002d023604680ae81e7161407940e18a560382075c0eb172d03d6382812e81b7177c2d340b581a6036a035c5df00d502be05780b481e7177c35840e18caa008a060c79726524bea009c025043e008c00980c080df020c1d6806e81930074070400380060322044c003011103c6001819a81df000c09840ed800605e2074c003197103960018c8481c7000c6b540e180061b2a06dc0030a9d036600180ec81af000c32440d380065c6a068c0031bb1030600194f6816f000c54240b38006379a058c0031b1d02b60018d5a8153000c6e440a580063522050c0031ba5027e0018bc28133000c60c4097800630c2047c00317b1022e0018d3a810f000c695408580063552041c0031b1101fe0018cb280f7000c51840798006341a039c0031a1901c60018d9680df000c6d8406d8006303a034c003190d01860018c9480bf000c6844059800632aa028c00319a5012e0018c50808f000c5f640418006319201fc00318ed00de0018c288067000c5ff403180063282017c003184500b610f802c801f000c0074029800632f2012c00300d9005638683fb01e50036018817a80171d4411682b4800b5c944be84010149000e001801501fe0014037804b0cba1952002c02f000603fc1258253000e009402e8015001a001471f87d307ae087c0058c991a2e328c6248b090df60484af292d3074231fa012c015000602a4151806e802b000c00a80c301521b0c01240158f62185c014802f0fb6254c4818003002a004c1eb870b033100be00180ff0496094c00380051c7e1aac67f83f71152009607a802a802b00542f186170052001c00687b1000a1ea43ed894d0d1630fc6228c470a2618040a740158c2e00a400180ff0496094c00380051c7e1f4c00a803102f6009402e4029801a0262012c0070fa6000c0028e3f01fe094c125801507ee33fc30b800d004a31b45dc8c4706de047437d802b00465794a7183a118f9009600387d30006001471f80ff04a6092c00a83f719fe4e9c4a989030c2e1ec430095210e364d6c012811d00464252012cbbd25162ed200ac9c51152047c015400d80660054001800701fe092c3a8824704a6009430b80051c7e00341eb801b015216ac45485b91166017444887330052108c2918467006e00fc2c88c9d005e326a01fc08b1f6500de00387d311e631c44f38c72801b00540028003000e00ac0ce836f0b2e30fc638800d274e1c7c361894b12a24124873805d123a243c30281be8067001c00180ff04961d443d88253004a00143d48033030a0dbc2cb8c3f18e2003435586c30fb601744a586fb0e365be4824807f176100ce3208701000e000c07f824b000a38fc129802b003602a402840258006001c0028e3f01fe094c1258751004a01bc6378c49195a006c05485ab115216e4459812500ba108c67f85230cba1bec233802f01ca32ba017d4ef0692089a012c80d14aa000c10c802504222054b03402580060a8c0028c43000e086407f824b04a638fc1f0825f0fa64b4c090821f032e00ac025811f06de16543558b8f05b10016068800381a600141b68b3d02e600dc14d8033000a0db43e9802f0316001c30b83c30df2139c0018075127602c401284f92add000e002836d0fa600bc0c58033000e00dc1e184e70006178c2c582e50286016ca9683ab294207c462a4037800a0db40698b3d02e600fc017800506da317c01b80070d76000c2f180330d5e1f4c0c587b7039e1ea41e18c3d16c22614488826a806f001c35d8033006e034c002836d167a1f4c2c8858b2746021403a80d708a100fe00185e3000a0db401780330d5e073c3e9818b0d5a2d841d94033800a0db400380d3167a087c00980230fa600bc0c580030f524e8c27c928b010e0f8c377927f27be31541a48951129a243c34585cb187a027ca50402f8006073c02c80d3000a0db459e8007005e16ac1518003039e00dc00e94c50d8609043d493a3187a0f0c0858097016e13e40598ed6805f00141b682a318ba000c0e7800712ba1f4c3618707003a202c3d48c3d078601d437e96f90b1635a2002c003039e001c9d180f918a600cc61f802f0216001436d8085078600dc05a812d012e0102017c007006630fc0018c53074e1ec407c802f0fa600fc042812d1f4e252c0238c692516087c04188f30fb5011e0e7848301b2025c1e780418aa2000201fd65701f100ce001800718a60e9c01787d3003a030c01983c30bd200fc09d8069133e02841d98086807f1ea40178003000e314c1d38033078617a44ac891b124e24cc3e9801d01860b3c46f90a9039e00dc12482410e1e4e8c0428047025a01d429984f306723ff43a88c670f2a1f6406d816918e500ce3e9801d0186000c0038c53074e03e401781cf2516087c0098087010602844ea83b2805f000c0e78007005e) (q (ReplayFast.packedGroup 6 0x223c07883170065001602380130f5a00543f8888f128a2484493896b12660084006802900a600b405a800504820ce40968030805f00bc014804700261eb400a87f1111e2514490892712d624cc010800d005a014c09180b5016604b4019c33904820012017c04700261eb400a892712d60084003800d051203d43828003108202cc01b812d000a090405440218042007c02380130f5a0cc400a80d900e60004970805e804300c400e806905360084198800100e9008600f8513008e005403f85850d42027a00ec025043e0e7c02380130f5a005400e8007124e25ac0068c9900e21ef41d692fb004200a401a80a0803b00bc01d87ad008e004c00a839f001a256444b892712d60c641ba803300f2001c037808322b601142908141035e00a42ff801d0fee1752019c007001a011c009803b009a023c0178617073e0dd43d68015009e00cc01487bd075a01ec01a802100c9013602380130f5a00540068007009a00a438b806c809b0034003812d005e00ec023861700f6012a017c047002a0e7c017806b00b100ee3d68015073e011c009800d12b2225c493896b00aa00bc0358037000e562c05883ad027e00ecb5992fb009900be006802f00b602ca02ac04700261eb400a839f0fe2223c19880970482018c030839f008e1eb4006870f00ce0b0c1638c2105ea01540a2816a80cf148413a839f06ea011c00987ad001a1cfc00a806701fe01f43e582ed047501f613a839f008e004c3d6800d0e7e005445b80fe80c70e7c198804700261eb400a87f1111e025c120894512421c4440e806304ea36ec0d785ef0a4217542ec86130c22119c23c88ad00520b2436b84a30c6a19a2031c047013e0e7c198804700261eb400a87f1111e025c1208711058e02548e68305266e1eb400a839f008e004c4af885d0c2e0cc404481d7035e018a036d6d5007d018e2f7807c80bf011c198807901de4c4c02f4051813e011e198821501f10076006810701050036061800d003a01b406c8051008e018c1208a6b002a222c04b406d842a003407c405181860a8c0114047801a030c042804701c2179438480a4808f0034061801d02160034061801d008e00040568a6b002a0a8c62e816512f5011e061800d003a0144031824114d601b404086ff0d86052c2b58641104e011c07b80a4810303a4061800d0192007453580150052038c19b85a080db003404580c3003a01440318a6b10161af405f96030052001c9f0808680c7030c08280a700b2003402080c3003a012c1d28a6b002a008c03f8d1712f50036061801501f6018c0068343024200c403f8d1701b60162006c0c3003a001c71f800d0496094c454802480c7009400e8001003616ac36181270249013e019808f27c201b2026c02904ea101c07440218f7a008407e93a4806b1eb42f28063274a227438991ef04ea2972010c7bd12b24e9444b87130e2e5acc014827512c9005601a804d002a0082026c04b0dfa018201ac6df01860056378873f01a61bcc01480910c2e0204046804f0c8229dc2f7847925661bb40268015006a14a408d85d30f4e137c4f887cb0abd025e00380890219024e2ff8486812302342cf807e811b1be403040818df6012a027c641064209241438114802b0fec4408014809b323c2ec85290069003e007804e807b033c06580cd018e024c40c402d807a027a002c00520f600b2002c0050f460cac19689a4800b41ec0028021803a030a002c04101021a3c01486f30e2e00743d6803d002603a431b87b900421c3c02684eb0eaa138c17a82c304ea03fc1d38097131a001404c404d8e1e1ee438b86ab27de265ca0784090b7230840e58275072e29f40ad401785120e643828091009a0724144964507a2136438280170afe11e458c404d85120e541e8809d08fe1892010c9331262247482380c080030394000401f866200b2000c723003e0cc4044804d0e46007c01083310d861b6c004808d0001013636f80218186001c07d804b009a007c03d80290e2e008203dc33101b2004c3d686fb12b2411c0548241095e00fc1f5809f00fe1ef44c2807b00c102a63d6811080f7121c23c85ff12010196054812d0131013600f872306620222010c021009a03a2029c795062a1e44060404d8f961484a4087508043004c379801f0f5a0cc406c89432152256448d804d12d624cc2d080210672090414e87550d560022010c7b90c6e0c54060401f8e46010401080b7003e012c0098031021e1eac068401f821e012c3918041016e03a4003802100ba02bc00f8031013e014c3d580d680a7019437d87b900261c8c2a38031013e00fc3d58fa704b2216c9d28675126607d425e875505ee031447a84bd00a60d3c304405380c211e4029401f8e46010401080b700ba1bec0748007015e1ee40098547006201ec04f803f0f563e9c42d93a5128a242c49983ab03ea0ec443e928704ea02ac17b80d70cea1a0434184bd0c72007c20b40d78d56209ca3586410e020fac200824102b20182055c6fb0eaa0aa435580aa815f02bc07440d181d200a406880d7271654ac2d040b780820c7c29d80b7098900860108041016e0c7c3618009211a072c0bd4115858e128c376411191160432087c04b0752027a086c339062e00fa085c0e501b103fe07480ff0051041eb59803b04ea000a082c6c3001103fe06b85a0816f) (ReplayFast.packedGroup 4 0x16cc09492d3026a41ec053908f0009002600089ab08b202f2001c001014e42e440383ab079204040058003000200243cf86c513c9002600080090be22b1ca8d800b000e2dec19e833f03b617541f2852c801b00440004009800226ac2df80a70011002e00089ab0b7e029c005800995960022005c5f10002029c00490b9002e26ac2d985bf001604a419f87a50ba5002e00080a7001242e400b85d68013000440383ab0792040400881a0800b000472e85b90d8a209c17780a28007005c1304001800210142f6851b001e14f2000c007001603a4000837500060014006873f00121aec00a80130e261c5c01480eb28d6297441386a326c210d421980d50211004e00580e90012562c00940159c7e132435d928b0036087c19e824b0a5a16e40ab842500322b8405c400b801a1c6c00a400980161aec00440158f72004e0008013000a00540258031007e0e843d58ba2802f0374866400181ca00c403480050002009410f8d1700b2000c96981210026005428986a7000a043a009c0fb0045000e0018040800b000c4198040800700740348003074e0142001c01f00fe011c00987ad002a249c4998021000e003439f802f000a0a24382802d01da000c3de885b274a024c1d58065002e139c9cb8956805b008400280f5008e004c3d680150fe2))) (q (ReplayFast.packedGroup 3 0x16cc0b38003005600240c981292a3642e4b3f883d088227943ce85da801b000400190b902ce17340158005100e002465b80a72a3626ac2c185b30046002c0aa80df0d8e1c6c02e400580021b1400090b9014e0034a8d880702aa059c00280bb13ca1e743cf833f013617542f88976801732949878cac800b000402e89ab0b66059ca8d90b9014e41ec96983b921f6015c0028151165e264408983c1044608ac8408103185e10c400586c5000226ac2d9951b2172051c22f8fa504860fac65280f31935002e000951b217210c42ea85ef0d8a051c005804909ce1804645400b8002546c85c8ea6800b00040b392d31356) (q (ReplayFast.packedGroup 2 0x3e2001c0070002000c0538807135642e4a8d815502ce17342c185b30056008c002803d07920024005819303c60484007800d0022004c7a58e531d5219dc01c80e700ee3d4c412844d08a6486c4178f4900863d32009c00102ce00ac4d585b321720d340138ab102e231b2008cf25031a3982007c0011356) (ReplayFast.packedGroup 0 0x800302ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40691 : (runProg 6 (evenMask 217) (s40691,get4 s40691 0) p40691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h80 h84 h94 h96 h100 h109 h114 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s40691 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7793,(R u1 Z4 1)⟩,⟨(R u71 Z745 71),(R (R Z4131 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u114 (R u100 Z1750 100) 114),Z4968,(R u114 (R u100 Z1750 100) 114),(R u114 (R u100 Z1750 100) 114)⟩,⟨(R u63 Z2407 63),Z5800,(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩,⟨⟨(R Z188 u84 84),Z3546,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1051,Z4304,Z1051,Z1051⟩,⟨Z1920,(R (R Z5110 u20 20) u84 84),Z1920,Z1920⟩,⟨Z2635,Z6881,Z2635,Z2635⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3761,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1207 u20 20) u32 32),Z4654,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u100 Z2069 100),Z5268,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 (R u114 Z2803 114) 126),Z7143,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨Z544,Z3974,Z544,Z544⟩,⟨Z1464,Z4849,Z1464,Z1464⟩,⟨Z2241,Z5466,Z2241,Z2241⟩,⟨Z2929,Z7379,Z2929,Z2929⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3337,Z7832,(R u65 Z24 65)⟩,⟨(R u96 (R u80 Z804 80) 96),(R (R Z4170 u20 20) u84 84),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨(R u100 Z1792 100),Z5018,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6065,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩⟩,⟨⟨Z287,Z3608,Z287,Z287⟩,⟨Z1079,Z4359,Z1079,Z1079⟩,⟨Z1956,(R (R Z5155 u20 20) u84 84),Z1956,Z1956⟩,⟨Z2661,Z6903,Z2661,Z2661⟩⟩,⟨⟨Z440,Z3806,Z440,Z440⟩,⟨(R u121 Z1270 121),Z4715,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5318,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u63 Z2839 63),Z7203,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u80 Z577 80),Z4015,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u62 Z1509 62),Z4884,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2272,Z5532,Z2272,Z2272⟩,⟨(R u121 Z2961 121),Z7612,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3422,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,Z4200,Z864,Z864⟩,⟨(R u100 Z1852 100),(R (R Z5059 u20 20) u84 84),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6720,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3663,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1123 u94 94),Z4540,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1990 7),Z5193,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u114 Z2703 114),Z6955,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨Z481,Z3837,Z481,Z481⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z4754 u20 20) u84 84),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2186 u122 122),Z5366,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2879,Z7244,Z2879,Z2879⟩⟩,⟨⟨(R u109 Z632 109),Z4056,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R (R Z4918 u20 20) u84 84),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2291,Z5710,Z2291,Z2291⟩,⟨(R u57 Z3033 57),Z7671,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3489,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z942 u20 20),Z4256,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u100 Z1868 100),(R (R Z5084 u20 20) u84 84),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u114 Z2605 114),Z6809,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u71 Z332 71),Z3712,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),Z4580,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2024,Z5218,Z2024,Z2024⟩,⟨Z2758,Z7042,Z2758,Z2758⟩⟩,⟨⟨Z514,Z3877,Z514,Z514⟩,⟨(R Z1389 u92 92),Z4785,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2221,Z5400,Z2221,Z2221⟩,⟨Z2909,Z7276,Z2909,Z2909⟩⟩,⟨⟨Z683,Z4106,Z683,Z683⟩,⟨(R u65 Z1700 65),Z4942,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2362 62),Z5756,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R (R Z3119 u92 92) u122 122),Z7724,(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u126 Z3304 126),Z7811,(R u1 Z12 1)⟩,⟨(R u71 Z751 71),(R (R Z4136 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u114 (R u100 Z1754 100) 114),Z4974,(R u114 (R u100 Z1754 100) 114),(R u114 (R u100 Z1754 100) 114)⟩,⟨(R Z2423 u45 45),Z5811,(R Z2423 u45 45),(R Z2423 u45 45)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3564,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,Z4326,Z1058,Z1058⟩,⟨Z1928,(R (R Z5138 u20 20) u84 84),Z1928,Z1928⟩,⟨Z2645,Z6888,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z389 1),Z3784,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1217 96),Z4662,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u100 Z2074 100),Z5283,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z2812 126),Z7159,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u28 Z549 28),Z3983,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1472 u61 61),Z4857,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2246,Z5471,Z2246,Z2246⟩,⟨(R u57 Z2936 57),Z7508,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3355,Z7843,(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R (R Z4176 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1797 100),Z5027,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2485,Z6641,Z2485,Z2485⟩⟩,⟨⟨Z291,Z3620,Z291,Z291⟩,⟨Z1098,Z4384,Z1098,Z1098⟩,⟨Z1968,(R (R Z5162 u20 20) u84 84),Z1968,Z1968⟩,⟨Z2665,Z6908,Z2665,Z2665⟩⟩,⟨⟨Z456,Z3821,Z456,Z456⟩,⟨(R u121 Z1277 121),(R (R Z4733 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5324,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2855,Z7224,Z2855,Z2855⟩⟩,⟨⟨(R u80 Z585 80),Z4024,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u62 Z1520 62),Z4899,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u100 Z2276 100),Z5540,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7622,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3428,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u114 Z897 114),Z4219,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u100 Z1856 100),(R (R Z5066 u20 20) u84 84),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u121 Z2547 121),Z6726,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3672,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1128 u94 94),Z4548,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1996 7),Z5199,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2719,Z6976,Z2719,Z2719⟩⟩,⟨⟨Z485,Z3858,Z485,Z485⟩,⟨(R u28 Z1346 28),(R (R Z4761 u20 20) u84 84),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2194,Z5371,Z2194,Z2194⟩,⟨Z2885,Z7257,Z2885,Z2885⟩⟩,⟨⟨(R u109 Z641 109),Z4067,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z4923,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u109 Z2330 109),Z5715,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R u121 Z3048 121),Z7686,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3501,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z961,Z4276,Z961,Z961⟩,⟨Z1877,(R (R Z5091 u20 20) u84 84),Z1877,Z1877⟩,⟨(R (R u114 Z2611 114) u122 122),Z6835,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨(R u7 Z337 7),Z3718,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z4596,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2050,Z5225,Z2050,Z2050⟩,⟨(R Z2767 u125 125),Z7049,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z519,Z3881,Z519,Z519⟩,⟨Z1393,Z4794,Z1393,Z1393⟩,⟨Z2226,Z5412,Z2226,Z2226⟩,⟨Z2913,Z7281,Z2913,Z2913⟩⟩,⟨⟨Z705,Z4111,Z705,Z705⟩,⟨Z1706,Z4948,Z1706,Z1706⟩,⟨(R u62 Z2368 62),Z5769,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u62 Z3189 62),Z7730,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3318,Z7824,(R u1 Z16 1)⟩,⟨(R u96 (R u80 Z794 80) 96),(R (R Z4151 u20 20) u84 84),(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨(R u114 Z1758 114),Z5002,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u109 Z2438 109),Z5845,(R u109 Z2438 109),(R u109 Z2438 109)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3581,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1070,Z4334,Z1070,Z1070⟩,⟨Z1940,(R (R Z5144 u20 20) u84 84),Z1940,Z1940⟩,⟨Z2651,Z6893,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z421 65),Z3793,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1228 96),Z4668,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2083,Z5304,Z2083,Z2083⟩,⟨(R u126 Z2818 126),Z7167,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u28 Z556 28),Z3992,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1487,Z4864,Z1487,Z1487⟩,⟨Z2254,Z5489,Z2254,Z2254⟩,⟨(R u57 Z2941 57),Z7562,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3376,Z7847,(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R (R Z4181 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1817,Z5040,Z1817,Z1817⟩,⟨(R u80 Z2498 80),Z6685,(R u80 Z2498 80),(R u80 Z2498 80)⟩⟩,⟨⟨Z295,Z3639,Z295,Z295⟩,⟨Z1103,Z4408,Z1103,Z1103⟩,⟨Z1974,(R (R Z5175 u20 20) u84 84),Z1974,Z1974⟩,⟨(R (R (R Z2690 u20 20) u36 36) u50 50),Z6913,(R (R (R Z2690 u20 20) u36 36) u50 50),(R (R (R Z2690 u20 20) u36 36) u50 50)⟩⟩,⟨⟨Z469,Z3826,Z469,Z469⟩,⟨Z1288,Z4737,Z1288,Z1288⟩,⟨Z2159,Z5331,Z2159,Z2159⟩,⟨Z2864,Z7233,Z2864,Z2864⟩⟩,⟨⟨Z602,Z4038,Z602,Z602⟩,⟨(R u63 Z1571 63),(R (R Z4906 u20 20) u84 84),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2280,Z5549,Z2280,Z2280⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7627,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3446,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u114 Z909 114),Z4236,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u100 Z1860 100),(R (R Z5071 u20 20) u84 84),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u114 Z2589 114),Z6744,(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨(R u71 Z324 71),Z3689,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),Z4564,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),Z5205,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2740 u61 61),Z6990,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z489,Z3862,Z489,Z489⟩,⟨Z1378,(R (R Z4766 u20 20) u84 84),Z1378,Z1378⟩,⟨Z2206,Z5378,Z2206,Z2206⟩,⟨Z2897,Z7262,Z2897,Z2897⟩⟩,⟨⟨Z657,Z4082,Z657,Z657⟩,⟨(R u1 Z1669 1),Z4930,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u109 Z2339 109),Z5735,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R Z3069 u127 127),Z7704,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩⟩,⟨⟨⟨Z141,Z3517,Z141,Z141⟩,⟨(R Z968 u84 84),Z4288,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u109 Z1899 109),(R (R Z5097 u20 20) u84 84),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2619,Z6857,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z344 7),Z3732,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),Z4606,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2055 u36 36),Z5231,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2772,Z7066,Z2772,Z2772⟩⟩,⟨⟨Z526,Z3885,Z526,Z526⟩,⟨(R u28 Z1410 28),Z4803,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2233,Z5454,Z2233,Z2233⟩,⟨Z2921,Z7286,Z2921,Z2921⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4122 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1736 u36 36) u50 50),Z4955,(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z5779,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7780,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3326,Z7828,(R u65 Z20 65)⟩,⟨(R u96 (R u80 Z800 80) 96),(R (R Z4156 u20 20) u84 84),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨(R Z1788 u36 36),Z5010,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2456,Z5864,Z2456,Z2456⟩⟩,⟨⟨Z268,Z3591,Z268,Z268⟩,⟨Z1075,Z4352,Z1075,Z1075⟩,⟨Z1950,(R (R Z5150 u20 20) u84 84),Z1950,Z1950⟩,⟨Z2657,Z6897,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z428 65),Z3800,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),Z4710,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2112 121),Z5310,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2828,Z7177,Z2828,Z2828⟩⟩,⟨⟨(R u28 Z566 28),Z4010,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1497 u94 94) u125 125),Z4871,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2267 u36 36),Z5499,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7601,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3385,Z7851,(R u1 Z36 1)⟩,⟨(R u65 Z853 65),Z4191,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1848 100),Z5052,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u57 Z2521 57),Z6714,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z304 7),Z3647,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,Z4520,Z1114,Z1114⟩,⟨(R u7 Z1981 7),(R (R Z5185 u20 20) u84 84),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u114 Z2694 114),Z6920,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z476,Z3830,Z476,Z476⟩,⟨Z1313,Z4749,Z1313,Z1313⟩,⟨Z2171,Z5337,Z2171,Z2171⟩,⟨(R Z2875 u127 127),Z7239,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z626,(R (R Z4050 u20 20) u84 84),Z626,Z626⟩,⟨(R u96 Z1582 96),(R (R Z4912 u20 20) u84 84),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u100 Z2285 100),Z5570,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7632,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3454,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z935,Z4244,Z935,Z935⟩,⟨(R u100 Z1864 100),(R (R Z5078 u20 20) u84 84),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u114 Z2596 114),Z6761,(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨(R u71 Z328 71),Z3696,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),Z4575,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z5212,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2745 u61 61),Z7033,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z493,Z3873,Z493,Z493⟩,⟨Z1385,Z4774,Z1385,Z1385⟩,⟨Z2213,Z5387,Z2213,Z2213⟩,⟨(R Z2904 u64 64),Z7267,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R Z678 u16 16),Z4094,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R u65 Z1692 65),Z4935,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u109 Z2346 109) u125 125),Z5747,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R u28 Z3091 28),Z7716,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3524,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1032,Z4299,Z1032,Z1032⟩,⟨(R u109 Z1905 109),(R (R Z5104 u20 20) u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2629,Z6875,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z364 71),Z3757,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z4611,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u100 Z2061 100),Z5261,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u62 Z2786 62),Z7126,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z538,Z3911,Z538,Z538⟩,⟨Z1455,Z4816,Z1455,Z1455⟩,⟨Z2237,Z5460,Z2237,Z2237⟩,⟨Z2925,Z7290,Z2925,Z2925⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4126 u20 20) u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1743,Z4961,Z1743,Z1743⟩,⟨(R u126 Z2391 126),Z5784,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7788,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z3301 126),Z7795,(R u1 Z5 1)⟩,⟨(R u71 Z746 71),(R (R Z4132 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1751 100),Z4969,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2408,Z5807,Z2408,Z2408⟩⟩,⟨⟨Z194,Z3547,Z194,Z194⟩,⟨Z1053,Z4306,Z1053,Z1053⟩,⟨Z1924,(R (R Z5111 u20 20) u84 84),Z1924,Z1924⟩,⟨Z2638,Z6884,Z2638,Z2638⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3762,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1208 u20 20) u32 32),Z4656,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2070,Z5273,Z2070,Z2070⟩,⟨(R u126 Z2806 126),Z7155,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z545,Z3975,Z545,Z545⟩,⟨(R Z1469 u61 61),Z4850,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2242,Z5468,Z2242,Z2242⟩,⟨Z2930,Z7381,Z2930,Z2930⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3351,Z7835,(R u65 Z25 65)⟩,⟨(R u80 Z806 80),(R (R Z4171 u20 20) u84 84),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u100 Z1793 100),Z5019,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6081,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩⟩,⟨⟨Z288,Z3609,Z288,Z288⟩,⟨Z1082,Z4362,Z1082,Z1082⟩,⟨Z1957,(R (R Z5158 u20 20) u84 84),Z1957,Z1957⟩,⟨Z2662,Z6904,Z2662,Z2662⟩⟩,⟨⟨Z447,Z3808,Z447,Z447⟩,⟨(R u121 Z1271 121),Z4716,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),Z5320,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2848,Z7204,Z2848,Z2848⟩⟩,⟨⟨(R u80 Z579 80),Z4016,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u62 Z1510 62),Z4886,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u100 Z2273 100),Z5533,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u121 Z2962 121),Z7613,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3424,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z887 u20 20) u50 50),Z4211,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u100 Z1853 100),(R (R Z5062 u20 20) u84 84),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6722,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3665,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1124 u94 94),Z4543,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1992 7),Z5194,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u114 (R u100 Z2704 100) 114),Z6957,(R u114 (R u100 Z2704 100) 114),(R u114 (R u100 Z2704 100) 114)⟩⟩,⟨⟨Z482,Z3839,Z482,Z482⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z4757 u20 20) u84 84),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R Z2187 u122 122),Z5368,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2881,Z7245,Z2881,Z2881⟩⟩,⟨⟨(R u109 Z635 109),Z4059,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u96 Z1641 96),(R (R Z4919 u20 20) u84 84),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u109 Z2323 109),Z5712,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u57 Z3034 57),Z7676,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3495,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,Z4259,Z943,Z943⟩,⟨(R u100 Z1869 100),(R (R Z5085 u20 20) u84 84),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R (R u114 Z2607 114) u122 122),Z6815,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩⟩,⟨⟨(R u71 Z333 71),Z3713,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),Z4582,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,Z5219,Z2030,Z2030⟩,⟨Z2761,Z7044,Z2761,Z2761⟩⟩,⟨⟨Z515,Z3878,Z515,Z515⟩,⟨(R Z1390 u92 92),Z4789,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2222,Z5401,Z2222,Z2222⟩,⟨Z2910,Z7277,Z2910,Z2910⟩⟩,⟨⟨(R u80 Z689 80),Z4107,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1701 65),Z4943,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2364 62),Z5757,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R (R Z3120 u92 92) u122 122),Z7727,(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u126 (R u96 Z3305 96) 126),Z7821,(R u1 Z13 1)⟩,⟨(R u80 Z785 80),(R (R Z4146 u20 20) u84 84),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u114 Z1755 114),Z4975,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u109 Z2428 109),Z5812,(R u109 Z2428 109),(R u109 Z2428 109)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3566,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1060,Z4327,Z1060,Z1060⟩,⟨Z1931,(R (R Z5139 u20 20) u84 84),Z1931,Z1931⟩,⟨Z2646,Z6889,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z398 1),Z3786,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1222 96),Z4663,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u100 Z2075 100),Z5294,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u126 Z2813 126),Z7164,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z550,Z3984,Z550,Z550⟩,⟨(R Z1473 u61 61),Z4859,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2248,Z5474,Z2248,Z2248⟩,⟨(R u57 Z2937 57),Z7510,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,Z7844,(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R (R Z4178 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1799 100),Z5037,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u80 Z2487 80),Z6653,(R u80 Z2487 80),(R u80 Z2487 80)⟩⟩,⟨⟨Z292,Z3632,Z292,Z292⟩,⟨Z1100,Z4387,Z1100,Z1100⟩,⟨Z1971,(R (R Z5163 u20 20) u84 84),Z1971,Z1971⟩,⟨Z2666,Z6909,Z2666,Z2666⟩⟩,⟨⟨Z458,Z3823,Z458,Z458⟩,⟨(R u121 Z1279 121),Z4734,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,Z5325,Z2136,Z2136⟩,⟨Z2857,Z7225,Z2857,Z2857⟩⟩,⟨⟨(R u80 Z590 80),Z4030,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1553,Z4901,Z1553,Z1553⟩,⟨(R u100 Z2277 100),Z5542,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7624,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3430,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u114 Z899 114),Z4220,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u100 Z1857 100),(R (R Z5068 u20 20) u84 84),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2548 121),Z6731,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3675,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,Z4554,Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z5201,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2729,Z6978,Z2729,Z2729⟩⟩,⟨⟨Z486,Z3859,Z486,Z486⟩,⟨(R u28 Z1347 28),(R (R Z4763 u20 20) u84 84),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2196,Z5373,Z2196,Z2196⟩,⟨Z2888,Z7258,Z2888,Z2888⟩⟩,⟨⟨(R u109 Z644 109),Z4068,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1659,Z4926,Z1659,Z1659⟩,⟨(R u109 Z2332 109),Z5721,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨(R u121 Z3058 121),Z7701,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3503,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z964 u84 84),Z4278,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1893 u45 45),(R (R Z5092 u20 20) u84 84),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R u114 Z2612 114) u122 122),Z6852,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩⟩,⟨⟨(R u7 Z338 7),Z3719,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),Z4601,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2051 u36 36),Z5226,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R Z2769 u125 125),Z7050,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z522,Z3882,Z522,Z522⟩,⟨(R u28 Z1397 28),Z4795,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2228,Z5413,Z2228,Z2228⟩,⟨Z2914,Z7283,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z716 7),Z4112,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z4949,Z1712,Z1712⟩,⟨(R u126 (R u109 Z2377 109) 126),Z5770,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨(R u62 Z3191 62),Z7731,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3319,Z7825,(R u1 Z17 1)⟩,⟨(R u80 Z795 80),(R (R Z4152 u20 20) u84 84),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1765,Z5005,Z1765,Z1765⟩,⟨(R u109 Z2440 109),Z5848,(R u109 Z2440 109),(R u109 Z2440 109)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3583,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1072,Z4336,Z1072,Z1072⟩,⟨Z1945,(R (R Z5145 u20 20) u84 84),Z1945,Z1945⟩,⟨Z2652,Z6894,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z422 65),Z3794,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1231 u84 84),Z4694,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u57 Z2086 57),Z5305,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2825,Z7168,Z2825,Z2825⟩⟩,⟨⟨(R u28 Z560 28),Z3994,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1490,Z4865,Z1490,Z1490⟩,⟨Z2255,Z5490,Z2255,Z2255⟩,⟨(R u57 Z2945 57),Z7569,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3378,Z7848,(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R (R Z4182 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1845 100),Z5047,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2501,Z6697,Z2501,Z2501⟩⟩,⟨⟨Z296,Z3642,Z296,Z296⟩,⟨Z1105,Z4411,Z1105,Z1105⟩,⟨Z1975,(R (R Z5176 u20 20) u84 84),Z1975,Z1975⟩,⟨(R (R Z2691 u20 20) u36 36),Z6915,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z470,Z3827,Z470,Z470⟩,⟨(R u28 Z1291 28),Z4740,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2161,Z5333,Z2161,Z2161⟩,⟨(R Z2872 u127 127),Z7234,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z620,Z4039,Z620,Z620⟩,⟨(R Z1574 u32 32),(R (R Z4907 u20 20) u84 84),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u100 Z2282 100),Z5557,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u57 Z3020 57),Z7629,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3447,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u114 Z910 114),Z4239,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u100 Z1861 100),(R (R Z5073 u20 20) u84 84),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u114 Z2590 114),Z6755,(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨(R u71 Z325 71),Z3690,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),Z4570,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),Z5206,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2741 u61 61),Z7020,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z490,Z3863,Z490,Z490⟩,⟨Z1379,Z4768,Z1379,Z1379⟩,⟨Z2207,Z5379,Z2207,Z2207⟩,⟨(R Z2899 u64 64),Z7263,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R Z675 u16 16),Z4084,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u1 Z1672 1),Z4932,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u109 Z2342 109) u125 125),Z5736,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3071,Z7709,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3519,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z969,Z4294,Z969,Z969⟩,⟨Z1900,(R (R Z5098 u20 20) u84 84),Z1900,Z1900⟩,⟨Z2620,Z6858,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z361 71),Z3750,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),Z4607,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2056 u36 36),Z5232,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u62 Z2774 62),Z7114,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z529,Z3886,Z529,Z529⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z4806,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2234,Z5455,Z2234,Z2234⟩,⟨Z2922,Z7287,Z2922,Z2922⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4123 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1739 100),Z4956,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u126 Z2386 126),Z5780,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3201 126),Z7781,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,Z7829,(R u65 Z21 65)⟩,⟨(R u96 (R u80 Z801 80) 96),(R (R Z4162 u20 20) u84 84),(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,⟨(R Z1789 u36 36),Z5014,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2459,Z5866,Z2459,Z2459⟩⟩,⟨⟨Z270,Z3594,Z270,Z270⟩,⟨Z1076,Z4355,Z1076,Z1076⟩,⟨Z1951,(R (R Z5152 u20 20) u84 84),Z1951,Z1951⟩,⟨Z2658,Z6898,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z430 65),Z3801,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),Z4711,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5313,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u63 Z2830 63),Z7183,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u80 Z573 80),Z4011,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R (R Z1498 u94 94) u125 125),Z4872,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2269,Z5501,Z2269,Z2269⟩,⟨(R u121 Z2955 121),Z7602,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3386,Z7852,(R u1 Z37 1)⟩,⟨(R u65 Z854 65),Z4192,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1849 100),Z5054,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u57 Z2522 57),Z6715,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z305 7),Z3649,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1115,Z4528,Z1115,Z1115⟩,⟨(R u7 Z1984 7),(R (R Z5187 u20 20) u84 84),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u114 (R u100 Z2695 100) 114),Z6925,(R u114 (R u100 Z2695 100) 114),(R u114 (R u100 Z2695 100) 114)⟩⟩,⟨⟨Z478,Z3831,Z478,Z478⟩,⟨Z1322,(R (R Z4751 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2180,Z5338,Z2180,Z2180⟩,⟨(R Z2876 u127 127),Z7240,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z628,(R (R Z4051 u20 20) u84 84),Z628,Z628⟩,⟨(R u96 Z1584 96),(R (R Z4914 u20 20) u84 84),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u100 Z2286 100),Z5581,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7639,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3455,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z938 u20 20),Z4248,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z1865 100),(R (R Z5079 u20 20) u84 84),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u114 Z2598 114),Z6762,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u71 Z329 71),Z3707,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),Z4576,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z5213,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2748,Z7036,Z2748,Z2748⟩⟩,⟨⟨Z499,Z3874,Z499,Z499⟩,⟨Z1386,Z4775,Z1386,Z1386⟩,⟨Z2217,Z5388,Z2217,Z2217⟩,⟨Z2905,Z7271,Z2905,Z2905⟩⟩,⟨⟨(R u80 Z679 80),Z4096,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1694 65),Z4937,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u109 Z2347 109) u125 125),Z5748,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨(R Z3092 u64 64),Z7717,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3528,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1044,Z4300,Z1044,Z1044⟩,⟨(R u109 Z1908 109),(R (R Z5105 u20 20) u84 84),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2632,Z6877,Z2632,Z2632⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3758,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1204 u20 20) u32 32),Z4612,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u100 Z2062 100),Z5264,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u62 Z2787 62),Z7127,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z540,Z3935,Z540,Z540⟩,⟨Z1458,Z4817,Z1458,Z1458⟩,⟨Z2238,Z5461,Z2238,Z2238⟩,⟨Z2926,Z7291,Z2926,Z2926⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4127 u20 20) u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u114 Z1744 114),Z4962,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u126 Z2393 126),Z5786,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u63 Z3231 63),Z7789,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u126 Z3302 126),Z7796,(R u1 Z6 1)⟩,⟨(R u71 Z748 71),(R (R Z4134 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u114 (R u100 Z1752 100) 114),Z4970,(R u114 (R u100 Z1752 100) 114),(R u114 (R u100 Z1752 100) 114)⟩,⟨(R u63 Z2411 63),Z5808,(R u63 Z2411 63),(R u63 Z2411 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3550,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,Z4308,Z1054,Z1054⟩,⟨Z1925,(R (R Z5112 u20 20) u84 84),Z1925,Z1925⟩,⟨Z2642,Z6885,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z370 71),Z3763,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u96 Z1210 96),Z4658,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2072,Z5274,Z2072,Z2072⟩,⟨(R u126 Z2807 126),Z7156,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z546,(R (R Z3978 u20 20) u84 84),Z546,Z546⟩,⟨(R Z1470 u61 61),Z4854,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2243,Z5469,Z2243,Z2243⟩,⟨(R u57 Z2933 57),Z7392,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3352,Z7838,(R u65 Z26 65)⟩,⟨Z811,(R (R Z4172 u20 20) u84 84),Z811,Z811⟩,⟨(R u100 Z1794 100),Z5025,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6097,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩⟩,⟨⟨Z289,Z3611,Z289,Z289⟩,⟨Z1088,Z4379,Z1088,Z1088⟩,⟨Z1963,(R (R Z5160 u20 20) u84 84),Z1963,Z1963⟩,⟨Z2663,Z6905,Z2663,Z2663⟩⟩,⟨⟨Z452,Z3809,Z452,Z452⟩,⟨(R u121 Z1274 121),Z4722,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2125 121),Z5322,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2852,Z7218,Z2852,Z2852⟩⟩,⟨⟨Z581,Z4022,Z581,Z581⟩,⟨(R u62 Z1518 62),Z4887,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2274,Z5535,Z2274,Z2274⟩,⟨(R u121 Z2963 121),Z7615,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3425,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z888 u20 20) u50 50),Z4215,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R u100 Z1854 100),(R (R Z5063 u20 20) u84 84),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6723,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3670,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1126 u94 94),Z4544,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1993 7),Z5197,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u114 (R u100 Z2706 100) 114),Z6967,(R u114 (R u100 Z2706 100) 114),(R u114 (R u100 Z2706 100) 114)⟩⟩,⟨⟨Z483,Z3840,Z483,Z483⟩,⟨Z1341,(R (R Z4758 u20 20) u84 84),Z1341,Z1341⟩,⟨(R Z2188 u122 122),Z5369,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2882,Z7246,Z2882,Z2882⟩⟩,⟨⟨Z637,Z4060,Z637,Z637⟩,⟨(R u96 (R u80 Z1642 80) 96),Z4921,(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u109 Z2325 109),Z5713,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u121 Z3046 121),Z7683,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3498,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z954,Z4260,Z954,Z954⟩,⟨(R u100 Z1870 100),(R (R Z5086 u20 20) u84 84),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6818,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨Z334,Z3715,Z334,Z334⟩,⟨(R u71 Z1163 71),Z4584,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2038,Z5220,Z2038,Z2038⟩,⟨Z2764,Z7047,Z2764,Z2764⟩⟩,⟨⟨Z517,Z3879,Z517,Z517⟩,⟨(R Z1391 u92 92),Z4790,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2223,Z5408,Z2223,Z2223⟩,⟨Z2911,Z7278,Z2911,Z2911⟩⟩,⟨⟨(R u80 Z691 80),Z4108,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u65 Z1703 65),Z4945,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2365 62),Z5758,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R (R Z3121 u92 92) u122 122),Z7728,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u126 (R u96 Z3306 96) 126),Z7822,(R u1 Z14 1)⟩,⟨(R u96 (R u80 Z787 80) 96),(R (R Z4147 u20 20) u84 84),(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨Z1756,Z4976,Z1756,Z1756⟩,⟨Z2432,Z5814,Z2432,Z2432⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3569,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1064,Z4330,Z1064,Z1064⟩,⟨Z1936,(R (R Z5141 u20 20) u84 84),Z1936,Z1936⟩,⟨Z2647,Z6890,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z415 65),Z3787,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1223 96),Z4664,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2076,Z5296,Z2076,Z2076⟩,⟨(R u126 (R u114 Z2815 114) 126),Z7165,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u28 Z554 28),Z3986,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1484,Z4861,Z1484,Z1484⟩,⟨Z2249,Z5476,Z2249,Z2249⟩,⟨(R u57 Z2939 57),Z7518,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,Z7845,(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R (R Z4179 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,Z5038,Z1805,Z1805⟩,⟨(R u80 Z2489 80),Z6661,(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨Z293,Z3633,Z293,Z293⟩,⟨Z1101,Z4388,Z1101,Z1101⟩,⟨Z1972,(R (R Z5173 u20 20) u84 84),Z1972,Z1972⟩,⟨Z2671,Z6911,Z2671,Z2671⟩⟩,⟨⟨Z459,Z3824,Z459,Z459⟩,⟨(R u121 Z1280 121),Z4735,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,Z5329,Z2151,Z2151⟩,⟨Z2858,Z7227,Z2858,Z2858⟩⟩,⟨⟨(R Z596 u92 92),Z4035,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u63 Z1566 63),(R (R Z4904 u20 20) u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2278,Z5544,Z2278,Z2278⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7625,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3441,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,Z4227,Z907,Z907⟩,⟨(R u100 Z1858 100),(R (R Z5069 u20 20) u84 84),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u121 Z2550 121),Z6739,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3677,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),Z4556,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),Z5203,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2735,Z6980,Z2735,Z2735⟩⟩,⟨⟨Z487,Z3860,Z487,Z487⟩,⟨(R u28 Z1349 28),(R (R Z4764 u20 20) u84 84),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2198,Z5375,Z2198,Z2198⟩,⟨Z2890,Z7260,Z2890,Z2890⟩⟩,⟨⟨Z646,Z4079,Z646,Z646⟩,⟨(R u1 Z1663 1),Z4927,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u109 Z2334 109),Z5722,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R u121 Z3059 121),Z7702,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3505,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z966 u84 84),Z4280,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1894,(R (R Z5093 u20 20) u84 84),Z1894,Z1894⟩,⟨Z2613,Z6854,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z340 7),Z3722,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),Z4602,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2052 u36 36),Z5228,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2770 u125 125),Z7051,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z523,Z3883,Z523,Z523⟩,⟨(R u28 Z1398 28),Z4797,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2230,Z5415,Z2230,Z2230⟩,⟨Z2917,Z7284,Z2917,Z2917⟩⟩,⟨⟨(R u7 Z719 7),Z4114,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1734 u36 36),Z4950,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z5771,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨(R u62 Z3192 62),Z7771,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3322,Z7826,(R u1 Z18 1)⟩,⟨(R u96 (R u80 Z796 80) 96),(R (R Z4154 u20 20) u84 84),(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,⟨Z1779,Z5008,Z1779,Z1779⟩,⟨(R Z2452 u127 127),Z5850,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨Z247,Z3585,Z247,Z247⟩,⟨Z1073,Z4344,Z1073,Z1073⟩,⟨Z1948,(R (R Z5146 u20 20) u84 84),Z1948,Z1948⟩,⟨Z2655,Z6895,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z424 65),Z3795,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z4698,Z1235,Z1235⟩,⟨(R u57 Z2091 57),Z5307,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2826,Z7169,Z2826,Z2826⟩⟩,⟨⟨Z561,Z3995,Z561,Z561⟩,⟨(R (R Z1495 u94 94) u125 125),Z4866,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2258,Z5491,Z2258,Z2258⟩,⟨(R u57 Z2946 57),Z7576,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3382,Z7849,(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R (R Z4183 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1846 100),Z5048,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2507,Z6705,Z2507,Z2507⟩⟩,⟨⟨Z297,Z3644,Z297,Z297⟩,⟨Z1106,Z4416,Z1106,Z1106⟩,⟨Z1976,(R (R Z5183 u20 20) u84 84),Z1976,Z1976⟩,⟨(R (R (R Z2692 u20 20) u36 36) u50 50),Z6916,(R (R (R Z2692 u20 20) u36 36) u50 50),(R (R (R Z2692 u20 20) u36 36) u50 50)⟩⟩,⟨⟨Z472,Z3828,Z472,Z472⟩,⟨(R u28 Z1300 28),Z4741,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2162,Z5335,Z2162,Z2162⟩,⟨(R Z2873 u127 127),Z7236,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R Z621 u45 45),Z4042,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u96 Z1580 96),(R (R Z4910 u20 20) u84 84),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u100 Z2283 100),Z5567,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u57 Z3021 57),Z7630,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3451,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z911 u84 84),Z4240,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1862 100),(R (R Z5074 u20 20) u84 84),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u114 Z2592 114),Z6759,(R u114 Z2592 114),(R u114 Z2592 114)⟩⟩,⟨⟨(R u71 Z326 71),Z3691,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),Z4572,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z5208,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2743 u61 61),Z7030,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z491,Z3866,Z491,Z491⟩,⟨Z1381,Z4769,Z1381,Z1381⟩,⟨Z2210,Z5380,Z2210,Z2210⟩,⟨(R Z2900 u64 64),Z7264,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R Z676 u16 16),Z4088,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u1 Z1675 1),Z4933,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R u109 Z2344 109) u125 125),Z5743,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨(R u28 Z3080 28),Z7714,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3521,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1023,Z4296,Z1023,Z1023⟩,⟨(R u109 Z1902 109),(R (R Z5099 u20 20) u84 84),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2621,Z6866,Z2621,Z2621⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3754,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1182,Z4608,Z1182,Z1182⟩,⟨(R u100 Z2057 100),Z5233,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u62 Z2780 62),Z7116,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z532,Z3899,Z532,Z532⟩,⟨Z1447,Z4810,Z1447,Z1447⟩,⟨Z2235,Z5457,Z2235,Z2235⟩,⟨Z2923,Z7288,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4124 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1740 100),Z4957,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u126 Z2388 126),Z5781,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 Z3202 126),Z7785,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,Z7830,(R u65 Z22 65)⟩,⟨(R u80 Z802 80),(R (R Z4163 u20 20) u84 84),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R Z1790 u36 36),Z5016,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2475 u64 64),Z5869,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨Z285,Z3596,Z285,Z285⟩,⟨Z1077,Z4356,Z1077,Z1077⟩,⟨Z1952,(R (R Z5153 u20 20) u84 84),Z1952,Z1952⟩,⟨Z2659,Z6899,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z431 65),Z3803,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),Z4712,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2117 121),Z5316,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 Z2833 63),Z7186,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z574,Z4012,Z574,Z574⟩,⟨(R Z1499 u125 125),Z4873,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u100 Z2270 100),Z5504,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u121 Z2956 121),Z7603,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3388,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),Z4195,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1850 100),(R (R Z5057 u20 20) u84 84),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u57 Z2525 57),Z6717,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 Z306 7),Z3651,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1118,Z4536,Z1118,Z1118⟩,⟨(R u7 Z1986 7),(R (R Z5188 u20 20) u84 84),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u100 Z2698 100),Z6926,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z479,Z3833,Z479,Z479⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z4752 u20 20) u84 84),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R Z2183 u122 122),Z5363,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2877 u127 127),Z7241,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u109 Z629 109),(R (R Z4052 u20 20) u84 84),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u96 Z1585 96),(R (R Z4916 u20 20) u84 84),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2287,Z5582,Z2287,Z2287⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7641,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩⟩,⟨⟨⟨Z87,Z3456,Z87,Z87⟩,⟨(R Z940 u20 20),Z4254,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z1866 100),(R (R Z5081 u20 20) u84 84),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u114 Z2599 114),Z6794,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u71 Z330 71),Z3708,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),Z4578,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z5215,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2755,Z7040,Z2755,Z2755⟩⟩,⟨⟨Z500,Z3875,Z500,Z500⟩,⟨Z1387,Z4780,Z1387,Z1387⟩,⟨Z2219,Z5398,Z2219,Z2219⟩,⟨Z2907,Z7273,Z2907,Z2907⟩⟩,⟨⟨(R u80 Z680 80),Z4102,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1695 65),Z4938,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2348,Z5750,Z2348,Z2348⟩,⟨Z3105,Z7721,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3531,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1046,Z4302,Z1046,Z1046⟩,⟨(R u109 Z1911 109),(R (R Z5106 u20 20) u84 84),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2633,Z6878,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z366 71),Z3759,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1205 u20 20),Z4614,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u100 Z2067 100),Z5265,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u62 Z2792 62),Z7140,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z541,Z3939,Z541,Z541⟩,⟨Z1459,Z4819,Z1459,Z1459⟩,⟨Z2239,Z5462,Z2239,Z2239⟩,⟨Z2927,Z7292,Z2927,Z2927⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4128 u20 20) u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u114 Z1746 114),Z4963,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u126 Z2394 126),Z5798,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7790,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u126 (R u96 Z3303 96) 126),Z7809,(R u1 Z7 1)⟩,⟨(R u71 Z749 71),(R (R Z4135 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1753 100),Z4972,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u63 Z2418 63),Z5809,(R u63 Z2418 63),(R u63 Z2418 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3551,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1056,Z4315,Z1056,Z1056⟩,⟨Z1927,(R (R Z5113 u20 20) u84 84),Z1927,Z1927⟩,⟨Z2643,Z6887,Z2643,Z2643⟩⟩,⟨⟨Z387,Z3764,Z387,Z387⟩,⟨Z1212,Z4659,Z1212,Z1212⟩,⟨(R u100 Z2073 100),Z5275,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u126 (R u114 Z2809 114) 126),Z7158,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨Z548,(R (R Z3980 u20 20) u84 84),Z548,Z548⟩,⟨(R Z1471 u61 61),Z4855,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2245,Z5470,Z2245,Z2245⟩,⟨(R u57 Z2935 57),Z7393,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3353,Z7842,(R u65 Z27 65)⟩,⟨(R u1 Z814 1),(R (R Z4175 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1796 100),Z5026,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u80 Z2484 80),Z6633,(R u80 Z2484 80),(R u80 Z2484 80)⟩⟩,⟨⟨Z290,Z3613,Z290,Z290⟩,⟨Z1097,Z4383,Z1097,Z1097⟩,⟨Z1965,(R (R Z5161 u20 20) u84 84),Z1965,Z1965⟩,⟨Z2664,Z6906,Z2664,Z2664⟩⟩,⟨⟨Z453,Z3818,Z453,Z453⟩,⟨(R u121 Z1276 121),Z4724,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5323,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2854,Z7223,Z2854,Z2854⟩⟩,⟨⟨(R u80 Z583 80),Z4023,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u62 Z1519 62),Z4894,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2275,Z5539,Z2275,Z2275⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7621,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3427,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z895,Z4216,Z895,Z895⟩,⟨(R u100 Z1855 100),(R (R Z5064 u20 20) u84 84),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2544 121),Z6725,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3671,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1127 u94 94),Z4546,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1995 7),Z5198,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u100 Z2709 100),Z6969,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨Z484,Z3854,Z484,Z484⟩,⟨(R u28 Z1342 28),(R (R Z4759 u20 20) u84 84),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2189,Z5370,Z2189,Z2189⟩,⟨Z2884,Z7247,Z2884,Z2884⟩⟩,⟨⟨(R u109 Z638 109),Z4064,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u96 (R u80 Z1652 80) 96),Z4922,(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨(R u109 Z2326 109),Z5714,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u121 Z3047 121),Z7684,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3500,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,Z4274,Z958,Z958⟩,⟨Z1871,(R (R Z5088 u20 20) u84 84),Z1871,Z1871⟩,⟨(R (R u114 Z2610 114) u122 122),Z6825,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z3716,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),Z4594,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2044,Z5224,Z2044,Z2044⟩,⟨(R Z2766 u125 125),Z7048,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z518,Z3880,Z518,Z518⟩,⟨(R Z1392 u92 92),Z4792,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2224,Z5409,Z2224,Z2224⟩,⟨Z2912,Z7279,Z2912,Z2912⟩⟩,⟨⟨(R Z703 u94 94),Z4110,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1704 65),Z4947,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2367 62),Z5759,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R (R Z3123 u92 92) u122 122),Z7729,(R (R Z3123 u92 92) u122 122),(R (R Z3123 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3317,Z7823,(R u1 Z15 1)⟩,⟨(R u96 (R u80 Z790 80) 96),(R (R Z4150 u20 20) u84 84),(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨(R u114 Z1757 114),Z4977,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2434,Z5844,Z2434,Z2434⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3570,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1067,Z4332,Z1067,Z1067⟩,⟨Z1937,(R (R Z5143 u20 20) u84 84),Z1937,Z1937⟩,⟨Z2649,Z6892,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z418 65),Z3789,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1224,Z4666,Z1224,Z1224⟩,⟨Z2080,Z5303,Z2080,Z2080⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7166,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z555,Z3990,Z555,Z555⟩,⟨Z1485,Z4863,Z1485,Z1485⟩,⟨Z2252,Z5479,Z2252,Z2252⟩,⟨(R u57 Z2940 57),Z7520,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3373,Z7846,(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R (R Z4180 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,Z5039,Z1808,Z1808⟩,⟨(R u80 Z2493 80),Z6677,(R u80 Z2493 80),(R u80 Z2493 80)⟩⟩,⟨⟨Z294,Z3635,Z294,Z294⟩,⟨Z1102,Z4407,Z1102,Z1102⟩,⟨Z1973,(R (R Z5174 u20 20) u84 84),Z1973,Z1973⟩,⟨(R (R (R Z2689 u20 20) u36 36) u50 50),Z6912,(R (R (R Z2689 u20 20) u36 36) u50 50),(R (R (R Z2689 u20 20) u36 36) u50 50)⟩⟩,⟨⟨Z467,Z3825,Z467,Z467⟩,⟨Z1282,Z4736,Z1282,Z1282⟩,⟨Z2157,Z5330,Z2157,Z2157⟩,⟨Z2863,Z7229,Z2863,Z2863⟩⟩,⟨⟨Z599,Z4036,Z599,Z599⟩,⟨(R u63 Z1569 63),(R (R Z4905 u20 20) u84 84),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u100 Z2279 100),Z5548,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3018,Z7626,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3443,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u114 Z908 114),Z4228,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u100 Z1859 100),(R (R Z5070 u20 20) u84 84),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2551 121),Z6743,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3679,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),Z4562,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),Z5204,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2738,Z6988,Z2738,Z2738⟩⟩,⟨⟨Z488,Z3861,Z488,Z488⟩,⟨Z1358,(R (R Z4765 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2200,Z5377,Z2200,Z2200⟩,⟨Z2894,Z7261,Z2894,Z2894⟩⟩,⟨⟨Z652,Z4080,Z652,Z652⟩,⟨(R u1 Z1666 1),Z4928,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u109 Z2336 109),Z5734,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R u121 Z3060 121),Z7703,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3506,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z967 u84 84),Z4286,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1897 u45 45),(R (R Z5095 u20 20) u84 84),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2616,Z6855,Z2616,Z2616⟩⟩,⟨⟨(R u7 Z341 7),Z3729,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),Z4604,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2053 u36 36),Z5230,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2771 u125 125),Z7052,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z525,Z3884,Z525,Z525⟩,⟨(R u28 Z1404 28),Z4802,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2232,Z5427,Z2232,Z2232⟩,⟨Z2920,Z7285,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z720 7),Z4116,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1735 u36 36) u50 50),Z4952,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z5772,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨(R u62 Z3193 62),Z7777,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3325,Z7827,(R u65 Z19 65)⟩,⟨(R u96 (R u80 Z798 80) 96),(R (R Z4155 u20 20) u84 84),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨(R Z1787 u36 36),Z5009,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2454,Z5863,Z2454,Z2454⟩⟩,⟨⟨Z267,Z3589,Z267,Z267⟩,⟨Z1074,Z4350,Z1074,Z1074⟩,⟨Z1949,(R (R Z5148 u20 20) u84 84),Z1949,Z1949⟩,⟨Z2656,Z6896,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z427 65),Z3799,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),Z4704,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2093 57),Z5308,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u63 Z2827 63),Z7171,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u28 Z562 28),Z4008,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1496 u94 94) u125 125),Z4869,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2261,Z5492,Z2261,Z2261⟩,⟨(R u57 Z2947 57),Z7598,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨Z35,Z3384,Z7850,Z35⟩,⟨(R u65 Z851 65),(R (R Z4184 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1847 100),Z5051,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u57 Z2518 57),Z6713,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z298,Z3645,Z298,Z298⟩,⟨Z1108,Z4516,Z1108,Z1108⟩,⟨Z1977,(R (R Z5184 u20 20) u84 84),Z1977,Z1977⟩,⟨(R u114 Z2693 114),Z6919,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z473,Z3829,Z473,Z473⟩,⟨(R u28 Z1302 28),Z4744,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2167,Z5336,Z2167,Z2167⟩,⟨Z2874,Z7237,Z2874,Z2874⟩⟩,⟨⟨(R Z625 u45 45),Z4044,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u96 Z1581 96),(R (R Z4911 u20 20) u84 84),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2284,Z5568,Z2284,Z2284⟩,⟨(R u57 Z3022 57),Z7631,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3452,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,Z4243,Z917,Z917⟩,⟨(R u100 Z1863 100),(R (R Z5077 u20 20) u84 84),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u114 Z2593 114),Z6760,(R u114 Z2593 114),(R u114 Z2593 114)⟩⟩,⟨⟨(R u71 Z327 71),Z3694,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),Z4574,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z5211,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2744 u61 61),Z7032,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z492,Z3868,Z492,Z492⟩,⟨Z1384,Z4773,Z1384,Z1384⟩,⟨Z2212,Z5383,Z2212,Z2212⟩,⟨(R Z2902 u64 64),Z7266,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z677,Z4093,Z677,Z677⟩,⟨(R u65 Z1689 65),Z4934,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u109 Z2345 109) u125 125),Z5744,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨(R u28 Z3081 28),Z7715,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3522,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1027,Z4298,Z1027,Z1027⟩,⟨Z1903,(R (R Z5100 u20 20) u84 84),Z1903,Z1903⟩,⟨Z2623,Z6869,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z363 71),Z3756,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1198,Z4610,Z1198,Z1198⟩,⟨Z2059,Z5258,Z2059,Z2059⟩,⟨(R u62 Z2781 62),Z7123,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z535,(R (R Z3903 u20 20) u84 84),Z535,Z535⟩,⟨Z1450,Z4811,Z1450,Z1450⟩,⟨Z2236,Z5459,Z2236,Z2236⟩,⟨Z2924,Z7289,Z2924,Z2924⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4125 u20 20) u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u114 (R u100 Z1741 100) 114),Z4959,(R u114 (R u100 Z1741 100) 114),(R u114 (R u100 Z1741 100) 114)⟩,⟨(R u126 Z2390 126),Z5783,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3207 126),Z7787,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3335,Z7831,(R u65 Z23 65)⟩,⟨(R u96 (R u80 Z803 80) 96),(R (R Z4164 u20 20) u84 84),(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨Z1791,Z5017,Z1791,Z1791⟩,⟨(R (R Z2477 u16 16) u64 64),Z6029,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩⟩,⟨⟨Z286,Z3606,Z286,Z286⟩,⟨Z1078,Z4358,Z1078,Z1078⟩,⟨Z1954,(R (R Z5154 u20 20) u84 84),Z1954,Z1954⟩,⟨Z2660,Z6900,Z2660,Z2660⟩⟩,⟨⟨Z436,Z3805,Z436,Z436⟩,⟨(R u121 Z1268 121),Z4714,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2119 121),Z5317,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 Z2836 63),Z7187,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z576,Z4014,Z576,Z576⟩,⟨(R u62 Z1507 62),Z4874,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2271,Z5506,Z2271,Z2271⟩,⟨(R u121 Z2957 121),Z7604,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3390,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z859,Z4199,Z859,Z859⟩,⟨(R u100 Z1851 100),(R (R Z5058 u20 20) u84 84),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6719,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3661,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1121,Z4539,Z1121,Z1121⟩,⟨(R u7 Z1987 7),(R (R Z5190 u20 20) u84 84),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u100 Z2700 100),Z6931,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z480,Z3835,Z480,Z480⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z4753 u20 20) u84 84),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R Z2185 u122 122),Z5364,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2878,Z7243,Z2878,Z2878⟩⟩,⟨⟨Z631,Z4055,Z631,Z631⟩,⟨(R Z1605 u127 127),(R (R Z4917 u20 20) u84 84),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u100 Z2288 100),Z5584,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u57 Z3032 57),Z7659,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨Z88,Z3458,Z88,Z88⟩,⟨(R Z941 u20 20),Z4255,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u100 Z1867 100),(R (R Z5083 u20 20) u84 84),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u114 Z2602 114),Z6795,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u71 Z331 71),Z3710,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),Z4579,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z5217,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2757,Z7041,Z2757,Z2757⟩⟩,⟨⟨Z503,Z3876,Z503,Z503⟩,⟨(R Z1388 u92 92),Z4782,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2220,Z5399,Z2220,Z2220⟩,⟨Z2908,Z7275,Z2908,Z2908⟩⟩,⟨⟨(R u80 Z682 80),Z4104,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u65 Z1698 65),Z4941,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2360 62),Z5754,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R Z3118 u122 122),Z7723,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3545,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1049,Z4303,Z1049,Z1049⟩,⟨(R u109 Z1914 109),(R (R Z5108 u20 20) u84 84),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2634,Z6879,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z367 71),Z3760,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1206 u32 32),Z4616,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u100 Z2068 100),Z5266,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 Z2800 126),Z7141,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z543,Z3947,Z543,Z543⟩,⟨Z1461,Z4824,Z1461,Z1461⟩,⟨Z2240,Z5464,Z2240,Z2240⟩,⟨Z2928,Z7330,Z2928,Z2928⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4130 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1749 100),Z4964,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2401,Z5799,Z2401,Z2401⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7792,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40691 ok40691)
