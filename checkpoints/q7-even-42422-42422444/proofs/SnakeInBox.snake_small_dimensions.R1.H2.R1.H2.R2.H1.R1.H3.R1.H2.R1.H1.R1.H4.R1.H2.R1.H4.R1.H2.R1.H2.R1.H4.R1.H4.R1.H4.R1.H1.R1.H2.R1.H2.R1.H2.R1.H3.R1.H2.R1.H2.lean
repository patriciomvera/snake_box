import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s29038 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15704580202) (lf 90117) (lf 90117)) (node (lf 10625756950164884652048) (lf 139652204838996) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8634058124478226456714) (lf 7674728321559367811092) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 17114734827)) (node (node (lf 92919001391241) (lf 125354526933016) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121824421) (lf 9150666049822886068324) (lf 97318121824421) (lf 97318121824421)) (node (lf 1745107) (lf 1044939577489866778) (lf 1745107) (lf 1745107)) (lf 17114783967)) (node (node (lf 14026940553) (lf 1080956277062205480) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 1044926382142177288) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930329) (lf 1044943976341749798) (lf 136904298930329) (lf 136904298930329)) (lf 3260715)) (node (node (lf 48930482233353) (lf 136347495497772) (lf 48930482233353) (lf 48930482233353)) (node (lf 15235375299) (lf 7231862344203410636812) (lf 15235375299) (lf 15235375299)) (lf 15504007331) (lf 3359091))) (node (node (node (lf 1204359) (lf 119856096297032) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 131956831289446) (lf 15235063971) (lf 15235063971)) (node (lf 1695823) (lf 8191048005539336503318) (lf 1695823) (lf 1695823)) (lf 1080992568866095278)) (node (node (lf 80999653353768227677749252) (lf 1026904284635660312) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 6124985639985762959368) (lf 58827831877675) (lf 58827831877675)) (node (lf 118761551708356) (lf 1044931881311010848) (lf 118761551708356) (lf 118761551708356)) (lf 3260681)) (node (node (lf 12013756563) (lf 1116985074618155048) (lf 12013756563) (lf 12013756563)) (node (lf 855784546461073558) (lf 7453376393276635529224) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 69825364451407) (lf 1044949474168406058) (lf 69825364451407) (lf 69825364451407)) (lf 3244351)) (node (node (lf 972865490711134344) (lf 1026943867054456876) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 125907840311429) (lf 1044946173620207628) (lf 125907840311429) (lf 125907840311429)) (lf 15638257891) (lf 3506559))) (node (node (node (lf 2483134469) (lf 1053967666459263076) (lf 2483134469) (lf 2483134469)) (node (lf 1026913085091496068) (lf 1080989262411497530) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1827023) (lf 7453367393773962166294) (lf 1827023) (lf 1827023)) (lf 2023603)) (node (node (lf 1187979) (lf 8855464059666025971736) (lf 1187979) (lf 1187979)) (node (lf 3288702989) (lf 1044917586049024008) (lf 3288702989) (lf 3288702989)) (node (lf 14161600663) (lf 7674593222366639472676) (lf 14161600663) (lf 14161600663)) (lf 3227925)) (node (node (lf 1237015) (lf 9371954888128416448552) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629418) (lf 6493920523659648335884) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14967070879) (lf 7969903271426765963326) (lf 14967070879) (lf 14967070879)) (lf 3244363)) (node (node (lf 18143888236565) (lf 125356540198966) (lf 18143888236565) (lf 18143888236565)) (node (lf 12027736546106338197510) (lf 7305604288900155785236) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 132506789404901) (lf 1026904286984699928))) (node (node (node (lf 319495) (lf 9150341748868272947224) (lf 319495) (lf 319495)) (node (lf 6715398561535624495238) (lf 8855464088253328293964) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 123709085573325) (lf 7453223280784909303834) (lf 123709085573325) (lf 123709085573325)) (lf 2089207)) (node (node (lf 1140957193) (lf 15301640220) (lf 1140957193) (lf 1140957193)) (node (lf 1433767) (lf 6272631650169745866760) (lf 1433767) (lf 1433767)) (node (lf 48933972287513) (lf 7453376408669798318116) (lf 48933972287513) (lf 48933972287513)) (lf 3178785)) (node (node (lf 1253401) (lf 918834384642424876) (lf 1253401) (lf 1253401)) (node (lf 12819243169) (lf 6125012663782550487052) (lf 12819243169) (lf 12819243169)) (node (lf 123710025113761) (lf 1044953874765119568) (lf 123710025113761) (lf 123710025113761)) (lf 3440987)) (node (node (lf 6375596055) (lf 15704342600) (lf 6375596055) (lf 6375596055)) (node (lf 12101460473106039078920) (lf 6493992585651732906004) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 15772442827) (lf 9328721964)))) (node (node (node (node (lf 155659) (lf 16644104312) (lf 155659) (lf 155659)) (node (lf 10805780625) (lf 131956025983066) (lf 10805780625) (lf 10805780625)) (node (lf 44535388921925) (lf 8191246162823429537812) (lf 44535388921925) (lf 44535388921925)) (lf 16175128751)) (node (node (lf 756688309476966532) (lf 139648178307096) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128104984289447) (lf 5903588682303826657288) (lf 128104984289447) (lf 128104984289447)) (node (lf 1794259) (lf 7969903251635556663322) (lf 1794259) (lf 1794259)) (lf 140204243140798)) (node (node (lf 7674638256168252833928) (lf 112161460944936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1499191) (lf 7305703361494888349704) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275530) (lf 1044946175365038118) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244337)) (node (node (lf 84122774184073) (lf 1053954470104891436) (lf 84122774184073) (lf 84122774184073)) (node (lf 46734412128323) (lf 7453232280287582666764) (lf 46734412128323) (lf 46734412128323)) (lf 1603336999258325028) (lf 3408249))) (node (node (node (lf 1335435) (lf 139647037456456) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 136355146301546) (lf 12013887651) (lf 12013887651)) (node (lf 5302214727) (lf 6272631657866327261206) (lf 5302214727) (lf 5302214727)) (lf 1974385)) (node (node (lf 79174300680324) (lf 7822338305145354944536) (lf 79174300680324) (lf 79174300680324)) (node (lf 90068884532267569981440010) (lf 7305577260705321746440) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 118761551593620) (lf 8191210140623480274976) (lf 118761551593620) (lf 118761551593620)) (lf 3195149)) (node (node (lf 46731190542357) (lf 1008898681950765096) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220062870) (lf 7674755336560062316552) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12913288357382577569822) (lf 7674728336952530599984) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3547567)) (node (node (lf 32437539397651) (lf 1080989262411497516) (lf 32437539397651) (lf 32437539397651)) (node (lf 1026932878448541828) (lf 5903633724897170210836) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 15638257863) (lf 756688309610414104))) (node (node (node (lf 10000343173) (lf 1053968765970890854) (lf 10000343173) (lf 10000343173)) (node (lf 56628540153895) (lf 1008922871206674504) (lf 56628540153895) (lf 56628540153895)) (node (lf 62127843434573) (lf 7969930271034297679894) (lf 62127843434573) (lf 62127843434573)) (lf 135255098540210)) (node (node (lf 1695889) (lf 1053934678895296540) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 6272586614173472079880) (lf 4228259887) (lf 4228259887)) (node (lf 16577519767) (lf 7231889378995314442276) (lf 16577519767) (lf 16577519767)) (lf 3277079)) (node (node (lf 10256632912558071889926) (lf 475180) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 69823216705591) (lf 7453151215494289850380) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114587295) (lf 8191291221909447508030) (lf 17114587295) (lf 17114587295)) (lf 3244369)) (node (node (lf 1279039888305635348) (lf 136351656640566) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 44535120453701) (lf 6051252713483388846100) (lf 44535120453701) (lf 44535120453701)) (lf 132506789404841) (lf 1116976279532273688))) (node (node (node (lf 1368199) (lf 83567715909656) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 9150639015030982262860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123709085556881) (lf 7969741122048971030554) (lf 123709085556881) (lf 123709085556881)) (lf 2023607)) (node (node (lf 2214731785) (lf 1026932871938015260) (lf 2214731785) (lf 2214731785)) (node (lf 11216124826914795126824) (lf 7453223270889304653832) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 66526963769369) (lf 7453250308979743342630) (lf 66526963769369) (lf 66526963769369)) (lf 3293473)) (node (node (lf 18143619768329) (lf 1080963973643681836) (lf 18143619768329) (lf 18143619768329)) (node (lf 4765294659) (lf 7305604284502109274124) (lf 4765294659) (lf 4765294659)) (lf 123709957996704) (lf 3318163)) (node (node (lf 12819112095) (lf 119860458373196) (lf 12819112095) (lf 12819112095)) (node (lf 99740291179273090748661770) (lf 7674584206371291693076) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 129207784521898) (lf 131950724382764)))) (node (node (node (node (lf 548883) (lf 954863185621057590) (lf 548883) (lf 548883)) (node (lf 1008894837821472912) (lf 128657893703776) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114912724082885) (lf 1044953870738587668) (lf 114912724082885) (lf 114912724082885)) (lf 15772475599)) (node (node (lf 352267) (lf 8264961083723387158552) (lf 352267) (lf 352267)) (node (lf 128104447385737) (lf 7010393326728413020168) (lf 128104447385737) (lf 128104447385737)) (node (lf 14698569875) (lf 6125057710773940551712) (lf 14698569875) (lf 14698569875)) (lf 3227907)) (node (node (lf 1812127763) (lf 125355600674856) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 1044931879700398088) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 7969786166841337839658) (lf 122610245001371) (lf 122610245001371)) (lf 3227961)) (node (node (lf 119307280507017) (lf 1026937269984591916) (lf 119307280507017) (lf 119307280507017)) (node (lf 55531042054213) (lf 7674638245168773726220) (lf 55531042054213) (lf 55531042054213)) (lf 128108474179749) (lf 3506553))) (node (node (node (lf 1597603) (lf 1026937272601968724) (lf 1597603) (lf 1597603)) (node (lf 10773096719422698307588) (lf 139654620758136) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14027448519) (lf 7674593214670058078230) (lf 14027448519) (lf 14027448519)) (lf 16174948529)) (node (node (lf 139275) (lf 8265096191712208519192) (lf 139275) (lf 139275)) (node (lf 128654337392778) (lf 8191020976244990836744) (lf 128654337392778) (lf 128654337392778)) (node (lf 14967054535) (lf 7674755349754201849888) (lf 14967054535) (lf 14967054535)) (lf 3162383)) (node (node (lf 117108257235091) (lf 8855355982071061905448) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120623129) (lf 1044949471886704648) (lf 8120623129) (lf 8120623129)) (node (lf 123710025195679) (lf 7969903263730184568880) (lf 123710025195679) (lf 123710025195679)) (lf 3227975)) (node (node (lf 85231410240267290920763402) (lf 1117021358502264876) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1630279) (lf 7453160227091591118868) (lf 1630279) (lf 1630279)) (lf 15504007367) (lf 819738704125280280))) (node (node (node (lf 11074117765) (lf 1116976278524887064) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 1117018059967332424) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 53331750395977) (lf 6272613645666841002010) (lf 53331750395977) (lf 53331750395977)) (lf 8523800679)) (node (node (lf 1302663) (lf 100059182366748) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 7453178234893030866952) (lf 11879702699) (lf 11879702699)) (node (lf 1108004269683425430) (lf 7231916400593078714404) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3195163)) (node (node (lf 100615985504407) (lf 14630469676) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819292335) (lf 1044916486805815308) (lf 12819292335) (lf 12819292335)) (node (lf 53332690018337) (lf 1044943978355015748) (lf 53332690018337) (lf 53332690018337)) (lf 3424597)) (node (node (lf 2214846491) (lf 15704342586) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453641) (lf 7231844334202947633172) (lf 44535120453641) (lf 44535120453641)) (lf 136904835899561) (lf 1138716))) (node (node (node (lf 79790579942186610048679940) (lf 1080947480969183256) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 9150611997831264501844) (lf 22542605918217) (lf 22542605918217)) (node (lf 1008921229322190992) (lf 7969759136447480545306) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16712122600)) (node (node (lf 5436088337) (lf 92362869407784) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849705) (lf 1044925282630533128) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711885013) (lf 7969786164642314584102) (lf 16711885013) (lf 16711885013)) (lf 3211559)) (node (node (lf 48929945346057) (lf 125351036928044) (lf 48929945346057) (lf 48929945346057)) (node (lf 13356277955) (lf 6125039685380314759180) (lf 13356277955) (lf 13356277955)) (lf 7181492323) (lf 3440993)) (node (node (lf 14966579355) (lf 131955086458956) (lf 14966579355) (lf 14966579355)) (node (lf 129206509478091) (lf 6494019607249497178132) (lf 129206509478091) (lf 129206509478091)) (lf 876589) (lf 1105992)))) (node (node (node (node (lf 1138821) (lf 125353654517818) (lf 1138821) (lf 1138821)) (node (lf 2886000675) (lf 131956697071716) (lf 2886000675) (lf 2886000675)) (node (lf 936861435992506508) (lf 6493947550754970746902) (lf 936861435992506508) (lf 936861435992506508)) (lf 17114652879)) (node (node (lf 1400971) (lf 9150404799263056248856) (lf 1400971) (lf 1400971)) (node (lf 1044931881915957384) (lf 5534689829625983565832) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1531272257522515988) (lf 1044926383752790048) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3482023)) (node (node (lf 14161191059) (lf 136350717116456) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 7453367386077380771848) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410617757850) (lf 7674755355251759988778) (lf 120410617757850) (lf 120410617757850)) (lf 3391803)) (node (node (lf 720660063086346376) (lf 1026940568519524396) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 125907840311491) (lf 7453376395475658784780) (lf 125907840311491) (lf 125907840311491)) (lf 125909249589412) (lf 3359103))) (node (node (node (lf 1409359877) (lf 1144034161448697946) (lf 1409359877) (lf 1409359877)) (node (lf 125905424130181) (lf 9150539923744552026166) (lf 125905424130181) (lf 125905424130181)) (node (lf 14966972619) (lf 7453277321781414592534) (lf 14966972619) (lf 14966972619)) (lf 679987)) (node (node (lf 385055) (lf 8412724187497681911832) (lf 385055) (lf 385055)) (node (lf 24741897609229) (lf 7305586267904576503816) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564253847) (lf 7969930276531855818784) (lf 14564253847) (lf 14564253847)) (lf 3293455)) (node (node (lf 116558434312338) (lf 8412670153098246389800) (lf 116558434312338) (lf 116558434312338)) (node (lf 1405189058061467672) (lf 5903624713299868942348) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 140202833862863) (lf 1044953872617635888) (lf 140202833862863) (lf 140202833862863)) (lf 3408201)) (node (node (lf 86871821664394) (lf 112162400469046) (lf 86871821664394) (lf 86871821664394)) (node (lf 56630151012419) (lf 6125012668180596998164) (lf 56630151012419) (lf 56630151012419)) (lf 16577781927) (lf 954846692946640920))) (node (node (node (lf 13221798021) (lf 756688304174596120) (lf 13221798021) (lf 13221798021)) (node (lf 100617059377319) (lf 9150539935839179931724) (lf 100617059377319) (lf 100617059377319)) (node (lf 53331750363153) (lf 7453205266386399789082) (lf 53331750363153) (lf 53331750363153)) (lf 16712130791)) (node (node (lf 1695903) (lf 136347495268380) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 6125039683181291503624) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332425) (lf 1044931881579446308) (lf 53332287332425) (lf 53332287332425)) (lf 3375389)) (node (node (lf 10671546515) (lf 15704342572) (lf 10671546515) (lf 10671546515)) (node (lf 17114325151) (lf 7231799293808627335180) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457315872) (lf 7969930297422576746566) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3227993)) (node (node (lf 2080595991) (lf 14227767368) (lf 2080595991) (lf 2080595991)) (node (lf 48933166948361) (lf 7969714097152671875092) (lf 48933166948361) (lf 48933166948361)) (lf 1117020816129425576) (lf 11275427880))) (node (node (node (lf 79791760605869320014209030) (lf 112160387203096) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3288670245) (lf 8855491117547673960538) (lf 3288670245) (lf 3288670245)) (node (lf 1080987069898653840) (lf 1044931880908357658) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 2089087)) (node (node (lf 11879456909) (lf 981877083783659560) (lf 11879456909) (lf 11879456909)) (node (lf 132503030800529) (lf 7453232278088559411208) (lf 132503030800529) (lf 132503030800529)) (node (lf 16711884953) (lf 7305793449980110340134) (lf 16711884953) (lf 16711884953)) (lf 3326247)) (node (node (lf 1677893641) (lf 123151745351724) (lf 1677893641) (lf 1677893641)) (node (lf 13624729795) (lf 7305631306099873546252) (lf 13624729795) (lf 13624729795)) (lf 15369789635) (lf 3457383)) (node (node (lf 1318945) (lf 125358553464916) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 7969786154746709934100) (lf 129207314800843) (lf 129207314800843)) (lf 827469) (lf 15033524320))))) (node (node (node (node (node (lf 155653) (lf 15704612970) (lf 155653) (lf 155653)) (node (lf 10625756950164884619280) (lf 123159932829786) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8634058123378647646346) (lf 7969876226739257507860) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16175161551)) (node (node (lf 6198790635083801870468) (lf 128653061865496) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 9150666053121420951658) (lf 92919941079177) (lf 92919941079177)) (node (lf 14698586323) (lf 7453376403172240179226) (lf 14698586323) (lf 14698586323)) (lf 17114783935)) (node (node (lf 11879587985) (lf 1116985074618040360) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 6494019600652427411464) (lf 12282388643) (lf 12282388643)) (node (lf 1117015867454554264) (lf 7674755353052736733222) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3309867)) (node (node (lf 5972959257) (lf 954875276826345516) (lf 5972959257) (lf 5972959257)) (node (lf 8338874188302428700867) (lf 7453223273088327909388) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15772442819) (lf 3473779))) (node (node (node (lf 1335431) (lf 123151745351691) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 136354877866086) (lf 11476983971) (lf 11476983971)) (node (lf 5436465227) (lf 1044919786011836438) (lf 5436465227) (lf 5436465227)) (lf 1144046262452601006)) (node (node (lf 81000833945388945089052676) (lf 1053925882802536472) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 6272559592575707807752) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 118761551708308) (lf 7453340377673756033056) (lf 118761551708308) (lf 118761551708308)) (lf 3293449)) (node (node (lf 14161240211) (lf 1144006672785031208) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974220161190) (lf 7674737322161552801800) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12913153249393756454942) (lf 7453340386469849055280) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277119)) (node (node (lf 972865490711117960) (lf 1080987063388209196) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 125908377182341) (lf 7969930265536739541004) (lf 125908377182341) (lf 125908377182341)) (lf 128108608643271) (lf 9060286475))) (node (node (node (lf 4630618117) (lf 1080989264223535204) (lf 4630618117) (lf 4630618117)) (node (lf 125355399856260) (lf 981896874993221704) (lf 125355399856260) (lf 125355399856260)) (node (lf 1712209) (lf 7674728322658879438870) (lf 1712209) (lf 1712209)) (lf 1859795)) (node (node (lf 1187975) (lf 9371972893730832941080) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 5903651732698609958920) (lf 1433647) (lf 1433647)) (node (lf 16577716423) (lf 7969741127546529169444) (lf 16577716423) (lf 16577716423)) (lf 3162391)) (node (node (lf 30238650343447) (lf 8855491090059883266088) (lf 30238650343447) (lf 30238650343447)) (node (lf 1414164371814629402) (lf 7010429357724455305228) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140202699612367) (lf 8191264200311683235902) (lf 140202699612367) (lf 140202699612367)) (lf 3342667)) (node (node (lf 18143888236557) (lf 126456051843126) (lf 18143888236557) (lf 18143888236557)) (node (lf 15503777987) (lf 7453178241490100633620) (lf 15503777987) (lf 15503777987)) (lf 136904835916005) (lf 1035911486239457304))) (node (node (node (lf 581639) (lf 9371702677753190219800) (lf 581639) (lf 581639)) (node (lf 8486285992611741450374) (lf 9150611993433217990732) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 132505178595533) (lf 7969732114849716273178) (lf 132505178595533) (lf 132505178595533)) (lf 17114783927)) (node (node (lf 2214731789) (lf 15704342556) (lf 2214731789) (lf 2214731789)) (node (lf 1564847) (lf 6493992579054663139336) (lf 1564847) (lf 1564847)) (node (lf 66526426865689) (lf 7674755351953225105444) (lf 66526426865689) (lf 66526426865689)) (lf 3211553)) (node (node (lf 18143619768341) (lf 954863182198259756) (lf 18143619768341) (lf 18143619768341)) (node (lf 1450145) (lf 6272586616372495335436) (lf 1450145) (lf 1450145)) (lf 123709622460577) (lf 3490139)) (node (node (lf 6375858207) (lf 16107044936) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 7231862348601457147924) (lf 1663051) (lf 1663051)) (lf 15772442795) (lf 125353654517804)))) (node (node (node (node (lf 286731) (lf 16644137080) (lf 286731) (lf 286731)) (node (lf 123705863905425) (lf 136354072559706) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535388921869) (lf 7674755343157132083220) (lf 44535388921869) (lf 44535388921869)) (lf 17114734799)) (node (node (lf 756688309946753158) (lf 819738699897421848) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 128104447402121) (lf 6051162634893771505672) (lf 128104447402121) (lf 128104447402121)) (node (lf 1728707) (lf 8191264180520473935898) (lf 1728707) (lf 1728707)) (lf 3162371)) (node (node (lf 1204243) (lf 116559507521576) (lf 1204243) (lf 1204243)) (node (lf 4228309031) (lf 7453277314084833198088) (lf 4228309031) (lf 4228309031)) (node (lf 1558297154224275482) (lf 7969930279830390702118) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260721)) (node (node (lf 119307280507029) (lf 1080976068271767596) (lf 119307280507029) (lf 119307280507029)) (node (lf 55531042021443) (lf 7453250294686092181516) (lf 55531042021443) (lf 55531042021443)) (lf 128108474425541) (lf 3424633))) (node (node (node (lf 1597579) (lf 139647305891912) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 139653681234026) (lf 15235113123) (lf 15235113123)) (node (lf 6375989323) (lf 6493992586751244533782) (lf 6375989323) (lf 6375989323)) (lf 202317723467824)) (node (node (lf 918813498284261508) (lf 8265060162915189489688) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 95668988559498) (lf 7453151213295266594824) (lf 95668988559498) (lf 95668988559498)) (node (lf 14967054547) (lf 7453367399271520305184) (lf 14967054547) (lf 14967054547)) (lf 3244301)) (node (node (lf 10182728842672787832836) (lf 1026913080728682536) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653868811560468630) (lf 7969903241739952013320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321435) (lf 7453376415266868084784) (lf 15101321435) (lf 15101321435)) (lf 3457347)) (node (node (lf 50031738724379) (lf 1117018059967332396) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026937276495052932) (lf 6272568606372032331796) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15638257831) (lf 83571943768088))) (node (node (node (lf 11074084997) (lf 1080992562758418538) (lf 11074084997) (lf 11074084997)) (node (lf 56628540203047) (lf 1080980466318344264) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750412361) (lf 8191291199919214952470) (lf 53331750412361) (lf 53331750412361)) (lf 8523817079)) (node (node (lf 1302667) (lf 1116985074618007580) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 6493947543058389352456) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568621060294) (lf 7453250307880231714852) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3293463)) (node (node (lf 10256632915856673923078) (lf 589868) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11732412989545260630046) (lf 7674512144379207122956) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9371954918371161129118) (lf 8191327250706466537534) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3342673)) (node (node (lf 1279039888305635340) (lf 139650191573046) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 48933166964805) (lf 6125039689778361270292) (lf 48933166964805) (lf 48933166964805)) (lf 136904835915945) (lf 1143997877296545816))) (node (node (node (lf 1630343) (lf 918817891967926296) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 9150666036628746534988) (lf 1384489) (lf 1384489)) (node (lf 132505178579089) (lf 1044926383350136858) (lf 132505178579089) (lf 132505178579089)) (lf 2039929)) (node (node (lf 3288473609) (lf 1080989262411497500) (lf 3288473609) (lf 3288473609)) (node (lf 91882494582086001678942224) (lf 7674584199774221926408) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526426767385) (lf 1044928583178731558) (lf 66526426767385) (lf 66526426767385)) (lf 3195173)) (node (node (lf 2214797335) (lf 1116992771199516716) (lf 2214797335) (lf 2214797335)) (node (lf 5033730115) (lf 7453178237092054122508) (lf 5033730115) (lf 5033730115)) (lf 1013431976446263456) (lf 3342687)) (node (node (lf 14966595743) (lf 123158993305676) (lf 14966595743) (lf 14966595743)) (node (lf 99740291233317385788735498) (lf 7969732111551181389844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 925803) (lf 12214919222)))) (node (node (node (node (lf 548899) (lf 1026920779659116598) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 131956428636256) (lf 1335331) (lf 1335331)) (node (lf 112713566560397) (lf 5903651740395191353366) (lf 112713566560397) (lf 112713566560397)) (lf 15772475567)) (node (node (lf 614411) (lf 8412535036313332006936) (lf 614411) (lf 614411)) (node (lf 128104984289417) (lf 7231754255613330292744) (lf 128104984289417) (lf 128104984289417)) (node (lf 1744981) (lf 7453223284083444187168) (lf 1744981) (lf 1744981)) (lf 3252619)) (node (node (lf 10134659219) (lf 126455112319016) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841255) (lf 7453340364479616499720) (lf 105015642841255) (lf 105015642841255)) (node (lf 122060489244874) (lf 7453340383171314171946) (lf 122060489244874) (lf 122060489244874)) (lf 3277113)) (node (node (lf 88520954912905) (lf 1053958868151468076) (lf 88520954912905) (lf 88520954912905)) (node (lf 46734143692805) (lf 7969786150348663422988) (lf 46734143692805) (lf 46734143692805)) (lf 127558718603460) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 1035944471588290644) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 8265060179407863906358) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14966989007) (lf 1044926383081701398) (lf 14966989007) (lf 14966989007)) (lf 132506789224625)) (node (node (lf 385041) (lf 8412670144302153367576) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 5682272789415183171592) (lf 26941055131685) (lf 26941055131685)) (node (lf 16577716441) (lf 7969903254934091546656) (lf 16577716441) (lf 16577716441)) (lf 3211535)) (node (node (lf 117108257235077) (lf 9150503887250951602216) (lf 117108257235077) (lf 117108257235077)) (node (lf 8120508441) (lf 1044953869933281288) (lf 8120508441) (lf 8120508441)) (node (lf 15101321423) (lf 8191264192615101841456) (lf 15101321423) (lf 15101321423)) (lf 3260743)) (node (node (lf 85232590831888008332066826) (lf 1117024657037197356) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 43435608825923) (lf 7674521155976508391444) (lf 43435608825923) (lf 43435608825923)) (lf 15504007335) (lf 819738704393715736))) (node (node (node (lf 13221601413) (lf 756688303235072024) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952419553286) (lf 1117024657037197384) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 62127843418185) (lf 7010483408616565243930) (lf 62127843418185) (lf 62127843418185)) (lf 8523800631)) (node (node (lf 1433735) (lf 112155286667292) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 7969687068957837836296) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568620961942) (lf 7453277329477995986980) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3244315)) (node (node (lf 10671562903) (lf 15033172012) (lf 10671562903) (lf 10671562903)) (node (lf 12819292319) (lf 6051207673089068548108) (lf 12819292319) (lf 12819292319)) (node (lf 53332689952801) (lf 7969930296323065118788) (lf 53332689952801) (lf 53332689952801)) (lf 3473749)) (node (node (lf 2214846487) (lf 16107044922) (lf 2214846487) (lf 2214846487)) (node (lf 48933166964745) (lf 7305631310497920057364) (lf 48933166964745) (lf 48933166964745)) (lf 136905372803241) (lf 9328721948))) (node (node (node (lf 79791760533807327459983364) (lf 1116976278525018136) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288670247) (lf 8855491114249139077204) (lf 3288670247) (lf 3288670247)) (node (lf 1080978823360118928) (lf 7305703371390492999706) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 16712122584)) (node (node (lf 5436219409) (lf 92363808931880) (lf 5436219409) (lf 5436219409)) (node (lf 16174686383) (lf 6494001586253917896712) (lf 16174686383) (lf 16174686383)) (node (lf 14564368537) (lf 1044931881713664038) (lf 14564368537) (lf 14564368537)) (lf 3227943)) (node (node (lf 5972893719) (lf 131948912001068) (lf 5972893719) (lf 5972893719)) (node (lf 13624713411) (lf 6272613637970259607564) (lf 13624713411) (lf 13624713411)) (lf 6913024067) (lf 3490145)) (node (node (lf 12819095703) (lf 136353133035596) (lf 12819095703) (lf 12819095703)) (node (lf 120410282221763) (lf 7453250299084138692628) (lf 120410282221763) (lf 120410282221763)) (lf 925797) (lf 14228185172)))) (node (node (node (node (lf 1204357) (lf 128652189450298) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 136354743648356) (lf 11208532131) (lf 11208532131)) (node (lf 114362968260748) (lf 7305604289999667413014) (lf 114362968260748) (lf 114362968260748)) (lf 17114652847)) (node (node (lf 1663115) (lf 918817891968155672) (lf 1663115) (lf 1663115)) (node (lf 1044931881915941000) (lf 5682263782215928414216) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1531272257522401300) (lf 7453250305681208459296) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3178761)) (node (node (lf 10403111059) (lf 139649252048936) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322663) (lf 7674728314962298044424) (lf 135802505322663) (lf 135802505322663)) (node (lf 999919527894007962) (lf 7969903260431649685546) (lf 999919527894007962) (lf 999919527894007962)) (lf 3440955)) (node (node (lf 7969714099905612644488) (lf 1053962166686400556) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 125908377182403) (lf 7674755338759085572108) (lf 125908377182403) (lf 125908377182403)) (lf 127558718357668) (lf 3383707))) (node (node (node (lf 2483101701) (lf 1026943869671735392) (lf 2483101701) (lf 2483101701)) (node (lf 92370051022980) (lf 9150593966940080570422) (lf 92370051022980) (lf 92370051022980)) (node (lf 1695947) (lf 7453340372176197894166) (lf 1695947) (lf 1695947)) (lf 1666396739890462770)) (node (node (lf 647199) (lf 8855446045267516456984) (lf 647199) (lf 647199)) (node (lf 3020251173) (lf 7453160220494521352200) (lf 3020251173) (lf 3020251173)) (node (lf 16577667223) (lf 6494001601647080685604) (lf 16577667223) (lf 16577667223)) (lf 3326223)) (node (node (lf 954846693886673028) (lf 9371900844932887904296) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 171531867324440) (lf 6051198665889813790732) (lf 171531867324440) (lf 171531867324440)) (node (lf 140202833862815) (lf 7453367415764194721854) (lf 140202833862815) (lf 140202833862815)) (lf 3457353)) (node (node (lf 119857371897994) (lf 116560447045686) (lf 119857371897994) (lf 119857371897994)) (node (lf 12027628456416746422278) (lf 6272586620770541846548) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 15503777959) (lf 1008889885857349639))) (node (node (node (lf 7231862348606289805445) (lf 756688305114120216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005338443943) (lf 8412697194487219961932) (lf 127005338443943) (lf 127005338443943)) (node (lf 101553310987325458780586000) (lf 7674566195271317061658) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2040055)) (node (node (lf 1695919) (lf 12214255644) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 7453205256490795139080) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769429) (lf 7453340379872779288612) (lf 66526963769429) (lf 66526963769429)) (lf 3391773)) (node (node (lf 12282159251) (lf 16107044908) (lf 12282159251) (lf 12282159251)) (node (lf 1144019320927797406) (lf 7453160222693544607756) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1585320401054597152) (lf 1044949476047454278) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3277145)) (node (node (lf 4228112411) (lf 14630469704) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852041) (lf 8191075026037589147668) (lf 48933703852041) (lf 48933703852041)) (lf 1117024664621465768) (lf 92363808899083))) (node (node (node (lf 84122371432581) (lf 116558433779736) (lf 84122371432581) (lf 84122371432581)) (node (lf 26940786647049) (lf 8855464099248444571744) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728595) (lf 7305766421785276301338) (lf 1728595) (lf 1728595)) (lf 210015244697694)) (node (node (lf 14026940557) (lf 1026913080728453160) (lf 14026940557) (lf 14026940557)) (node (lf 16174686353) (lf 7674593206973476683784) (lf 16174686353) (lf 16174686353)) (node (lf 136904298930389) (lf 7453367402570055188518) (lf 136904298930389) (lf 136904298930389)) (lf 3162411)) (node (node (lf 48929945329673) (lf 126450682888236) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161600707) (lf 7453205258689818394636) (lf 14161600707) (lf 14161600707)) (lf 15369789603) (lf 3285391)) (node (node (lf 53328528777241) (lf 128657088397396) (lf 53328528777241) (lf 53328528777241)) (node (lf 129207314768067) (lf 7453340371076686266388) (lf 129207314768067) (lf 129207314768067)) (lf 827437) (lf 15301927012))))) (node (node (node (node (node (lf 286725) (lf 16107233392) (lf 286725) (lf 286725)) (node (lf 10805829785) (lf 125358956118106) (lf 10805829785) (lf 10805829785)) (node (lf 8634058124478159274122) (lf 8191237155624174780436) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16175161519)) (node (node (lf 684626317392527492) (lf 131951596797976) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 128104447402149) (lf 5460866824533992112136) (lf 128104447402149) (lf 128104447402149)) (node (lf 14295916739) (lf 1044943975536443418) (lf 14295916739) (lf 14295916739)) (lf 140204310257855)) (node (node (lf 14027071633) (lf 100066832859176) (lf 14027071633) (lf 14027071633)) (node (lf 12282388627) (lf 7453250292487068925960) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 7969903258232626429990) (lf 1794139) (lf 1794139)) (lf 3178801)) (node (node (lf 5972893705) (lf 981896874993221676) (lf 5972893705) (lf 5972893705)) (node (lf 1613893) (lf 7674584201973245181964) (lf 1613893) (lf 1613893)) (lf 15772442787) (lf 3252619))) (node (node (node (lf 1597575) (lf 126452897726536) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 139653412798566) (lf 12013854883) (lf 12013854883)) (node (lf 5436465223) (lf 7453205264187376533526) (lf 5436465223) (lf 5436465223)) (lf 1144046262184165550)) (node (node (lf 81000834017446539126980612) (lf 1080947480969412632) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 6493920521460625080328) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 972894631594852500) (lf 7674701306558673305632) (lf 972894631594852500) (lf 972894631594852500)) (lf 3326217)) (node (node (lf 7748434236364146507923) (lf 918826688061177896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220161174) (lf 7969885227341442498568) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 105785658228184424664121374) (lf 7305793455477668479024) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3309887)) (node (node (lf 1269787) (lf 1117015860944044076) (lf 1269787) (lf 1269787)) (node (lf 1026937276964839618) (lf 1044949472155140108) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 128108608643239) (lf 83572212072472))) (node (node (node (lf 2483200005) (lf 1117018061242564708) (lf 2483200005) (lf 2483200005)) (node (lf 125355601207428) (lf 1080976068271767624) (lf 125355601207428) (lf 125355601207428)) (node (lf 44535523156041) (lf 7674737329858134196246) (lf 44535523156041) (lf 44535523156041)) (lf 1859763)) (node (node (lf 1302673) (lf 11274616860) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 6051225685288554807304) (lf 3288719403) (lf 3288719403)) (node (lf 14966907031) (lf 8191102056431446442020) (lf 14966907031) (lf 14966907031)) (lf 3211543)) (node (node (lf 84022336846697872777953286) (lf 9150638995239772962856) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1414162721943142426) (lf 7231790286609372577804) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 140202699612319) (lf 1044946176975650878) (lf 140202699612319) (lf 140202699612319)) (lf 3178833)) (node (node (lf 15944730714125) (lf 128655075131446) (lf 15944730714125) (lf 15944730714125)) (node (lf 15503843527) (lf 7674539170375017906196) (lf 15503843527) (lf 15503843527)) (lf 128108608659625) (lf 1035911486507892760))) (node (node (node (lf 1122439) (lf 10200907800) (lf 1122439) (lf 1122439)) (node (lf 8486322021408760414342) (lf 9371972922318135263308) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 132506252353743) (lf 1044925283838492698) (lf 132506252353743) (lf 132506252353743)) (lf 2023655)) (node (node (lf 3288473613) (lf 16107044892) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 7231862342004387381256) (lf 1450033) (lf 1450033)) (node (lf 66526963769417) (lf 7969903257133114802212) (lf 66526963769417) (lf 66526963769417)) (lf 3244321)) (node (node (lf 13745439023113) (lf 981884780365135916) (lf 13745439023113) (lf 13745439023113)) (node (lf 12752126112) (lf 7010456379322219577356) (lf 12752126112) (lf 12752126112)) (lf 123709958062288) (lf 3162463)) (node (node (lf 10805829787) (lf 16643981384) (lf 10805829787) (lf 10805829787)) (node (lf 58829979623499) (lf 7305649324896429572116) (lf 58829979623499) (lf 58829979623499)) (lf 15772246187) (lf 126453166161964)))) (node (node (node (node (lf 548875) (lf 17046757502) (lf 548875) (lf 548875)) (node (lf 15100813465) (lf 125359358771296) (lf 15100813465) (lf 15100813465)) (node (lf 42336231399437) (lf 7969930269934786052116) (lf 42336231399437) (lf 42336231399437)) (lf 17114734767)) (node (node (lf 106507) (lf 7527091320773662916632) (lf 106507) (lf 106507)) (node (lf 97318121808009) (lf 6272523563778688778248) (lf 97318121808009) (lf 97318121808009)) (node (lf 1728659) (lf 1044946174559731738) (lf 1728659) (lf 1728659)) (lf 3187075)) (node (node (lf 1543675923) (lf 119858042454056) (lf 1543675923) (lf 1543675923)) (node (lf 4228309015) (lf 7674638242969750470664) (lf 4228309015) (lf 4228309015)) (node (lf 1558295504352788506) (lf 1044949473899970598) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309873)) (node (node (lf 88520954929289) (lf 1117004865827602476) (lf 88520954929289) (lf 88520954929289)) (node (lf 46734412161093) (lf 7969759128750899150860) (lf 46734412161093) (lf 46734412161093)) (lf 128108474425509) (lf 3449251))) (node (node (node (lf 1335443) (lf 1026932874555457612) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 136355548954736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6375989319) (lf 7453223278585886048278) (lf 6375989319) (lf 6375989319)) (lf 16175145169)) (node (node (lf 112159850864778) (lf 8855355973274968883224) (lf 112159850864778) (lf 112159850864778)) (node (lf 1053937981793255562) (lf 7674512142180183867400) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14564352199) (lf 1044942876427452448) (lf 14564352199) (lf 14564352199)) (lf 3260685)) (node (node (lf 83418980732527781374738436) (lf 7822338313941447966760) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691323417) (lf 8191264170624869285896) (lf 3691323417) (lf 3691323417)) (node (lf 123710025195727) (lf 7674737344151785357360) (lf 123710025195727) (lf 123710025195727)) (lf 3162439)) (node (node (lf 32437673615379) (lf 1144039658134208556) (lf 32437673615379) (lf 32437673615379)) (node (lf 8412670172895966150788) (lf 7231799298206673846292) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 135805324288199) (lf 10201653272))) (node (node (node (lf 13221568645) (lf 10200776728) (lf 13221568645) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 1117009263874179144) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 62127843434569) (lf 6051252716781923729434) (lf 62127843434569) (lf 62127843434569)) (lf 8121147495)) (node (node (lf 1433739) (lf 1144006672784883740) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 7010456377123196321800) (lf 4228243499) (lf 4228243499)) (node (lf 999917878626533526) (lf 7674611236765148987428) (lf 999917878626533526) (lf 999917878626533526)) (lf 3326231)) (node (node (lf 10256632915856606773254) (lf 13690830892) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11732696719070564040734) (lf 7969660049559096819724) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1843297) (lf 7674737355146901635140) (lf 1843297) (lf 1843297)) (lf 3375445)) (node (node (lf 1279038238836817932) (lf 589882) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 40136939708425) (lf 6272613642368306118676) (lf 40136939708425) (lf 40136939708425)) (lf 136905372803301) (lf 92368305192988))) (node (node (node (lf 1122313) (lf 1008889885857513496) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 9150593983432754987092) (lf 26940786663461) (lf 26940786663461)) (node (lf 132506252353681) (lf 7305676349792728727578) (lf 132506252353681) (lf 132506252353681)) (lf 206716307161176)) (node (node (lf 5435957257) (lf 11274649640) (lf 5435957257) (lf 5435957257)) (node (lf 11216124826914795094032) (lf 7969732104954111623176) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12691792317210304249880) (lf 7305703377987562766374) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3227941)) (node (node (lf 48930482233367) (lf 1144014369366392876) (lf 48930482233367) (lf 48930482233367)) (node (lf 5033746499) (lf 7674539165976971395084) (lf 5033746499) (lf 5033746499)) (lf 123709555343520) (lf 3375457)) (node (node (lf 10671579287) (lf 125358016593996) (lf 10671579287) (lf 10671579287)) (node (lf 113813212455107) (lf 8191093040436098662420) (lf 113813212455107) (lf 113813212455107)) (lf 876645) (lf 12214951990)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116992772206690358) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 136354475212896) (lf 2617548835) (lf 2617548835)) (node (lf 114912724033677) (lf 6051225692985136201750) (lf 114912724033677) (lf 114912724033677)) (lf 17114685647)) (node (node (lf 1155211) (lf 8633895965198249279512) (lf 1155211) (lf 1155211)) (node (lf 792726454291169416) (lf 7453115184498247565320) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 48933972254741) (lf 7453232291282698944544) (lf 48933972254741) (lf 48933972254741)) (lf 3293443)) (node (node (lf 10403094675) (lf 128654135607336) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841239) (lf 1044939576281907208) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060489244826) (lf 7453367404769078444074) (lf 122060489244826) (lf 122060489244826)) (lf 3309881)) (node (node (lf 119307280490633) (lf 1080980466318344236) (lf 119307280490633) (lf 119307280490633)) (node (lf 55531042086981) (lf 7453340366678639755276) (lf 55531042086981) (lf 55531042086981)) (lf 127558718603428) (lf 3219847))) (node (node (node (lf 1089541) (lf 1144030862913814612) (lf 1089541) (lf 1089541)) (node (lf 10773348921001831055364) (lf 8855355989767643299894) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1712335) (lf 6494019608349008805910) (lf 1712335) (lf 1712335)) (lf 132506722107568)) (node (node (lf 647185) (lf 9150539907251877609496) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 5903633718300100444168) (lf 26941055131661) (lf 26941055131661)) (node (lf 14967054487) (lf 8191264183819008819232) (lf 14967054487) (lf 14967054487)) (lf 3244303)) (node (node (lf 83572884127876) (lf 8043735271623384268840) (lf 83572884127876) (lf 83572884127876)) (node (lf 171527438139416) (lf 5534689831825006821388) (lf 171527438139416) (lf 171527438139416)) (node (lf 17114603743) (lf 1044946176036126768) (lf 17114603743) (lf 17114603743)) (lf 3293511)) (node (node (lf 85232590957989897410068490) (lf 12214288438) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 56629748359235) (lf 7969669061156398088212) (lf 56629748359235) (lf 56629748359235)) (lf 127008828350631) (lf 83571943997464))) (node (node (node (lf 11074183301) (lf 92369177608216) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 8412670172889455689804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62128917192781) (lf 7231844337501482516506) (lf 62128917192781) (lf 62128917192781)) (lf 7986798647)) (node (node (lf 1695879) (lf 125351036813340) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 1044919785072312328) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568218308758) (lf 7674638258362913259556) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3277083)) (node (node (lf 12282175639) (lf 15301640236) (lf 12282175639) (lf 12282175639)) (node (lf 17114325175) (lf 6272568601973985820684) (lf 17114325175) (lf 17114325175)) (node (lf 53332287299617) (lf 1044949475913236548) (lf 53332287299617) (lf 53332287299617)) (lf 3490133)) (node (node (lf 4228128799) (lf 16643981370) (lf 4228128799) (lf 4228128799)) (node (lf 48933703852101) (lf 7453205263087864905748) (lf 48933703852101) (lf 48933703852101)) (lf 1117024664621465828) (lf 125353654517788))) (node (node (node (lf 79791760605864921497911300) (lf 100065759117336) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 8634103167064992415834) (lf 26940786663433) (lf 26940786663433)) (node (lf 8855446076609906966672) (lf 7453277323980437848090) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 136905708339416)) (node (node (lf 9731940489) (lf 918826688060948520) (lf 9731940489) (lf 9731940489)) (node (lf 11879653521) (lf 7231871349203642138632) (lf 11879653521) (lf 11879653521)) (node (lf 16711950553) (lf 7453340380972290916390) (lf 16711950553) (lf 16711950553)) (lf 3260711)) (node (node (lf 18143619751945) (lf 136347495383084) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161584323) (lf 7010483400919983849484) (lf 14161584323) (lf 14161584323)) (lf 15504023779) (lf 3514795)) (node (node (lf 14966579351) (lf 119860995244116) (lf 14966579351) (lf 14966579351)) (node (lf 129206375243971) (lf 7969759133148945661972) (lf 129206375243971) (lf 129206375243971)) (lf 925773) (lf 14630838362)))) (node (node (node (node (lf 1335429) (lf 112155286896647) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 139653278580836) (lf 11476967587) (lf 11476967587)) (node (lf 112713499443340) (lf 7453178242589612261398) (lf 112713499443340) (lf 112713499443340)) (lf 1144046262452797646)) (node (node (lf 1155085) (lf 954846689523990552) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 5903624711100845686792) (lf 1400875) (lf 1400875)) (node (lf 117112149942421) (lf 8191120068630932701216) (lf 117112149942421) (lf 117112149942421)) (lf 3211529)) (node (node (lf 12013723795) (lf 819747495050919976) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322647) (lf 7969876220142187741192) (lf 135802505322647) (lf 135802505322647)) (node (lf 1826911) (lf 8191264189316566958122) (lf 1826911) (lf 1826911)) (lf 3506491)) (node (node (lf 972865490711134356) (lf 1080983764853276716) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 125908377247941) (lf 7969903243938975268876) (lf 125908377247941) (lf 125908377247941)) (lf 1892455) (lf 3408255))) (node (node (node (lf 4630585349) (lf 1035953267681312868) (lf 4630585349) (lf 4630585349)) (node (lf 125355601207458) (lf 8486529194683838267446) (lf 125355601207458) (lf 125355601207458)) (node (lf 14966972615) (lf 7674701301061115166742) (lf 14966972615) (lf 14966972615)) (lf 2023651)) (node (node (lf 647215) (lf 9150593950447406153752) (lf 647215) (lf 647215)) (node (lf 3020251149) (lf 7674521149379438624776) (lf 3020251149) (lf 3020251149)) (node (lf 14967005383) (lf 7305658340891777351716) (lf 14967005383) (lf 14967005383)) (lf 3178773)) (node (node (lf 116558232961156) (lf 9150566937645734903848) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576050203) (lf 6124985642184786214924) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070927) (lf 7453376422963449479230) (lf 14967070927) (lf 14967070927)) (lf 3162443)) (node (node (lf 119857170497674) (lf 119858981978166) (lf 119857170497674) (lf 119857170497674)) (node (lf 98531217785703672605851654) (lf 7010456383720266088468) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 135805189808295) (lf 1008889888475185176))) (node (node (node (lf 73735) (lf 7822176175558769311768) (lf 73735) (lf 73735)) (node (lf 127005875314855) (lf 9150593979034708475980) (lf 127005875314855) (lf 127005875314855)) (node (lf 101553901283135817486237712) (lf 8191075029336124031002) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16712130743)) (node (node (lf 7600842271574581133446) (lf 589852) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433771) (lf 1044923083607244808) (lf 1433771) (lf 1433771)) (node (lf 53332287332377) (lf 7453367401470543560740) (lf 53332287332377) (lf 53332287332377)) (lf 3440925)) (node (node (lf 12282224791) (lf 16643981356) (lf 12282224791) (lf 12282224791)) (node (lf 1564849) (lf 7674521151578461880332) (lf 1564849) (lf 1564849)) (node (lf 123710025179345) (lf 1044953874094030918) (lf 123710025179345) (lf 123710025179345)) (lf 3359067)) (node (node (lf 6375596059) (lf 15033172040) (lf 6375596059) (lf 6375596059)) (node (lf 12101460473106039095364) (lf 6125057704176870785044) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1117024664621449384) (lf 1035920282600914984))) (node (node (node (lf 92918464454789) (lf 119856968712216) (lf 92918464454789) (lf 92918464454789)) (node (lf 2751766537) (lf 9150666047623862812768) (lf 2751766537) (lf 2751766537)) (node (lf 6107603027) (lf 7453340374375221149722) (lf 6107603027) (lf 6107603027)) (lf 210015244697662)) (node (node (lf 10805715081) (lf 1035920280117411880) (lf 10805715081) (lf 10805715081)) (node (lf 1080961229026295952) (lf 7969741112153366380552) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709622493337) (lf 1044942876830105638) (lf 123709622493337) (lf 123709622493337)) (lf 3195179)) (node (node (lf 5972893717) (lf 128649974579244) (lf 5972893717) (lf 5972893717)) (node (lf 15235342531) (lf 7674566187574735667212) (lf 15235342531) (lf 15235342531)) (lf 15772475619) (lf 3457393)) (node (node (lf 10625473221738958618640) (lf 131955623329876) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8043708269824413548682) (lf 7305793440084505690132) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 630829) (lf 15301959780))))) (node (node (node (node (node (lf 548869) (lf 16107266160) (lf 548869) (lf 548869)) (node (lf 15100813471) (lf 128657491050586) (lf 15100813471) (lf 15100813471)) (node (lf 1679437) (lf 7674737328758622568468) (lf 1679437) (lf 1679437)) (lf 17114734823)) (node (node (lf 756683911430455428) (lf 136349643374616) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 97318121824393) (lf 5682227753418909384712) (lf 97318121824393) (lf 97318121824393)) (node (lf 14295916691) (lf 7674755346455666966554) (lf 14295916691) (lf 14295916691)) (lf 17114587327)) (node (node (lf 14027202705) (lf 11274879016) (lf 14027202705) (lf 14027202705)) (node (lf 100067571941522) (lf 7231916385199915925512) (lf 100067571941522) (lf 100067571941522)) (node (lf 52232909840411) (lf 8191264187117543702566) (lf 52232909840411) (lf 52232909840411)) (lf 3211569)) (node (node (lf 88520954929301) (lf 1026932871938015276) (lf 88520954929301) (lf 88520954929301)) (node (lf 55530236715075) (lf 7969732107153134878732) (lf 55530236715075) (lf 55530236715075)) (lf 1876069) (lf 3375481))) (node (node (node (lf 1204363) (lf 128652189450312) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 131957099724906) (lf 15235080355) (lf 15235080355)) (node (lf 6376005711) (lf 7674566193072293806102) (lf 6376005711) (lf 6376005711)) (lf 1144042963649282222)) (node (node (lf 112709673787525) (lf 1116976278525247512) (lf 112709673787525) (lf 112709673787525)) (node (lf 90068884532267570048622602) (lf 7231790284410349322248) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 117112082825364) (lf 7969849211738563002400) (lf 117112082825364) (lf 117112082825364)) (lf 3178765)) (node (node (lf 1220629) (lf 954855485617012776) (lf 1220629) (lf 1220629)) (node (lf 1107986125593821334) (lf 1044943974328483848) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12913288357932668928030) (lf 7453367408067613327408) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3350935)) (node (node (lf 32437673631771) (lf 1053967664244621356) (lf 32437673631771) (lf 32437673631771)) (node (lf 954875284410613892) (lf 1044953870201716748) (lf 954875284410613892) (lf 954875284410613892)) (lf 16577798375) (lf 756688309341978648))) (node (node (node (lf 9463472261) (lf 1144039659006836836) (lf 9463472261) (lf 9463472261)) (node (lf 56628003282983) (lf 1117004865827602504) (lf 56628003282983) (lf 56628003282983)) (node (lf 53331750412365) (lf 7674755344256643710998) (lf 53331750412365) (lf 53331750412365)) (lf 1728691)) (node (node (lf 1433745) (lf 819747494782369820) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 6125012661583527231496) (lf 3288719399) (lf 3288719399)) (node (lf 16577716375) (lf 1044926384021225508) (lf 16577716375) (lf 16577716375)) (lf 3227927)) (node (node (lf 10256524826167014998022) (lf 12214255660) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1564735) (lf 7305577262904345001996) (lf 1564735) (lf 1564735)) (node (lf 17114587343) (lf 7969930293024530235454) (lf 17114587343) (lf 17114587343)) (lf 3211601)) (node (node (lf 18143888187405) (lf 131953610063926) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035941177349128326) (lf 7969687075554907602964) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 136905372803303) (lf 1080947482513244184))) (node (node (node (lf 1237127) (lf 819738698689380376) (lf 1237127) (lf 1237127)) (node (lf 8486322024707362447494) (lf 8855491109851092566092) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 132506252353741) (lf 7453232287984164061210) (lf 132506252353741) (lf 132506252353741)) (lf 16577781943)) (node (node (lf 5435957261) (lf 16643981340) (lf 5435957261) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 7305649318299359805448) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287234073) (lf 7969930278730879074340) (lf 53332287234073) (lf 53332287234073)) (lf 3277089)) (node (node (lf 1677910037) (lf 1008906378532012076) (lf 1677910037) (lf 1677910037)) (node (lf 1597507) (lf 7231817308207136849932) (lf 1597507) (lf 1597507)) (lf 123709958062240) (lf 3277151)) (node (node (lf 10805829783) (lf 17046683720) (lf 10805829783) (lf 10805829783)) (node (lf 99739700883462732043010058) (lf 7453223277486374420500) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 129207851638955) (lf 128652189450284)))) (node (node (node (node (lf 286739) (lf 100064618414134) (lf 286739) (lf 286739)) (node (lf 15100813457) (lf 126458870415456) (lf 15100813457) (lf 15100813457)) (node (lf 44535388872717) (lf 8191291198819703324692) (lf 44535388872717) (lf 44535388872717)) (lf 17114685671)) (node (node (lf 221195) (lf 7822239225953552613400) (lf 221195) (lf 221195)) (node (lf 128104984289445) (lf 6493884492663606050824) (lf 128104984289445) (lf 128104984289445)) (node (lf 14698569923) (lf 1044953871141240858) (lf 14698569923) (lf 14698569923)) (lf 3195139)) (node (node (lf 1812111379) (lf 123156577386536) (lf 1812111379) (lf 1812111379)) (node (lf 3691307031) (lf 7969786148149640167432) (lf 3691307031) (lf 3691307031)) (node (lf 122610245066955) (lf 7453277332776530870314) (lf 122610245066955) (lf 122610245066955)) (lf 3178809)) (node (node (lf 119307817394327) (lf 1008922871206674476) (lf 119307817394327) (lf 119307817394327)) (node (lf 55530505183301) (lf 7453277316283856453644) (lf 55530505183301) (lf 55530505183301)) (lf 125909316706469) (lf 3473785))) (node (node (node (lf 1597587) (lf 1053954472319729740) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 139654083887216) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027448523) (lf 7453232285785140805654) (lf 14027448523) (lf 14027448523)) (lf 16175145137)) (node (node (lf 112159649513604) (lf 9150503878454858579992) (lf 112159649513604) (lf 112159649513604)) (node (lf 128654538793098) (lf 7969660047360073564168) (lf 128654538793098) (lf 128654538793098)) (node (lf 14564352151) (lf 7453376406470775062560) (lf 14564352151) (lf 14564352151)) (lf 3293453)) (node (node (lf 10182981044251920580612) (lf 8412634124301227360296) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8120623145) (lf 7969930263337716285448) (lf 8120623145) (lf 8120623145)) (node (lf 140202833862875) (lf 7674755358550294872112) (lf 140202833862875) (lf 140202833862875)) (lf 3211591)) (node (node (lf 50031738740763) (lf 1080992560946429996) (lf 50031738740763) (lf 50031738740763)) (node (lf 1026937276964839556) (lf 7305586274501646270484) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 128108608413863) (lf 10201686040))) (node (node (node (lf 10000375941) (lf 819738698689249304) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 1117015860944044104) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62128917192783) (lf 6125039693076896153626) (lf 62128917192783) (lf 62128917192783)) (lf 8121147447)) (node (node (lf 1695883) (lf 360476) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 7305604282303086018568) (lf 4228243495) (lf 4228243495)) (node (lf 1108007568621060246) (lf 7969759141945038684196) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3162395)) (node (node (lf 10268893331) (lf 14227767340) (lf 10268893331) (lf 10268893331)) (node (lf 96114251522628260181950494) (lf 8191020978444014092300) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690018385) (lf 7969885260326791331908) (lf 53332690018385) (lf 53332690018385)) (lf 3391829)) (node (node (lf 1302559) (lf 15301640250) (lf 1302559) (lf 1302559)) (node (lf 48933703852103) (lf 7010483405318030360596) (lf 48933703852103) (lf 48933703852103)) (lf 132506789388457) (lf 1105948))) (node (node (node (lf 40134926082057) (lf 1026904284635430936) (lf 40134926082057) (lf 40134926082057)) (node (lf 2751782949) (lf 8855464092651374805076) (lf 2751782949) (lf 2751782949)) (node (lf 1080987069898670284) (lf 7453250302382673575962) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 136905708339416)) (node (node (lf 3288604689) (lf 819747494782402600) (lf 3288604689) (lf 3288604689)) (node (lf 11879702697) (lf 8191093033839028895752) (lf 11879702697) (lf 11879702697)) (node (lf 15101272277) (lf 7453277330577507614758) (lf 15101272277) (lf 15101272277)) (lf 3162407)) (node (node (lf 1677910025) (lf 112155286781996) (lf 1677910025) (lf 1677910025)) (node (lf 97322144410151951708749891) (lf 6051252709085342334988) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 6913040483) (lf 3408225)) (node (node (lf 12819095707) (lf 128656551526476) (lf 12819095707) (lf 12819095707)) (node (lf 120410416455883) (lf 7453232284685629177876) (lf 120410416455883) (lf 120410416455883)) (lf 876621) (lf 1138746)))) (node (node (node (node (lf 1106053) (lf 9328721978) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 128658162139236) (lf 2885984291) (lf 2885984291)) (node (lf 114362968260804) (lf 6272586621870053474326) (lf 114362968260804) (lf 114362968260804)) (lf 17114685615)) (node (node (lf 1269899) (lf 8855256894083166552088) (lf 1269899) (lf 1269899)) (node (lf 1044931881915957412) (lf 7674476113383164837896) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1531272257522516036) (lf 8191102054232423186464) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3318163)) (node (node (lf 12013707411) (lf 131952670539816) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 7305793433487435923464) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060489179290) (lf 7453376411968333201450) (lf 122060489179290) (lf 122060489179290)) (lf 3359035)) (node (node (lf 119307817394313) (lf 1117009263874179116) (lf 119307817394313) (lf 119307817394313)) (node (lf 117111747289283) (lf 7453367388276404027404) (lf 117111747289283) (lf 117111747289283)) (lf 1044961022799544484) (lf 3416479))) (node (node (node (lf 872488965) (lf 1026940571136852058) (lf 872488965) (lf 872488965)) (node (lf 125905424130211) (lf 8265096208204882935862) (lf 125905424130211) (lf 125905424130211)) (node (lf 13893198023) (lf 7453250300183650320406) (lf 13893198023) (lf 13893198023)) (lf 974931)) (node (node (lf 385035) (lf 8412697165899917639704) (lf 385035) (lf 385035)) (node (lf 3288703019) (lf 7231799291609604079624) (lf 3288703019) (lf 3288703019)) (node (lf 16577667271) (lf 1044946174962384928) (lf 16577667271) (lf 16577667271)) (lf 3260687)) (node (node (lf 954846693886673028) (lf 8265096200508301541416) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 171531867439128) (lf 5682263784414951669772) (lf 171531867439128) (lf 171531867439128)) (node (lf 15101321375) (lf 7969930285327948841008) (lf 15101321375) (lf 15101321375)) (lf 3342663)) (node (node (lf 120407194820755) (lf 12214403126) (lf 120407194820755) (lf 120407194820755)) (node (lf 56630151028807) (lf 6051225691885624573972) (lf 56630151028807) (lf 56630151028807)) (lf 16577781959) (lf 83572212432920))) (node (node (node (lf 13221666949) (lf 6715371531134182948888) (lf 13221666949) (lf 13221666949)) (node (lf 100616656707747) (lf 8855392030659290234956) (lf 100616656707747) (lf 100616656707747)) (node (lf 62128917192777) (lf 7305631313796454940698) (lf 62128917192777) (lf 62128917192777)) (lf 17114800375)) (node (node (lf 1433759) (lf 131948911886364) (lf 1433759) (lf 1433759)) (node (lf 1450159) (lf 6051252706886319079432) (lf 1450159) (lf 1450159)) (node (lf 1777753) (lf 7969786163542802956324) (lf 1777753) (lf 1777753)) (lf 3293467)) (node (node (lf 100615985488019) (lf 15435874348) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114325167) (lf 6493929530858903093260) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457315920) (lf 1044953873959813188) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3539285)) (node (node (lf 6375612447) (lf 13690830920) (lf 6375612447) (lf 6375612447)) (node (lf 44535120437257) (lf 7674566191972782178324) (lf 44535120437257) (lf 44535120437257)) (lf 1080992019110461608) (lf 11275395112))) (node (node (node (lf 79791760605869319544422404) (lf 10201137176) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 2751782921) (lf 8855464095949909688410) (lf 2751782921) (lf 2751782921)) (node (lf 1080987069898670224) (lf 7969786158045244817434) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16712007896)) (node (node (lf 10805715085) (lf 954855485616783400) (lf 10805715085) (lf 10805715085)) (node (lf 16174686377) (lf 7305658325498614562824) (lf 16174686377) (lf 16174686377)) (node (lf 15101272217) (lf 7674701309857208188966) (lf 15101272217) (lf 15101272217)) (lf 3309863)) (node (node (lf 2214797333) (lf 116553870278700) (lf 2214797333) (lf 2214797333)) (node (lf 15235326147) (lf 7231844329804901122060) (lf 15235326147) (lf 15235326147)) (lf 15772459235) (lf 3457381)) (node (node (lf 14966841503) (lf 123159530176596) (lf 14966841503) (lf 14966841503)) (node (lf 129207314784459) (lf 7453277320681902964756) (lf 129207314784459) (lf 129207314784459)) (lf 925741) (lf 15033491552)))) (node (node (node (node (lf 1597573) (lf 112159514787912) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 128658296356966) (lf 12013838499) (lf 12013838499)) (node (lf 114362968211596) (lf 7969687076654419230742) (lf 114362968211596) (lf 114362968211596)) (lf 1144046262452797614)) (node (node (lf 42334217805837) (lf 1008889885857742872) (lf 42334217805837) (lf 42334217805837)) (node (lf 32438747504683) (lf 6051198663690790535176) (lf 32438747504683) (lf 32438747504683)) (node (lf 119311307415701) (lf 7453277327278972731424) (lf 119311307415701) (lf 119311307415701)) (lf 3227913)) (node (node (lf 14161207443) (lf 819747495990444072) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 1044942874816839688) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701915) (lf 1044946175633473578) (lf 69825498701915) (lf 69825498701915)) (lf 3211583)) (node (node (lf 972861642219094152) (lf 1117012562409111596) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 117111747289221) (lf 8191264172823892541452) (lf 117111747289221) (lf 117111747289221)) (lf 1612353544697692198) (lf 3441023))) (node (node (node (lf 1409392645) (lf 1035953267949748324) (lf 1409392645) (lf 1409392645)) (node (lf 1026913085091496068) (lf 1026932871938015290) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1695943) (lf 7305793441184017317910) (lf 1695943) (lf 1695943)) (lf 2023635)) (node (node (lf 81605370723245044590002182) (lf 8486529178191163850776) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 7969669054559328321544) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967005335) (lf 7453232293481722200100) (lf 14967005335) (lf 14967005335)) (lf 3195157)) (node (node (lf 116558434312324) (lf 9371927866530652176424) (lf 116558434312324) (lf 116558434312324)) (node (lf 32439015923739) (lf 6272559594774731063308) (lf 32439015923739) (lf 32439015923739)) (node (lf 17114587355) (lf 7674755366246876266558) (lf 17114587355) (lf 17114587355)) (lf 3195211)) (node (node (lf 981871590588432522) (lf 123157516910646) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12027736546106405347334) (lf 7231817312605183361044) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 9076843046387410583718) (lf 1008889885857349643))) (node (node (node (lf 188423) (lf 8412471985918548705304) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 8634103159368411021388) (lf 127005875298467) (lf 127005875298467)) (node (lf 101553901350691461298454544) (lf 7305649328194964455450) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 17114783975)) (node (node (lf 1187857) (lf 14630469660) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 6125057697579801018376) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865737) (lf 7674728330355460833316) (lf 66526426865737) (lf 66526426865737)) (lf 3522845)) (node (node (lf 6715326495144419672198) (lf 17046683692) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564833) (lf 6051225687487578062860) (lf 1564833) (lf 1564833)) (node (lf 123710025179297) (lf 7969930299621600002122) (lf 123710025179297) (lf 123710025179297)) (lf 3391835)) (node (node (lf 4228112407) (lf 15301640264) (lf 4228112407) (lf 4228112407)) (node (lf 12101424440460528091144) (lf 6272631656766815633428) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 1925227) (lf 1138732))) (node (node (node (lf 92919001325701) (lf 123155503644696) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288670217) (lf 9150639028225121796196) (lf 3288670217) (lf 3288670217)) (node (lf 6107586627) (lf 7969849208440028119066) (lf 6107586627) (lf 6107586627)) (lf 1720444884563509310)) (node (node (lf 11879456905) (lf 1053934678895329320) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 8191102041038283653128) (lf 1466419) (lf 1466419)) (node (lf 136903762026649) (lf 7453376409769309945894) (lf 136903762026649) (lf 136903762026649)) (lf 3244331)) (node (node (lf 2214797321) (lf 131948912115756) (lf 2214797321) (lf 2214797321)) (node (lf 14161633475) (lf 1044923083875680268) (lf 14161633475) (lf 14161633475)) (lf 15504007363) (lf 3482023)) (node (node (lf 87046200935750735069642768) (lf 136353669906516) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8634004080183119200394) (lf 7453367392674450538516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16175161575) (lf 15436144742))))))
set_option maxRecDepth 524288 in
private def p29038 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3e3c986ce9deb10d420d4163821a058c0a24ef3812e07c47704ef181fe021e03280869ddf04540194d8d80963632776c1e701b93bae10d823e9c4b389415442af81320aba774c04d1ae93b9e07e8e2e8d6f1adc05f4ea180c23a82772c1071dc710c406e4ee1820e3b7e21980dc9dbb0a4c0434e0f80ce383a041c18901053b6e0488e5e9db31cb434d4ed7820a037276ac49f026d3b4e74882029c7738ec05f4ed18596381a767c1071d991cfe3ca873e9d9b026416880dc8803026c2004e3d82060842398c0bf1c7a051a35ac0bf0d621ad43c987850d361cc4039800707753b2e18c835a9d9313bc1d3440581361012763c06905a60372762c0791cc6080a75fc1db011e3afa761c30b1c0d3b061888e189d7f04441888e5e9d7b0aa400781b09d7700dc0524eb99cc21bfa75bc05d07a20ef275aceb5017d383670680be9d6b1ad473080748d2b017401d82170d2a0aa235dc6bb017d3ace02e8169028d361e2a98d869d631ac405f4245848a093a757c16f1c313ab602e8271007601c2755c33d06953aa673087089d4f05a40748275058e386602e8e490ed21bdc126800f000a3862724c05d0d461b2c7244e3b9c76094a391c77b0e453a9631982fc9d47154c70fc0bf1c3e080a750c11103b2024419e831103623a5471f86d29d3f1da43814e9d85ae189a39bc7270e6d3a6e10e823a8d671acc05f4d87817e117c6c386b09d33398c0fe4e97843608ea74ac11102890a8e19e82a28efb01a43be4e938f3a1c663cb87189d2338fc3724e8f8ef61c02746c2a51d170284744c7030ed21aba743c09501f2395a742c4df13c13a0e106856c8d2b1c0c00a87690d293a0616982608efb0b4c3be4e7f88f215623afc7970ebd1e3671f86fe8f171e343c546b98d7202fa3a7c7970e9d36d637d8db505cd39f60f7835a9cf7011c07a80651c9d39e61808349068539de07b8dfe8f331e6c3cc8de29ceb06340444e73886a0372738c4410a9539be02480889cdb03d434b4e25817e389437e4e6b8f261bea6dfc04b1b7d39a62ae84d09ccf02fc71d8e069ccb1e143794e638dca39863c2869e9cbb018413a8e5c9cbf017c05f8e3d02991c5e3cd87169cbb00e40384e5b8f2a1aa2701ce0305d5396607d8e5780a202a2728c7950df938ee71d86f29c6f01847284697812a011c054468d8dde1bdc34686970d361cd471b4e558d6a02fa71bce3700e9394e3c287309ca308641274e4f82c20212726c36d0781392e0b78e009b5b01246d6469380be03ac13f816f017e1ac435a868d0d261a6c3638e4980e2000c0a24d8b8096362a723c0a105ce1aa4722c7950e0d390e04d842f01b9390671e80be9c7338e405f4e3f8f0a1b1a71ec6c71c771e1435a4e398d6e16b40a2470d8d2e1c3271bc007077937fe04a8dfe8d871e4c3614e3580be00ec07481691c0301c405f8e010d3538ce3bd86d49b6f36dc1734e159c2a1bba718c1d9028938be03280849c5b1e4c3774e2b80ca020a714c7950da11cb63c9872c9c4f02fc3688e258f2a1aca706ce0d0d71388e0308273049a07f437787930dc1388605f8e1f9c021b820ddc09703753876089815e9c371b243bd86f49c3305140388e178d8638563c9869a9c2707f409586e30d7f1e5435f4e11808e383e0c680849b4b026c6d24e0d849a382e34b86f69c130b7c19342458dee02fc34b86b8847b08f400e8244837f025c0df4e07843209320dfc11b037d38161738e03817e1c14700c7930d6137fe02780a89bfb0314063835a9bf701a416f877d84360982044c06501111a6634c877c9bf3192c33e8d6b9ad619b26fbc01f006208ea6fac04d1af537ce04b81be9be319a40aa83030649372627284571b9137be2788672844f089411386489bdb02040d04deb83f615626f4c155064d379e326866c9bcb06ac0e44de38c9619fa6f0c3030065377e32e86729bbb08840194ddb8ca619fa6ecc5570e9e1e5c3b746dd8dba1d463c687509baf171c6eac6590ce11d763cd875c9ba7171c33742f385f60bcc06e4dd185b60aaa6e7c2d9055937361ce84169b970fdc20b4dc98cda371e2ab84798f161e343b8446f88de032423c4dc5803600bc1d34dc3843a0aaa6e0c06501fe0a340414dbf80ca0a440444dbd822e04d26c1c3791b0536ee04d843706f210126dcc113026936de3778db58f261c126d9c0c901b208426d8c3cf164d36a66d484d09b5f01ac33283c69b5b019407e8193010936ae39985ad8ef61b222d1c3c70b4616b43244da983d619842a54da7819e03540194221843e088432444cd8cca13340358437078d369621c84049b47196c3374d9580ca04146ca4da18c6a0b5c6cfc44101b9367631e8643099d366e32c86749b3303f40f3818d0421365e07e80651b2b065c04247658f261d926c9c187022604da6c8c6570ce5363e2b0843308ed363603280ff051a021a6c5c0650522021a6c4c72d1b0f1e4c3a24d8585ae18926c1c09b086e0ff2269c4d30c7e13326c0c4cf099a19946bf4d7381360dcc6b94d7f886235f60358371078d35ee0328101010d35e60f585610866152a6bbc06508620f1a6bac065020202126b9c411085e0ff2157c2dd055d35c611182aa9adf191c31f825d064d35b62dd8d629ad71e1c6b4c79b0f31359e2428487006535964ad85f1144d358e11182d904d12976229845714b9) (ReplayFast.packedGroup 6 0x44402f8e309bdf07447034dd381ea011c7154dd180d23a026e7c65b1bdd370e04c8dce9b7b02646e84d8f80aa36f26b8c0991b8535b60828d8e87fb026c1fe40af812a02ba6b1c0691ad90986034826087ff026c1ff44038136100a134c06904d10996034826484c701a4131426780d2099a155c09905550ab604c82ac8df702646b842b181320ac21e3c06b078d057e033815e8117019404540ab812a02aa056c095015906e604b81b8837b025c0de46598cb2374a37bc1011b151bbe0268d968d9301a46b1469f808e03d4717452185c639ca042c521010a1a7c67a444981de086404782c702ea397434d87930df6112234fc3651a26086463e808f1a460b1c70e8bfb0d3e2e5407282b5007e0714746469f98fa38745fd8d130432023c69182c7012a03dc05f8b1301d63c3c0b08e5d0d361e4c37d82a50566395c66d4449856e0a9205fc0f700ce3842042c521010a1bbc78f82c9017e11246338ad116d631bc62c8275011a0ad410c82a50dee3a2a224c1db0892018434f8b051716326c0758275006e070c0bf86b19d3201c234fc08f05920cf410c82a90d3e09d472246a9973a12e45cc469f85922b6c75e8a948893023c1648ce915f232545c4833d01d6070c01b82b50d9102fe78b8c6f17162c1470e8bf302f207146748b0504ea03ac03081db011e00e41648e5d0d361a7434f87930f2a1e1435886a90e1202fc05182ed080e108431484491e0a346278bc2c901223c5c6338ad116d608640758275056a36d278bc0911c3a0b240ed833d1e42086415486ff0f0a3c5a791caab038a2a52790c09117122fbc15a810f038a0a9c36a81b09c3b079c03381871c391bbe04286ef1e3f31d467786f39a1e023c19e82cf04321bca703c08f021e07040d846ef810a14847038b050dde0d92762c55507b63b1278ec58300651bbe674827501d60184164809501ee3c3c0b0818717e60c2c72e869b0f261bbc12682151cae332a703ce0706c93c6e27283388de70aa437f87850de539660ea827501d608640308091059202540ba8e5d0d361a7c3c987850d621bec3728709017e0a9410182ed0566113c6308e59190d3c660ba81c11e271b440fe4e0781220b2404285211e2608647878161030e3c5c3c286ff05520cf45688bc31e2a38547034f1785921bce3798e0780c20c2c77d8e069e2b03ac72e4f1381ee0b24042852115f2319c02e80eb067a3c3c0b0818717de09fc01c80710d361e4c37d834e9e1f079c781c06702be03dc7814f0981ee02a2781c01b015302540544ec380ce079c0c6815e9d570b3c37ec08f04320cf415486fd0f2a1c7c0ed830b1d550216290808506c93af607282b503861c0a74ac10b02261c84748ce91038607045a44e9196f607145ea470381220cf415487030ed21abc390800301413a2e1648e229c8b1bfc3c286f300c20b247614e2381de0b9a6dacdb5054938661858efc9a0f0ad41598b828e4302440ed833d1e1206c234bc0fd0d2d1b4604886e70dc61dec3ca87010da23af237bce450df9021603381e7031a057c00d80848d933a2c153408580ce063407e80848a43148437b8cf51a4631f46898c3b058e076410c86c9194603bc7368b9503860c3c0b58e228d93086408881d9011e0b1c03086c9172a0ad415286ff0f0a1bcc18787208d930b1c030830f04e6381c37a877b0d9205140b38e7717f51bde37b8c7519de343c61c808f03b60cf4167821906223c3a37bc2c91cda3c0c6838c6f186e2e2c0ed81110622039437b8ccb1c32326c0e1816b1c9f076c3698e9103f93866025806501fa393c18886d30d921dec37a8e948def018410a826d049a1bdc3b486cb0299341e1648091043238646838c1c9c330864048806105920c4478983110432024403082c9067a38641544f1396d60ad41528e199c321bfa781c2c919d2319c6178b890122076c19e8111056a0a9c38187690dae06c40e181c5192a3bde6d68bee9d2b01841648273049a084c10a8ccb1a3e0a4411d4e198f0a1bcc3904d07867a0aa437f87850de601841648ef90e4309cc70346d383b601841888e948a4314847818c7c8d8f00c401782431b9a04f2290cef71c3233bc6748af918ce30bc77c8164869f024404a82a9042e395c65f41658222076c075805d067a02441648165036a0d3c68386c702d2325407b85208d8f076c02e82c91d2a1b1c3c287211d5514860b081711e1a34121a7ce5f029a14843658725069d059602e86d30f0a1b1c74a816902ca3254788ce7717dd386677b8ef91c313c2e2b184769c330b3c7858ad118ea3074075827503be3a9c70c8c5902ca39dc5e14f0b859e023c0ed8f0b067a0864787c2a90dfa1e5438f8eaa9e173c2c6874f0d83d6157c1084f0b859e076c61b8b051d5f09d47574f098daa0aa2783c54b1d1f122428c46d59d1e1b52782c10508e53bde77b8f0303b63be47828cef19d22be461782c904fe03ac0b78eab1c921c963b487249e0b076c1678efb1e0a2c2c61c8b8f02de038470c4f05859e076c77e8c37160a3abe0758eae9dfb0b3c03081db1d563bf47034efb84e63bea781ccf51a462c4c61d82c701d609d40b78f0183b23bfe1878e189dfb1bcc3c287209df709dc5854ef986160c346174ef798ce31f45688c75183a0b3c13a831101d605bc0ef8e188e871c9c3a14dc180963702041c0490105)) (q (ReplayFast.packedGroup 6 0x2ba2744c42d0d7139661878c2f9c22386c7034377808e38ba119c233192a30bc72c83769d0302a409e80af01f6373272ec5910755396613582791a1232fc0258e5902c236fa72cc0ef03a20b146918b89038607f43718e5b1ca20ad472bc0a1000a0a92691c0f5010d30be1198c9501de348c57c8c2f00ba03bc0e882c5012205fc1538cbf00a2391c5f78e57007a33ec05480fb1a0633fc03c869b0d421a8c39e86e70e1a080c22782ec9caf017407782c5012201c434d86a10d461cf4373870d0152080c17680fb089e340a723c1d1038200e43584e358b2208f2682c415015533fe1ed83d11a0a342467f849f0b220dc41d54d93842e00ec1528eb900e1348e1198c9501de39b4617cb890386023615a82c501220234002879a8e0f010410b80a11d120a92153c0910566348a119c2c5010a08cc5c482b501ca0a9c1bb826b01fa11245f781c5021e00fc05086ab0d4e1b0473582a5042e32fc0258e2b02c204aa153cb8901ca0ad416282a717de071401f808c854f2e240728dad15f200dc1538161030e01c4617869b03b204443618146854f38d465f805503d200dc02e80e5056a0b1404882e7011a1c2438387051cc2396c728807100ea0294153818502de069c6828c2f0e7a364c22284ef1a0604141084e3581ca0ad40488d23842e1e6a1bbc27f15f10dd61bb83750c9111360388e171c0d08ce7368af904fe08cc3638cbe84673c440bac2c5056601140b2c217054a08c437686fe810b02140b281750466348c63a8d0f171e08642268c9f0386038c381c2bd0e051136691821907662fdc166833d06120aa437f8e65049a09ac77d844981fa064c0248e2a87670714194423386ca0594139808502ca1124637817517160c840728d1303b6023c16380610612391c58280371c6a1bc47058e2d0466396c35186b90e0a332c03a807108420bb43ba8185089a028c68d8d19080e0ecc726c10508e138d65c58321160a0b1c184824d042a332c7268775838a2fcc0c38e34846700dc07286f10dd6396c10a82bf046617e43ba4e4d806e039416382c10119391e07e818d1b6f36dc6658e3b809638ba6dbc0e5058e085415f8db7049911260b282c702ea0214184821908922dac15a8e3b0549112610c82c7089238ee37f8e6504e60932379ce651c21112615482a5067a0ad45ca417582ca39b40ba8d230de631d20bdc1691c0d05d67368165010a0c242248c6f1a262c140ed827501d605ec64d877902ea30dc5f9804f1c7605840c58d1b1b623464722c0fb015138ee0bf830904ea0b1c722824d042a38ea722c0eb1c161a8c7568e3b9c6a332a0bdc3211a26076c04783091cee2fcc087817b042a1c7e66586c780a23c221d9c55f0ac634742138d1882f739dc5f9803901d609d41638061049a1bc470586a30d721b1c0bd80750d1e346c1d984b91a2d1b1e075827500e200d4784444982ca0b1c736808506120864363871f162631f465182750ef211247088c3b17f61bc472882a50566336c0aa8e348e3f086416383091c7609d4568833d1c620aa4728871e9c77086416383091c221bc437a8e0b1ca21b9c38986a305520a9419e82b315a2316463080eb1cb21de40ea8bc3183a38d40b0818b00f2080c78d8c889c6b363c6dac66906451b1e1848db5162609d47088e0b0d4639dc3638bfa9b6b0c2477d8219058e38443788e0b1ca21a8c154833d15a239dc5e186c782f23c521a5ce3505510ca6087872086430c84320832882cb02141848c6719ea33a4677833d059a05945c482b5054e1c043918e3082cb319c67a81db19d20b3419e8cef010a0c2404a8e6d15f203ac0b28c2f00ce38ec64a834b1b6a1c7c5f78e51009e044c1548213042e00cc65f834f015e03ec3634e3b98ce076c19e80f7059a0d3c71ac7010e460d2a6dac1d11e3136c602e8ec48f370b146da4703859a1c0a363c01f0d8d02360468e46848b0184122479780c238ea2d1c06b0b451e560248e2e8d2b024434a468d80c61a323c9c1d31c69133626684ce8e430b3439042a381220a8a3c2c2cf1d7d1e0e2158e4c82c7074c0b1478180d63b723bfc06b1dc91dee0e98eb28ef3074c7534777884a3ada3bac08d1d751dce1ed8db080eb017403a407180ba01c203bc05d00ed01ce02e807280f3017403c41b1811e06c2126c0610499029604680a4854b024415241b3811e06ca0dac08f03690ef603183bc8143023405043e981260fa21ddc06307750f0603183c0877f018c1df425180c2094212ac06104a9093e030824e84a70184129414d80be05320a3c05f028d052602f81488297017c0a5414580be05121f3c09307cd028e04680a28553024415443eb81260faa153c091054d020e03380828db71e5c36d40158f0a00523acc7850eb11c463c287108ddb1e1437646c18f0a1b0239ec7931d611a2e3c9868a8e531e4c39e46df8e521b7a3b5c7750ee51d8e3ba87628eab1dd43aa436f8efe0dba3b4c77f0ef11cee3bf873a8ecf1dfc3bb46918f361a42393c7270ed51d2e393874a8e2b1da438a475b8ef61d9a395c77b0eb51c4e3bd87128dcf1dec373468f8f2a1a3a375c7950dd518ee3c1863a8d231e0431d436f8e560dba00ac69100291a3e34780148d171a2c00a46b181d201743584e31867a076c166834a82eb01740e880eb02ea09d401c81c10d6138460308ed09c0f) (ReplayFast.packedGroup 6 0x6140b781791936346c61b8bf31cee38745c58309063a0c5425a8037095e12e468e86491a2e077421686b90e7a347c705869b049a01d410a83cd1996345402a858d093e1abe1ba83aa892b05841398c6f011e0b1c0308495193603bc0e88177030605ac5f98d1b186e044c0f9815f096a12e41848d1d1a2e10b435c8e0b049a347c10a8dbf1995125674c8b8b01fa05841398495186e36dc07e816106123b0c00d8e2e892b059c6d68bf2830f08cc0ba827318de02140c38c9b03a2125458286af17161bae01b81c30d611abe03082c7011e09cc07781d11e0230dc3578d19025e3912357cdb11a3612d468e84271d45125664d8c6f092a31bc64d80ef058e09cc0e881c303fa1ba438682c105cd12565c580f5012a0b1c24a8f0f186e07cc03281d101de023c030869f03122fcc0e0869783fa1b8476a873c892b074407786c30dc207f40e1818f9cda2e2a0c3c23302ea09cc63782c7030e037c07980e501d634645c58b05008e1abc24a8e070d96382c12682150f36332a0c3c08503d208cc0ba827318de0b1c34b8b051e0230dc3758b8b006e01c434d86a30e5a38b438681870176077468e87b7031e346c5828273058e0bb431484c51a2e0f4c655824f00260ef2655c59d1147110478a47b784e62c1401b80710d3638b439682c71e0230dc3db801b02be12d426283091a36345c12683d300260eea3dbc273160a00dc038869b1c5a0b1c7808c371e4a0934109821519962c1411d82430532173c2c88d6d1956345468c83d71145061e1398b05006e01c434e86bf058e3c0461b87b7030e2fcc0878e0e8f6f0184163808f04e62c1401b80710d361cf47168f01186e07a479282530b3a10840338b0503d23c9c68e8427085a346468b8d7f05c612e468a8d1b07b21edc76b4f278b3a10842628d17084a346468f862d1e293c96582803700e21a7435f830902be38740858bf31c1f071409546eb82ea08cc63782730d2e1baa6cfc31d062a19221b7c36f0c751bae582812f1e111b061718d9e871715dc2f4412f811e018401a804f00a2014c0388bf31996345434e810f042a1afc375868f025e0e2c11a469782ea31bc34b8b8b1c1e00d4024804b17e6332c08781c5057e028409586c10d55383e0ba8697171608cc6378ee7031a064c61b8e0f17e53c7e70d82529c1f00fc0e2810f061e381c36286bf02551e6e37b8d1e8d5f011c07e830f092b383c61b4175846608640ba82b501ca0244139879a82eb08cc24a8b6b04e61abc0b08f1f02ea05fc34f8ad09e3f058407b8e77178605e41bb8ad08d5f08cc78f86ae9e43062471746af892a2dac62c823304e61a5c56886af0d8e318224ac233092a3c7e13980ef0432024415b879a9e3706246dc4f1987b6155403c8e6303fd3c5e75f8e109e2b1a1c7684f0f861e381a383c2b90e0d08ce633823319d1341607d8035007a34146934edd9dba10940358d2a9e0b0dc41d343a980620ea2772c73d0d761a6c39b8ee482eb05d462c4f0387b601e2772c075000e0eea76ec4271daa07dc6994ed588420b8c06e4ed185c61892655c5e90aee16141214495846609cc0bac23304320b14042817501d612546558b7b056a00dc15286ff1cc232cc03846a980e201e401b8ebd17360f6c1e886a89d770ee42138e81973213145cf4cab86be021224ac17501d608cc1628085092a32ac659c09102f22f540b08061030a05bc6598c2503e6044c0af84b5061212e465a8e11195e07747058e88995712540ba80eb0466086416280850d5e324c0288ebb1cb230940f981131da2031c07d8cb11956062c65983db00f21a6c3518e2d0e1a093471b83090b3a0d6c33082ed0ce618a465b8e810ba932ae07d8cb1022601440af83091c22382c351807100f200f41ed8cab1daa32ca768c6af1926014405446d583621b541544ebb892a05d41198219058a2f5478a869b1cd60adc1524eb799623a362138687196912560ba8233010a125473b81791d193ac611082429d1b03ac15386c717cd364e730807499cb10fc6be44959b261b1c3578e59185a063c0c38ce517ce043c78a80390d3a1afc784805319ba12540974d938d8e1abc0f48219058a39dc7588be71e2a1a6c716824d06123c0a357c0eb058a0acc6c941758466086404886af1d1a05d45bd82b501ca1e6a0bac1611d6e037c0728a951c762e0c0ba8dad16913ade10c80911d6e3aec54a4eb782c203f471d8eb69d770ad43cd4e8d8d5e0584746869f15b53ace37986fe9d1b1abc74c8e771d193a6607b8d0782c20dda357c2330d5e037c0728e9916f62a54683804b1c1e3af2683c0e504320b146838b83054a1bfc732824d06123af40ba8e1d16913ac672c8c2d02ea2ec2357c23304320b140428e991d762dec56d82b5054a1bfc74f8e650d5e09341848eb31d62396461281f31d8b044c0af4eb396f63a447598bd49d7708641628ebb152a0ad415286ff1d3e38fc73286af049a0c247628e1d1576076408881469d8b2a547918eb315553aee6d68eba9d7f1bd438983349d7703f475b804b1c5e063475e82b51d753af672c8b5a9d77086416282a51d3e1abc72c8bb116b600fc0e280a09d7310fc06e4eb784320244153879b056a2e0a759c03f01413a661198e99009e39dc56d80f51c5e3ac60c48ea69d333a647368ada9d4f39646124e999cda3a3655581750d8e))) (q (q (ReplayFast.packedGroup 6 0x6c40ff80031ca21a9c3598447014500fe05f82cb04320244030808502ea31f4568803f18b207547368b6b031230740ca830b03fa1b9437486e11cca1c9439e8255069a10842ce8679191a18bc6c24195838e2f0c0248f1a831339b45b5803f18b20b2c030831103122f0c0e381630d8a396c72882bd1cad06261888e6d16d600fc62c81d5059602440308049031231846e081951912323437b8781190e320c2aa84251c3d1c0e37a868f8b5a052a0c4c2cb04320ae415286ff1cca1ac4708403f859608647368b6b007e30740c68dc118c20ae40c4403f8596086418881df007e2f0c224826b051a384463086f105723944152403f859608640488061007e04340a286c50d9616b43478e0b0d6e0d9c12a8421077216741e38c82831309bc152830b1d6505d605f8219010a05d43cd8c3903121c0c589418985961c1c0c48d8d19b50626165870704320ecc7508cab19a606246e08c9f192530e604e82cb0432070c7488adb1946012419e82a90dfe38fc3698c251d2a062409a479b85960864677879b16260cf41d98c3905511e6e165870719ea336c146804b1cea1e6a67dc2d70c5e0bf267ac2cb04320cf439083b31d420aa408586ff1cca33a40c68ec31b820c245f38e1104d61122677c09d059608640e2819316263c8c11ac33d055208d438041939d562fec0248449032609ac72c8db9187533a65d8844904d63be4708479b8f3630ea669cc9f17a932ae64f8c2498731c0455582358e4608d23cdce590d6309ac04346ad86163842222c0671dd905d60ba80be870f076c0e88ca2869739b40548adb009e07045554175810a0b2c10c8175063b2e5414fc33d03b60c2c1a541759d0e39b45748b1304de386205fc08518ce33a40ba8af9017e2e2418e879b192a074435682d501c200dc02e808f0d6207f413586e50dc61b9c13e8e611cb638a46848cbf00e6028405184450d6e0a7c6f7862f17de0bf41c381071a0511162038421088a340c083863308e51e6e042836106391ab60e1836119290c760ba8af9017e2e240708ce918ce33d4166833d063a0d3c3cd8c948d2b036c238438780aa0f5c67f8cfa869f0d8c042431d817e319c5c4808503860d8c64a42359c620c2470e8ef8817f05d457c80bf010a3a1c13e8cbe817f02140ba8af918ce08d464a831d069e00ec05f434f83a21ac20d8c33d059a1b3c73581b1001e0aa218ec0f9038237fc5f741b1867a076c0d84235810a05d46748c6718ea2be47438cbf007603e4166833d069e1bfc73080771e220d3c37f86ed0076085c0878695046a0e1c054805319f505d60428ce902ea1ab45c48c6718720c7464a4c9f859a0cf43cd4c39971209ac674844917de30e463ac36119e930e61d98213042e32fc025823a8d5b05d4135808501fe011c043417598ce33a40ba8c951cda2e24042831d863a038c0e181d100820ae405086ad0dce07f25fbc1f70d812e3e3128623161715f42f4491d8aaa116a3dbcef91c611e6e0e88f128d2f0da41dd4175810a0d840ba4165807e0592290c60301b90c766c68cbe830f03fc1bb417599d2319c0428cf5067a39b45c48175197e0a340258e7506423be448e4175842e0ecc77b40bf9d0e32fa042c17519de31d468780610596023c04280bf16163bec0bf818502de05e464f8d3118722fdc73b8e1d171e0c2425a80e11c2234cc25c8e0b03ba3a2469540bf82c233bc05f826f030d02fe67780bf01be058468782cb1cf61e6a05fc16119de343c1658e7b171e02fc6558c9e830f334c6df8d34817f33bc165831d02c23b9a042c17518ea343c6778085017e2c2c77d8e5918720d7c64f81d1030e1bac5c7418781d207440f9808f0596018429080fb1a5e391c6d88bf71a62044c0c5815f0612061c7334521812a03a40e881f300ce023c16580610a4234ac76a873d0d3601c403c8d0507a234ba290c0950a4203d4697452181d2074404782cb00c23b7439e869b00f20f6c25c8d3081eb07cc0338520817f05d46778d0f059631d404280bf193e1a5c135826f1a6a334c02586f71a5e021c04480c7019203d45c781c31a2a10943db8d2a9a2b03c40e8808f00c21cf472a86e11c7e07fc78785551872064469847b7884e34cc34385a90c4e0f1c1be85e88d2f05d405f8c9f19de343c10c8c75011e01840428e5918721a5c06f80e301e22e3c69780471c5e06245fb810f03821edc6958d15008a04ac35e80ab0d1610541b48d268f6f31d464f8bf70382043c687808f08621edc68accd30dee34d23dbc21905960184022812b0d7a38b43458e3706ce16741e3469799de31d472c8c39193e074404782cb00c234540c48bf703821a5c5c7870719a6345c18e87b69a2f064469881011a5e15540ff86e1030e1cf23dbc7b7010d1a5e0f98065012a03d416580610d2d34566778c75193e0b2c34f8b8f1957070c18e870719a602243dbc2911a6902fe0ba8cef01fa02fc135826f19a612560258086817f03f40ba8d0f19de0b2c63a8e591872063424a80bf0f372e3c0738d2f1dd2349c0218e2f0096334c0b2c2b902c912560ba8d0f19de31d472c8c39031a03f416580bf171e38bc18ec04900962fdc6698233838a1c1a0c3c425084e34ac2628d32817f05d46878cef18ea396405f8c38825701140954175810a08cc03082c702ea31bc0478273030e125458280eb02fe) (ReplayFast.packedGroup 6 0x2cc097804f01be020c3588e591e4230ea041c2190166037c19e82a90dfe1c0473287230d5a09ac04187b6814302840228085017e086401f80b3025604be14f8b12825702cc22482931a8a1124135812704320cf475082a90dfe39946748e1106123872050c045024e02fc10c803f016602140508c39063a021405f803f008a02cc06f8127069602866778193152a062c0fe812e808b02fc10c803f016202cc06f80850142069c0ba83290dfa2fec651810f01e234fc6c68cdb04de011c10c8061008a04ac35e80ab1c5a1a2c20a8e3706ce34ec2ce8d7706d234f2194c28d021e1c8415ecb9501c6328a146cbd501c62d220bac0bf0432021401f80b30142069c7368175031a37040c481ff021e1c841378cda8313028c5fd8b9502ca336a051c219014505d60ba818901ce30ec69f8e5904de351437b8cda834f2c4c1948aaa8313086475081a682eb2e547508b5a814302840ba8e911d0e07fc0e0818883ff09bc5f34175814209ac10c8cef02ea07f454a8b951cea09bc02581ac83fb09ac74381fd04de2ba20fec0471ce905d610c818b1cda2e540ba8b5a831708645898abb02eb0cf4369878d055102860ba8219014602820bac12f19de39b470c8b94825f086458980a3867a0c2c75982a881432fec0e08ca2807f00fc04280bf02ea0284637827701462e2c1b08c9b03a21baa051c27718de03e409780a8814305d401f8c6f017e021468982cf04ee0c2c78081a9186e332c05182cf04ee0c2c0d48ccb007201c434e8e5b1d0e2e2c0e280a081472fcc0c58b8b006e01c434e8e5b03fa028605085fd014507f60e18c9b0eea38720c5c2cf04ee0c2c0c581a9842a3ab470a824c82eb02141ae8174832b10fc1e34175810a00fc58280bf02ea09bc0d44175807e021458280bf032a021401f80bf18de344c0ff817519963704025828d17160c2c07f81fd1936070c7278c370d4e054446341ff85ae02120fece7508920c845f981c5118d06a66c68cca832b344c0ba818b9d0e332a0bac30b059e0854096cebf049900fe05f8085007e04b40ba818b16d609dc01b82cb043201c434d8e6b057a0a920c5c27702ea062c1b780f9012a0b547168e1106c20c3c62c8c1d03ae0cfc2208c8a831703e404a82d506de0b2c04880611c5a1cf47088421061e0cfc60e417584ee062c0ee81d1039e0b540ba836116f632d401b80710d3638b470883090d0e0d6a0bac18b06c203e404a81dd03a2073c0ba8cb500ce1b020c5c277032a0b54165809100c20d840c580c5020e0e1c0d4803716f62e6c6d88b9d096a1aa45cf869b084e1cf20d4c21905960edc154809100c201c434d86a11c5a1cf43738e111c6e0c241ad8eb70dd607f45cd81a91d761a2a0c5c2cb05aa024403081ff0d361a84716873d0dce38442108309070e07cc19f835b004e057c1c4803700722dec5a4820303162e742a88687173d0e2616a821905960edc15281ff0d3638b4708830905520e1c0f9835b00c2024439e8421067e009c0af86a10dce0e2437582b91d1a32c41d683b98c620bf21d6cc93051e32da1c4c2cb1c5a38dc03080910e7a08645bd8e4703fa080c5a481a903161a2c5ce83b90aa23a021c3c2cb1d7a1bac1c341ff80e207fc01e8037172e2e841478e3483ff3ab40388037170506561b0827705aa025407c82cb00c202440ff869b0e7a108419f86c3070e0e247238194871303e46ff43879e02309219fc06703e603720ffc27701f207fa096c03f025a021405f833f18fa09dc5b5803700e21a6c71686ac86df1a6c7568e8718c10cfe63e827701f20c2c7088e0b0d4607fe0388035015106ce33085350d1104b601f80bf059602440308085025a03e40818107070e06cc5ca8ca31a7e00dc0e182771cb23c640388c3b1a821a6c25a873d084e350a0d9c3870596086419e82a904ee0eda096c03f017e09dc09641ad97060ecc5f341a796b60ecc5d8412d807e02fc165821901220184042879b0366076c1c381ff172a00dc038869b0d3a38b47358e5b0d7e384415482a50612069c0d682b91c3a028c3458cdb17f6101c1b3812d09260e2469d8059075a16446a241ff83b60e1c16582191cee2fec087803900e21a6c34e8e6b0d7e0aa40d3812b0d8e336a0d9c085017e00fc3cd82cb04320244030836f076e0aa419e833f172a00dc038869b0d3a1a84716873d1cb61afc3738e111c6e1084184865503662fec70e8ca30386028c0ff84070a9a111c69f84750c6635120d9c6cf03650ede165809100c21bfc7288e611cca1acc03880791c6e108401e8037076e16745cb8d7d17310dbe04280bf007e1e6c1b785731946391c6ff8bfa8ae7025403382cb012201840f38e7717f600e4038869b0e7a108423fc2d701b90dbe16582190122018419e82a90dfe39447438e611cca1acc756807100f238dc210803d076e167466e8d7d19c106ce08781c50d1606cc051812d0ae60ee423f838906dd1e6e16582190f9a30ec19e82a90dfe39847568071185a00dc3cd47cd85963c023cdce8716b500fe042835d007d1b567368b6a8da30c3c0a246c586c23162353c065051a1f3406e88c90c060bf21a6c019010d06c62bb8592832b3c3c5d8418984de324a0bac1d103b2309201fc0bf059608640488061010a00fc07f80f90206041c5688b1315b62a541c38b29067a070c36886d50552)) (q (ReplayFast.packedGroup 6 0x2d340b88b34965701ac2694b21820a03dc5a54233884a0f4411983be96270df42d883c6960b0f441df4af98b7609a216dc09905b60372086c10d02222cda398c05f0e612ba602c803295b7032406386870c450a96162821705660a92568c0db01922aee131801d010d0ebe21b83ae9557074c720814a91930b4c14382fc815703e405548c78ab21f363b587a08f3f1d443cf44158cba10523dbc4890a2904fe08a81b8827304fc00d81388f37120c250478d85ba35c21d7c379078d0e961d2801f075d1e0e1b983a68eeb173433b47578cb619ca397c51f0ab11c8624184a281670fdc059471f9ad219ea36cc64b07ee1b642894707873a129a380c2970aee0b8431346fd82aa1bae33484d48dbf19a419244a58902129236cc51d0cf51b5624084a28d9f119c363c2f70c691b161fb85188d8314746f146bf873a166235ec4670ad91ace334815506491ac61fb85128d5319a40aa84f3099d1a9e2bd80328d3b1d5c36f81cc8d1711f43b08751093118ee2bd8579006516de24185128ae707bc0dc450d8c1a037223ac35f0ad111261718620888f04840dc44158b9a19c21dcc7170db10ede16d8d70876b173c1d9c5770b290eb6219846d01b90e2623e850c870f0b6c73e437780c21cd47298e0b1caa002c127436f812a03dc06e4367803608ea1a7c59f0ed218ea1a5c05301550af6200840506e6107a146ce5b0e5d038607680e101d62e4211ac3bd04673b6403a41ff83d6041476f41fd80be1e0c6d5814c835b00f41e683bd034f3b64039419385ae18c421a8620831f046c76141898a7a05962448512825f07b408d81b882570a3c75240e7861a0512041c0ff009a020a059c4890a56144a051c15f096a068a050c115010b07940dc404381ce010c20780a4807f06e40dd81230a2500560428015007e0284582836302fe326a050c16101fe0d8c64d81770f2a2fca022c08f00c20b3c0ed8e0c807f0054042803f031e037c02280e901da03840508c5919622dec04a816f0146309407a8ca2814302845b58e7702f22f0a050c1931cee028c0d34045831e037c00a8161008a02845688c5901c60ddc5b540a1808a063c06f803f002a021405080b302562b6c09780e302d62a5455d809501e904ae0c780df002a05843ca40b38596058415e8dc101be05840458e2f04d6011c14681fd01c604aa050c045031e00540b08085014202cc56d80f11651028605080df02c20ddc15e4045808a05946d68ad082cb08cc022c03f059600540b08085008a2b445e18dc102c901160c780df007e0054042804506c20d2c1658161025e37047368189035a08d40ff434b86c20b2c0b0812f1b823654023808b04d60622022c08506c2063c0428015007e011407382cb02c204bc6e0834b170609bc0c4434b807e39b40974233807e02141b08dad025d063e00a818f069e08cc0bf8c5884670d3c0c7803f002a08cc00a803f031e0d3c0bf80a319450ca62c28f1c84670b2c13b817f196508062d885b70c91028e13b80a283270d84165819302f22fea0c7c03f05960184048801502c202140c7823315a22b6c0e882bd0402041c097818302d60b545958abb022607cc25a815f165a0c2425c8b21085a1ae47058e1104d60ee2100c1d10596086403080911652060c0b58b2b157612d459684270aa61acc39e86b71ca21b843ad82a90a4606ac100431d862238c215ecadb02ee2aaa119c08501fe00fc00a81610f2a08ca051c2cb014508ce1198c5902ee2f0a119c1611b8203fc1658d071d2207f43838be702ee324a0fecb4902ee2dea0c7c03f0596086400a808503fa08cc0c78ad106c204ba0c7c18f1786059c0be8c1d1912158c6cc423582fa35020fec085007e0b2c10c81fd046736b41198ad0825f0b2c10c812e84670d8411a8b1283fb021401f821900c200540b0804503fa2b44555817d1656040c7868b2d06c2077421380bf162507f60428015007e0b2c0b08dc103fa2f0c0b2cc6104de059436a41fd810a005401f818f82c237040c78361059606240ff81ad172a08cc66d41ad843209bc0d6418f8206341a022c103059605845948c0b1b82338c137817d02ca357c5cd86ef008e011201fc015007e2be41a7817f1929061e1be837b0c9104b639b83ba807f021400a816101fe1e5401f40bf81220b3419e8e24816703fc3ca403f802a2fbc01f8177192900fe042801502c2370465f8bef18ce085c01f8b89076631d201fc161030d005604280bf007e02cc00a818f160a03a40708c9b17161c7c1b08271042a344c185812c831f005401f834f1936038c0c74045882e02aa00ac03f010a0114074801506c6316200ac03f008a038407480b3017e021400a81fd16f50a7e13b8e1083fb064c0d3c3611729064e13b80a2802b00fc06f8dff007e011405f8085002a09dc04a80ed01d2037c1b08cb101ea3a9a058c375074d005601f804501da03a405f8219016202cc0308085069e328c5ea8cb1067a043c01c82a90dfe398473280151d0e0d9c649827100ee38dc1da859d195e062e21883c6808b00fc05f8085008a2b440c58c7d1cda2dac07186c483173634630830b04de3c5a022c08506ba01120bac481094104ae5bd81651925028605080e301e22e6a050cb7b01ce32c2041c293010d011601f80bf008a028409582bd01062a540718ada8257011405f8219007e) (ReplayFast.packedGroup 6 0x310a70ac47d092d34c610a8d309c1f14446f94e0d83a603bc39847c380ce01ac26980d501a21c843e1854a9bff07840a34def9aa20f5c6ad4de381a200840dc4dc18b2636e632184a69b6f140c6d3c481094d36660338065156e0f2455e4d958042005c09e84fd0269364e18887789aef0afc0524b6b96d618aa6a2c6470c8213526a1c0eb04ea0b1c39e87310d36000c0384d419aa20f646ae4d3f879a0f4c6ab4d3d87a60f446b04d3b8432091269ac2cb1c6d06a613881a8845719a41154d33964e0f2c58f4d3184da33a2697c6570cdd34ae0b681d30405349e39d83e096532ca42068a969a3f356c1ed8d5c9a3b1ccc72985ad1caa00240a34d078c8618f42684b1196222c0267cc5dd0bb615d42cc4c57859e3b025cec6651a2d2de601280171cb92da65b48c57038a2de25b4c1c703822da257bc6c302892bd624087069587192c33d4a8986220b3c5554a8783b22e723e1c6611a2d1f063e08a9d150a070c54d47c18f822a240e28ac28f83071c0e08a86846b004c00282348f7b195c338433b8eae13c4625833b0042005c5d8813a86770cec68387570f86009400b87c119da0eac2e684f90f791f06683875709f21ed219dcd070f86019c03287c115ea066419d87f10f8601ac0348025002e0f441eb8cf9075617442c8836315ee1f5a19dc03901da19ac19d4af59a0e1f0c68e87a704ee2bd268ec5d30f7a1ed257ac7c300d601a401280170f6a0f441eb87bd19f217341d547c18fe2341c3e1806900ca009400b8bb10f721ef42e985cd0f4e0eac3e0839115ea09cc3178b069a0f008400b81611b9e04ec6838cbc99db01ac6768d1387a20f5c5fe4ced80d60194554caa907922a9a65ec06700ca344a3e3c69b0e5a0eea3dec7bd08ae1f1a0d6c36903592bde035806900ca2bdc65e827b19d9346e32d8d169a3309b41388b0e9a1f0354068806b00ce343c2a54d1780d6019c24084d08f871f0c3ab4d0f891213423e1c06700ca1f0c0b084f11a0e343c689cba91a2605dc68ac16b1531344e0338ba900ca2ad655a81671539343e0108017026d2ea60bf817902de2ea2684c2551c360532683c0d101860842408c35b06c91f0e3e1881109ae13e43de87cb0ca2341638f85568f87312c27c87c30b8e170c682471f8e3e1db2625c65b0ce130c632e8670962309b458847cf8f9e1eb2408cdcf09f2204468188138fd61eb419687d69023195c33880d5018601a40338065004a005c2e985d108ee0eac6828d0318622af457d8b1b061e203c4088391102530c6035806702de312c6228c43079a203c3438c309a0b1f1c2f987c099ef0f345804c3d8aea16fa618c06918620c341878cf6986301a40338c31061630f2681c06900ce0d541904cff8526022a67ac01d04c133be350873307a20eec003807299d30b1c1224ce382de3bfa346c68d049d33861b483cb077533766c9874899b701340444cd39b4e0f1a650c5af173d326665082751931332e16f8eca997f032406386870c4d32d61b983fc9967089c1304cb18a0e06d2088c1d902220532657c48b07021922655c117003a04d2651c5111b05327e16582549937077c0a64c9587de0622649c3a300aa1662643c20f190d32361aa81b2991710ec2f0838107fd307609784ce8ec714d40d984ef17e62ef460e85651c3a0c5424084cb094235fc2d886488e3b1c743b1850a99130af420d4c8788d215a2641c88111c204a44fc47cf8f9e04a43f94c7d80d2098c01480dc909f219c04f884e98eb1204637c6690c91319e0aa866918b1318633183550d1131662448513075e1352629c4830ac2158c28a80a10e4131460f482da9877192c3364c3987ee10723c1c5950b2601643c14c378cd2132a284c51f0a1130b602980ae9617026c04c8b0a8ce7161c2eb44ff89fe19ca5aec09b012e145a5accc2d16ba10245ac4c2d881610346214c13982605fc5594c2589ea1d5a60ec4810a6a19842674bfb813602641c58095005600645fd482d8bfa20b2420c5f1108121263ef88490bf61ff2424c09b01320e2c4244bfb875610723f3c09b013217e42f787e307161f9a5f9c4ef0da92fbe5e481c316752dce04d809508ce106a417c099105e2dcc0e181c517992dce417809501322cfc0e08b72905b026c04c85f10bf620b25ddc47d09312dd604d809709061462389c48109e6128a19dc27700e21a84389833a8b431684324482f812a026404b8b6318a2071c5dd482d905e0e2c416484b8136025c244853f0a3521263ef85f110051f9642485f10fc91fa63f4884b0bee1f9a3f4c5eb0be21fa2421c8430be617b44254843908217ac4214b6596ea2d925e7c3430e361e2c3364bc3841a2ef25bacbc3179e07145ba4b6596ca314a5f3c47708352f5628f850a96db071c0e08b6c977b14d42b34b65977a071c5b24bc38382070c5a14bb18cb613e4339493985b2088c131492d85a6086c1408262924f24e4496838f124d08ae0aa84810942133c268843d1af908a6114822b0c912e863af876f0ab12e7e10d828504c52e76088873097371edc2024b99812610ac39e4b97859e078c72a417182e2052a5cac10303d603725c8c633086211ca5c1cb83162209dc6794b8981fa012c7154b8384e609fc58047998f321e1a1bec48b09860df43244b2b80ce2caa5bdc40b08122d125b5c6990f1d069e0d383ba965b)))) (q (q (q (ReplayFast.packedGroup 6 0x25da6f0c5770bd23a6c2ca49a586063e324cbcefb1bc231d24c0c981134a13644cb4fa7897612bc324414f829e06627d2c0c70192189a7d1c43508e13e3618280329b0310cc2384d4385c2098a524cd43113a13a45244d4389c6136c44f4a6d80c2350a453cd81114e3e345364fa18cd2123418286489f3f05541904f9d8cd2191c19146b580c61ad2621c15d0dd5046608b81190c91272e18283229237272c197891a987f086405f43ed88a20e3426c8d52857b106c15e83ed1b4921ee43d84eb13b12ade6218ab707a230fa7cdc2991c760a5a7c4c3950722291a234c46908c203727b1cf63138136ee7c48dba9cbb1994324857f1cb93e661cb84a68c7318e42854f279e4e246a7cbc331110937a63348de8936317ec2f689b09f2b193c3f54a45872a0e44522467589e219d2463c8c70cfd3e4e31b850a8e3f1c7c2ac4f41845e21524d3cf41134d3e4626784d1087a152a7c7c59300b208ea7c6c4e714993e2e06c84709f1310e42004f87891619224bfc45512fd37661c6845109b2376470a4f858ec21d4470a4f8388720ffa7c0c4430a3a155a2cbc5750b2d297e52f8d479a8e25627bfc47d0a153df600e8031074d3dee25f864897ab11f45ea4f558b9e08e42cd4d819b02229a4cac4db09be138c44f4993932617ac2f889949d7b15ec11b85989b0313742708a4e917b38746c048b5916a279450a84d913fd22d645a8ebd1ea922d64ee84df13ed229e45e88a709b222d25f3c095013603040678be69ef311ac20d4d4b868e0d926a4c2e506c9351e2fe89ee994b32946a48555195132962a8854f1949329e6538d470aa6352a794c2cf035136ee6dd84011e521352795cf2b083929e61ce899d86e60ffa4c4c9890bde17c42f5898a92ff11444bf499b933629e42f8899c933717ac2fb899a94cf088411d49af8702164a4c4c98914ce17f44d74f7786e6100a4c4c5f50bee26227bac1fb03913dce27289e08b03199c2c086489ee3173c2c94f6f88a2155a7b6c0d91be53dae2bd82370b2939de73b841e9ed315d42e085929ecf19943244f658906016402a84a69def3bdc1564dc79b8e30ea7b1c33111013bde2bd8ef69ec313641c884969ea7244419789c09e5f3d4c79744cb89ae132a7afc65d06453d7604f88e69eb709246634f598bda17c44aa4f578c9a270a353c59b0b2a0e843534f5589ca27627a9c2d70c693d462e786349d3b3a7431a4f4f8cce0c9a6d1c4f91b453d3623385689e9719747a14f4988ce15927a3c051015d3d1610685669e87174c3384f418bda3d0279fc031003e3cfa52fc5f10bde25324d3c9a70bf617e44c449a7934e17f452f4f418be217bc4c34f3f87020dcc2cc85930b9e08ea79ec3a70b313cee21785689e7317bc2f68a62986f1bac61b81550a053cde21d83fe9e6b15d42e085949e6710bc1ff4f3186f210dc1ff4f2f8876189a6eacdd509a53cb633086489e571014217841e9d6f026c01981351d6d11e62ac84790cd93bbe04d84a109460dcc77740a18142159a794c0d902bd3c9e19988889e4b379c5124f23805a37ca790c3810809132e33284ca9e3710ec16e8f1a9e3b0e041b985929e370ab401884049e330e142c941bf83da06fa78bc10508ed3c5665784048d17136434585089e27194433d4f11859e338a284c47d0a113c0624686489dff0cbc4df4efb891a056c3754ef98b9a165277bc21d0b313bb66e489e09557017c5554edd8bd62a0276cc32f10e93b5e0fc83648caf195c3444ed5822a04f2765c3491cf23a4e749867c95072a0c2f98a7e9d7f192c32789ca9d7b136426d89e49d773abc50b85eb14313abe2f985ed144d028e0fa80a2817f076c05f4db181da36c274ac3cd1d2933be0768cee99c709dc6714b9780c22e5a119c0ed046508ae279822a83fb07840fe408d81ca02326bbc2c71d5d347e2218d1e9a8301046bb4d3f9a7e3502658c1dd19612e460838b90978713dc5e1412b820e04aa073c1df01cd0a8e16682a29d2f0a0c74b423f80b208fa1f3c42307cd391e0cb8e569c6b07c47234e0f83e2383a3e1cbf30f851d8e3308762999707cc66548c981fe232257cc2e115f1058e02f81628f0303fc3c04d238b4a38d268dc4f11a351f9e2fe87e6808f011c69146fb85b21bea75bc373094d375661b8e1c8b97172c6ea4eb385a6099a35ac6b5000200340d34eab85c2099a753c21b04c93a8e07582349d2b0da401e8277061e3a5434d872d1c5a0ef405e825296d72dac3364ea18c8e0c9a74bc04b1d2d1df6140877c9d3303ec0564e8b85663a2a346c43b05ba17943104235846a1a3274ac16f00ed3a4610a826f049937be22081f70d0e152a64fc219193d34f629f87b694e7015409e4993932617dc539417d82fa2a6268fc3d11bdd1dce68f8b310ee62cca68fcd3d1a3d3a361ca839112491f2e3e58df90f913a2605e80bb0e071c0c1264e81842a0b3c126423f851e164410e823e9cfb120c28a4e7b83e204fa72ec581006535ae3258d6b0cf50f9e1b5840907cd39662d481949b87088c6e14e5781fa022a727c17f01d201c2723c4390a22152a720c8c5119e08bc4704e378136019c18f8317044e19241c080328c3f086c134461d8c3a036c30f4e358c7a190c14482271c4b0b4c1314bb580a602a2557caaf02de2ed270cc04d1c5d33fe07f8cfe9b33019c6cc83cd07a2) (ReplayFast.packedGroup 6 0x2b1c14a827311d92b361148dbc8e57070c07180370e560f4c639827f00e21a8435186e70e1a080c05c82e7056a0afc63683b718bd1cae01b81c301c631dc13f80710d421a8c373870d040602e482e46e39cf610cc02b81c301c607e40d086e3026a00b408b8dbd159a00dc3958c7718e209fc15a82c500e22e7675482e68e5700bc3718b9d0e56168c6114b9d8216038c0e98c1b1a552b3637181f903422b2c83088648dc741645698169183d0396276904d038641240fc854d06ca041c5f98057093e12742b384331cf6309429b8acd03aa2e745598c7f026a00b401380210216044c731877f05e60bbc239823b080e03940b58c1281cb038c10186e50dc638fc72d814701ca305263fc43303f205840d084c519092e7624f81070c6611cc1ce85dd0baa0bbc5ce8c7b90920372566ce7b159a31fc1e98c7b190213141b885a32052068408b8cab06420c1a642c10701c62b3c63d803703aa321410186330dca11cc730839d1c9e09ac2ee4e639cf6070c08581130e5605ac731505b9c7e039a731c1d301c6080c60dc6e51c7e051a559cc8f07a62b523acc27b00e11cae5598c1f07a6306a276c1f917e6127c2b380572092153473d84ed0386058409a811320b2398a276c0e3209207e45f9849f0ace39ec2a684930eb2416c350872b09da070c82f475981c641240e181f917e6127c2b38e7b0a9a124c569906303aa080c372875909d941961a38ed6a0c72b341ae8acb1296418615a82bf15920edc562505f81c62b4c01b80730d421a8c373870d040602e40ea8c7f06ba31dc13f905d85ce0ad415f8c71076e318a82dc03700e541660c0816d1565398e0718ad3183e00dc0e981691cc6080a82bc0c501b211ca82ac4fd03452676217899ca09b07e48264baf87a22eba829c301068541460f881b89a2b05dc0fc8ba91a29413e18c8364a09307e48248101209b13bc2b6504b96822cec1538b3e9da7074c76981449c0b024416282b31c09306616282ec982f085412740e581ca010460c80a51d9a0ae460b504983f2386427e856d0ace0194824836510922fda824cdf50866019417788490a6e0372653c101011532966528ca69d873b0c00d8e74a08f088c16c826086ef0ddc1de800d0026091248ec3cf123940be2ba902e89ff196c27f504582aa0682821c42308b9410602c82428aff15fc1e185bea07f10e41fe503d84ba0c8281dc5931f521044667503982aa067a81bc205206b0d4c1b2503389121b62818c5d3189540be2e285948e030bdc79a85cf0c6a165421a8700a05b1234268502b80b22e320b2c53f02c93a8e1638ea294d317e45344eb580ba3ad2814c5af1af9409e141821b04c10a7e187829ea04b10946704edf820201940fb8edea047026416c80dca04310a41b683ba9c1f046c707501f83c205326c0c1010aba360280ec74f0e71406e0758074a03301a403383209cc7398c0395015879a35523ffc65b1012405433286690fee019c03287ff203213cc595851d034207e43f88e7f89ca39fc6f350198fd6405e19887aca02b196c3fb806700ca008400b901510121fcc26d90170f5a04ec557501780ce404e0328021002e404a80ac65b101212cc33086650cd21fac3fb87ff101a135c068806700ca008400b83310f5a379c3c8876b027a06640fc85590a3e1fd40dc87b6a02704f40cf50118a3a1e62807c6450c7a0c9a806c021002e04f2805c2dd1e3708a41564d77861e35da337c65b0cdd35062f28f1a81cb03946a04a8980c22a2271cc05f1c71347602f8d1ca0130c2c740500787ae00f40394cef8dea1a840388005049d069e0b48cef07a216b43bd80110006069a802c08f150d400e0258ddc826f371409b466f89ea19ba29dc53b0ad140060828e729fff13f4251450d8c16143236ec47d0252126436e8de4972b0b5c5ca4ffd86b20d5c06e4ffb8a5e15a23ccc7991875376e28f8dda9ff3025404d841c9fef34fc599418b875e062c20b4ff582b6134469684ce9fe7199c12e815b064d3c1e4d28f0096bb025c04d80cb1e0e2d727f8c6470dbd3fbe31f864102493fb61ce85929eab0e847aa4feb8af20e6c2c94fe9971a14627f3c3a31ea93f96322863d06493f8e2dc8648999f15dc3c18cce9e0b173c79a857504ba3f8411c8f049fc3199c2df4f87986e191c7dd4f3d8af63cf27c2c6691f0d280e4fb8e1514050fb62c883ec8a133e142844fdf8476086c6f44fc78a561eda7e0c90709ca243a791c0550475344628f8950999f34a47e04b939e460aaa5c6c09b1f8d2e1e5c38d1117260ae466b4b87970e0acc15f8b8c970f2e1c15a8cce9fbb2694637c48918dd3f6e79f84049fb33cfc1ff4fd785a20aaa7eac2a106813e2e0628f8a9fa73e947d14de18aee16546f08fd180b2164a7c7c645043e3e3a7e7c32d13912abe557817902ce2afa7e6c1a102aa07cc1ad4fcb83da046c0af4fc983de37ca1b3c02d06cd3f1e1b980329f8b0dcc21d83fc9f87100c2bc83730b313f062bb8fa91e7b00740188f3c9f7f3eb44ae4fbd86fe0ff27ddc1551bd21b7c7dcc2df04c53ede17186269a5b10f41e34d298aee17a410e8fa8961b2c3469483cd1a593ed67c185189f473e8c31a4fb38cce26943244fb186e2334a7d7c327023e19227d6c9d5054228a27d5c4ab09660882780c6691e013ea62f48f8d8c0a0aaa4bbc97909b6)) (q (ReplayFast.packedGroup 6 0x169a663c097084618a45fb8adb0bbe0fac28281be923b03c4211808316f633fc66381d3166a06445a68d891239331e0418b4501fe0a4c078836d00c6108c0498e25077a394c3a48e55198e0b0c31482fc9c4b110c1f1808308322dec07f82930b3a362c0438925167600741378e251679423e7299020a11b108c04987051b7e2cec2588b47211a336c5a283c920414236844826b05162cf48048d3105da2d0c2ce908b8c52228a842c09316a20f245a28083168242243778b3901e2109403181d70aa61ae439e8e0b0dc2421484380c91c31422616182c5058e2cfc59e82230516038a842c6ef1672154c0eb809307922d145a8808316820134078842500c61b843829087011236fc135828b16762cf410a9009058e33a41768b430d6e16743148ed10eb619e4293426d84da0854163842500c603cc064844108762d3c5a48093210a2ce40eb85530e7a39543708e5320420f245a28e19210f058410150858126109403186ef20421cd47298e0b1caa09340f081dd06122cd40c78b36a04b1bbc5a080f304f600ec03a869b0e5a10ec8108b489dd70acc59f4e898b5e2d4273ac42d1dd62d3a399c4d3167a03f47238c99169a2d14163817304e60c3c73a8b3b0dee2d2c81287330e6a16b47058149001e093273ac30f02e608547488e890df21cdc67044d381fa01941d882e10b560a2c13182671c8e007401483031c5639d42698bf70d65420e67f8b40a0b303b403a4e4f86c22d0a6c4cd8920411bbe1e883cf07922a145a686ef168935de2f28dc299eb33d40434d3b812234ea3cbc4b51669094e0bf8ce3166a094c1858b43048a023c6bb8b36848b1cf4122869b000a393a129c2530f2e38b40009058933b10444ce4b8f83ee10cc032810105b60b8c3438bf701362d443168b8e9dd710a42128b491696026c76f4ec1966a383e2628b4e9aef046c2b94c2b9aee2cd25f8cb35165a3b0258ec1d303a22c725abc35f1686076c0ef8b1d966e383c59a4a498412057a4cac2a511631bec59f48a784f62cea141c2831dd5169e25a8b4c8b43169c2d044c389862c741e88d5289870f241e68b2e896f229c524899509d6139445844ad896e12b432444bd897a130c1134b5397e2099a15ccb5305720acc5ab4b5396a60ad46154bf18c3e0a6a545ca8b17e22cfc15f8bde95172eac5458b4101d6412a840c4c90c9141fe4d286dea0fb057433484cea0f721944678129129d41e65bd8c00981741e4605840d169541e62078409169133760768cdd198d410e0b4814a9ff3074c0a5445f884a15541e7845e9a2b015c09e4cc78812410a64cc04d010d31363988d1d00220eea5f7ccc704fa2c0256ecc9915b92f367c7823c9753152c55180dc8f3f1e7c70a4ab59752345455a4bc987a20f2458f4b638f060e925aec3630ad12c2e2408f66903708341b2449988fa04a424c40958542026c04a8099012e027c5c58b6307ca06ac40d48439616210a416c39d1ff11f9e41687e712992a8e0678b5c8f4b02643d28aa297570ae415a8be0905f097414c47a5813220bc5e68bab02d21e925dbcbef176d2dbe5b78c4d038a2f225b8c1c516e12da679a8acf803200a411d4a8f96d22b3a546ca8d151741e454582b3151d41e615a82b915c541de060834c9607120427784d095c309742df864506452a365468ae1057e2c0a83ac4890a3541ce06780cd1a5e188c32c8626a0e300c401783069b730e746dc86bea0df00bc24785198a324144289506d87de14b4289506b8132026c1c55069861e3b4a833c55303ae080a831c43b0a2541860bc827d10a9242e4dd832f1215417e4878a0d045e254a82ec4df09c621da82cc69b00e1413623583a485e30bc412c8298a0933c741ff501d8a3604bc26a4fcd85be32ca287c37f0a1e10127c9c483094639ee28c8e7b0a250ea600e83a89e0f013c0574ea981fa0842731c39d094133ce7838032972b11045ca4cd98cc215243444b1189123ef21eec3dd203a3852578ccd916222bc266cccf304ea09c466c4cf3998e09ec6794b9d8eb209ec5ce4e5ba06e0d541b282090a1934ae2408cab8cd205542684c858a3e2b0a354c4810d5132065f984ef18ff015c250434186920c041a04c7385f217fc1314c718c5e1a32636c467082d317e04c82dd200131560e381c116c1307e16f8260983718743108c1588821a22609cc1304de09e46794c1399b209cc663475d84ba0a5a33dc51f1ad21d747c9867a97973ff43444bc18ba619da5bbc565020a159a5b3cb67038a07045bb4b6796ce071c62a4acf959e2d1a565cacb16792ef6143904e97732efc0e18bd0959f2f4c0e18bc095972ee40e18bca958f08bc50d4ac58096299a3acc03b0eb11b8e01d8072808341245f9849f0dc62acc0204abf85c6188a559c16b02fe060c55f47d184ea33ba020c1f9209201045f986e30fa121360168dbc8fa3127c0d0884c8e57127c0d046e383f22fcc02090490dc51bb616b8ee08dc7127c2b6856703ea019c371836505ae1f4477046e3893e044c02b813505c62ef47e644ed84520aaa072c4391969038e2d5826280832fcc82684ed01c641240e180e503f2127c2b3835d093a015c2a68e7b0dc61314089813502c21cac5658acf20c22acc2638acd15922b1c1188ac504f20102118c5912081010616282e70e121bb4020821704612b1e56582270442) (ReplayFast.packedGroup 6 0x2cec075875899eb0a145a84c7b968230be1448b5091632d146bf8b468e07079c0f28b351c0e2cda318c1e903e607bc59c870316690fa607582c905772e7415988b082af0aec0ab8a8518f60544062808a82af0aec0f38b3902fe055c15d81e7167203a402e81f5169e07cc5a183e9039e031406b80710d4639843868c2f04c2411c10d8b3f16763a2c6638b41084e0bf43188b4a985f057415d41578576035c06880cb007600f459d8b450436098c1308667062e055c1ba42bb857630ba38ac16f15090aee062801d010e2cd454282bb0e2a2cd215dc16f185e2ce40f48b4303ca043459b82130436088c59d8b3f05760a8c82d86fe8e2b2a141f480e902d230bc10d822316762cfc01d80710d361a8c361870d19ea1c545a14cf5839e07bc674c10d028d338601d8b3a98f7031406b8cf49577420c5a843e987d2427c13580c501ae2aea1f4c0d7150a2d4484f8b9f07d130be06b909c8e2b3a2c5a8871516812e260f3818316712b460bf8b3903ce2a1e0b78b34932b2cd40f3817f167123265a384b1169d1ca634d86c301cd1c560628cfa8e0705ec59b468f83f21df41b24445858a2d0484f8df287d309f459d436b82061112152c0ed07d10386135844305160a2414285ab150a2d040708b3b00760a945a383d120b21a6c3508e6b0dce0dac812844116722d3c1f4c17f20cd0dae5a082e10c42177c4ca42a5807616ac221843f1afa1a3c5a285df07ae416434d8e6b0e520a9459f868d1692302c211836b07d11a3e170843f0c410cd60c68b3901e205ac032868f0b3a2d441418b490e0603fc5a082c7066a3a42381c43b01360b8c06e81ef166e023c6178a87167e0b1c6388b408d1f085412883358d1e1bd2071c18d167205ac0e980630e062d2c21280f10e662cf419a826b04f22d445a080ff05a6021c00e80e2866b063459c816b061a23243658715066923260c68ff916711a3e0c68b3902d6074c3474733861a085413782cf049a1bd473285ad1caa00240a24703861a063459c816b03a61ccc59e821504de0b3c3814733831a0d1c5a883650c662322269c28706c90ba61868b34831b06345a8426d809a3b9a0c6c0fd031a2d1c1368b4305d22d041498cfa831b03f40c68b3d05162b4400f8086831b03f46c58b3b19d22d0c269826b0616402437a85ad1cb2007c7178d97031a2d3459a8b4302e6077c0a544d381fa021c00f8e5885d3134c59e8c7b169a0ba4399842d084a2d3c5a5862d1ad91cce07e8c99168a134c59e908919c21ccc39a8b351c162e2263dc2e91c8d09b68528b3d1d860a441498b3b168231ec21a826d16953b0e1718e75214a2cf407e8e4719322d345a28ce10e6a382c1b08b41058e1ccc59a8b899d8606341848b89214f3a4459d50a581fa42946848086a14b342400e82df213b427c1314f1f9e3e052a821c3af169134261458b5098bf35c459d42e981fa362c59d826b2012399438486f50b5a1bc4728829316820c2c16782e9167e317c0f281e7213a2cda62fc2dd013203f40328c5f169609b406e42e981fa362c59d82b3054a17ac1744c7b81fa01940f482e318f533a603280fd03d20b8c72c843f0056037260bc1df00be0c440058e551cbe39940078254801700240058d0891e7024410c8d3119d22cec1358275092a2a120b8cb350b3a08645a6817105c62d0a2d1c5a316a105c616180c703be0c4412a86f50b5a052c0b881611c5e2a12371c59d169a0b0c0268059150a2cec59680ed07b61b8c34d8e2d11e62cfc16c8b3d04e2305a479cb3b0b3a085c59e82d304b62d04159827b11e507560e981d5049f2cd418c8b42842f085c1658271049d383e0838b4b084a109c7078b469be703fc542803b02062ce40838b4b01be031c0e981691be62cf48528eb904c609a4135830900e2385c82150a581be03fc5428103167237cc59e816903a600ec06390a7168e4294131826904d60c24038869b0d86052a853c103167203fc54281071696037c0d350a5806203241e34eb9884a109c5a384bd169d37ce0e982cb19c532fe0b0816918e7057c59a4c19858a0acc5ce418f83c207740eb8b35166e2ce40c790251509065e16f802d0242065c3248f010cca09a20cbc10b005e00b40a081ef012e0b7c034863d0b66098c134826b061237cc59f819702921b2c38681951df62fdc4518cbf01be18a46398c191681065e59a817302d605bc5a68b39150a065c07e8eb909a937ce0f7831305be088c15685e318de3c046f950a38d8642841848319166a05bc0a550a18d92427e2d58b50a13b044459a4d87884e361a84dcce3167942662588b4c924b0f544925097801e093a84ac26b1b16021c59d801f15a209bc59e4ad18b5e2b441e3509380ca03fc06e50918e7a002c126508d83aa0b2439e472383aa024416686b70e4638c4767c1b9166d38962f282ac9b1318b40844cc781220b3472a4ae98bbe412a48ec2c705962d047678b3e86eb0dd457445a780d21d640388b3b006a086c01e803306ea2d1222fc1850b4d065e0cb80fd1e190a0e0318423012603c422f83c9079e42145a28b4d169e01340418b4121121e5c72a873d1ca639943708705211a421c22b82ed04e609e459e8b3b0b220a0a3cbc1d30f2d117e078836d00c6108c0498065123a2d04844908f0e821d2472a81d503ae074c0e88b43169e2cd459b8cc708be))) (q (q (ReplayFast.packedGroup 6 0x2d44080843300ca02dc0ab8b41052641dc23f4157831a0b945c7836481e334741dd40e3831a038c00f837106f22d440778d7501e213140ce40ef803e1e045a09089031a2ce407783791692024c1b88b45005e2d2c20c8c0b084612c45a6855507aa116c40e87470e8a1cfc39e908d07ce07445a185051f922cda078c41d1b0103ae7448b3c81c734b42d48b50816f073c0ab8b3d01d62d2c07680f1048e2a140c68b39016e2d3c0fa81f703e22cd45a18b37021a0b3c188808f01c638e42258ed281c702dc5a781f5166a091c542818d1672038c5a3816d213102de1238a8501d62d2c07680e3168e055c59e81cf01b2031421381e902c238ec7178b3b003e0f1c2ce80b71a622aea0f4c0eb1696091c542818d1672154c21380ed02ae2cf403081cf03d22cd40f981ed16862cdc167808f1c3d07a60758b4b084e091c542818d167203b40718b4702ae2cf412581ef16860b3c18881e90b3a0ebc5a480931555092e0ab8b3d048e2a1412582c71682363459d8215166e03ac5a5818d1672154c21380e3168e073c1878f0f04de1b2c3668e0b0e4e09442ce83af1692141c291424b966e023c08680eb1696109c0768157167a073c1878e38848f03c40758b4b01c62d1c06c83d7168a2d442d48d7c82a739645a840f181d62d2c0788427169e038c5a3909902ae2cf40758b4b01e2109c5a781f7168607d459a831103d62ce40f8810d01da15540b68ed281e303ac5a580ed01e22ce40a98b4303e62cd40b581f7169e154c0f7810d02ae41a459e415381d62d2c0768153016e03c459c80e3168e055c59e8061039e0b3c35b86e703d22cd40fa8b4f0aa6080c25c8b89169907a60ab8b3d01d62d2c07682cf182d02de0758b4b01da055c59e808f016e2cdc0f681ef166a305c5a141e589722cd2078c0eb169603b40ab8b3d039e06340f381e9150a2cd47888b4281db03b40788d0882a716740f28a85031a2ce40718b4701d62d2c0ab8b3d01b203141e383af003e0dc41bd8b49083238bc0498b7b02c2054c59a8a89168607bc0fb8b370a362d3c2838a4283cb16740718b4702ae2cf40e780d903ca0f1c1d7837116922d14049803d04ee3ad20f2c157167a0b3c1258247168633a4735863081c7055c59e80e3166a07cc5a182cf01d62d2c0f38b3901e2079454283d1084a149413b82348a4b03ac5a580e3166a079c59c80f1084a07b459b808f039e055c59e806103e62d0c167873d0e8a07d45a7855303ca2a141e8845b080e361c31486b70eb6036406b859d0c4a2d4433c86570a4a176c282850704d62d2475a8cb5007a2d120f2c157167a01840758b4b01c62cd40f38b3901e210940f68b37011e073c0f98b43059e395472980c503ca0644717804d168a0cd61e4869683cb03ac5a580e3166a079c59c81f5169e154c5a6856b03ca0f3c0a9889e83cb2d340718b891669038e0758b4b03ca2ce4078842501c62d0c0f78b37066a05ac802433582ae2cf41638b4101c62d0c0758b4b03ca2ce421280f1034e2a140ab8b3d1b1a2cec137830f0669038e0758b4b03ca2ce421280f1034e2a140628b511b16038c59d41e581d62d2c2128157167a06340f281e9150a2cdc5a180ed0f0903ae5a880eb150a063459c8157167a18cc5a082c701de1532319c0c501ae0a4c752454d81d62a1437b8b3b031a2ce40ab8b3d0a9a05ac59a81f303da07d43688b43166e2d3c732808f132a2e5a2a6c157167a1b4c5a789950c66023c0048b3703da07bc59a8b430a9a0c4439946d38da607d459a46d383e22cdc0fb8b4302ae2cf418886d30e67386c3994995885a26545a3473382ae2cf40758a850dee429a319c0eb150a1bdc59d8157167a01840e786b70d7216b470586d10c662cd2368c157167a07cc5a1830b1d2118ce0758a850dee2cec0ab8b3d00c2073c2a6810d03de1ccc5a1454d82ae2cf40e786d081d7055c59e80eb168607cc0f78ce9166a2cdc2a685ad1e1d15365a880eb168607dc5a78ce903de07a459c80e90a9a2d1c4ca8b37011e055c59e8061039e1a847568b3b0c661ada4cac42b0e072a1c5a4463382ae2cf406b82c71d1515360758b4303de2cdc04781e9167203a40fb8b4f03e62cd40868ce916a2055c59e81cf01ae10b46ff8a6d0b5a2d043508ead02562cea075cb5102ae2cf40e780d9018a0b3c0758b3503da07d40f38b37169e2ce404780e90e0626545a0863315a21b84101854d08ed2b460ab8b3d00c2073c5cc873d169210b45a38a8786f239624cac70301d62cd40f38b3901d22d440ab8b3d039e03640628275132a080c2a6862d08ed265638180eb166a079c59c80e903da2cdc04781f5169e055c59e82cf00c2073c37086e70e7a33bc216859d150e2d1a381c99501d72b440ab8b3d06220b3c0e780eb0e062ce40748ce281d7055c59e86cb1c1609dc0ab8b3d06222d440e780d718ae3a040758b3b1d1704ac5a04e6b9c2e01e2674c1e903e62ce40b48b3498f738945a44a878856410a0abcc7b02ae2ce40c681e7150e2a120abcc7b02ae07e46748a85050e05ac59a81f306c933a60bf8c7b82ae33a463d4e2381b2031423b4d6d81de03ac684cb39031a2a12674cd091ada1b0c0ab8ce9168633d454283e9167533a60e781f303de33a459a4d6d8d3635b46848a849b2f0b141598e229a1334240ab4d6d82ae2d4414482851682) (ReplayFast.packedGroup 6 0x5261288b41005e0f1c05f8b35021605242588b4f03c205342d6816f1ada167416682f8829309445a08d6d005e0f1c2ce848d1b5e02fc16684cf165a05242d682f98fa203aa128c0051696008401380b70017041c1284005805e0f1c2ce80bf059a03b40058b4f09622d340718a850a52052459683db16821b2c2d682f91c161a8459e8073000a0952294c00b169e12c45a680bf059a052436585ad165a382c1ed86a1063a141c59e400b81da00bc1e3859d091a02fc59a82cd021607842138e5f011e002c59b8b3d024216d218ecd6d200e2d148148b5085f3009c01680b7063a0b4c763877f05f22d2a18fc31f00e9141e13a83e7063f00141264149817e2cd408584b1165a052218ec0bf166a042c017831d05a60b541688b3d16862cfc1e3859d1936386c64f431d817e2cd4166810b005e008401380b701ba424c06f8103150a2ce40b481d31c72023c59b81210246168a17cc423169216ec18f82f885d302fc17441db8b6a0f1a08fc2690612044207ac6d70e4a0c7205fc2cd021600bc08d811d023e2cdc04780bf01ea0b5c17182dd05c22d045a18b3f167a35b419e806103b62d1c2628b4f0c662d24658842b1c4d076e05f82d716820b8459e827305c62d0c16e8b3f0d5a02fc1708b3d00c2046c59b82e316860b7459f833d04320b5c5a08d6d01ea036c04782cd021600bc3788e651ca238a472a82a9036a10a42ef8505080a2d2207ac0bf018e046c59b8021004e07740ed8b4f17ee2d0a05fc0b7017e2d0c07a815b06b503d60138021016e03d406e80df017e2d0c2de8b3d00c2046c59b808f023e0474166802f0cf21a0c3438649169e07742f18b490856141c35b875b0a51178e2f0873e854709dc54240f581ea080621f8b4681eb03d45a585bd167a1c14210806102362cdc04782cd088210ec5a78b4903ba1b448478e5481eb032405f8b43004e03d205fc5bd167a018408d8b37011e0b34085802d03b61c141008e33017e108421f844108761aec5a38b4f16921d0c2838cb106da0cf436983ea817f047c08e80bf0b422d4205fc02f0e661c1408d8b37011e0b340ed85bd167a018408e811f004e008405b80dd0e161ae474f802d0bc60ab459f8219054617c405f45e380c2177c26386490bc61c9a399c70502362cdc04782cd03b616f459e8061005e047408f8027004202dc06e870b0d761d0c1008e33021600b45a787331692141c658833d167e0ab42f185df0c920fac1b684c9168d1cce59b87330e7f1454202473380c2177c2f28727987e2cfa385c70b169e10b42158b47169218ce31990808e1713145a3842516961c2c2148b488e171ccc2358c8b098e1922100c70502362cdc0ed85bd167a0184047811f023a0b3401786b70e4e2d3c1008425098a2d1a100c02f023a047c08d8b3703b6023c16685bd167a018438286b7004e008405b842101ba1c9c5a7870b0dea00b45a58ee102022d04542827505da18a41008b4708522d24399859d1a6a389459f47338c4218942f086810c911c9e2168b47040308040ca47058042009c05b80df01da037421a8b4a8da7177c1568b3e8d1b1ae43928e308b7b056c34645b58b6a16f4324468d823e047401682690cca19242d28b50859b0b0c016868d059a427c13442cd859a1a3234bcb3b173e2d4230ccc2f04c50c7e0168af90bc23e82166c305059a2d0c18c8b35091a065c09242cd860a0c7c1668b3f0bc63c02287c021004e0404771431f8d1a0b0c085802d0d2e10d421f844108762d2c5a38b4f1692186413483090da20c7c59a901f1b56408218fc02d0d1a0b0c30c8269023e0c7c18c8b432016143a368c3d1210a2a1230cc6970c32167421d8b4908822d3c21f8b470d1a0b0c085802d016e0ab459f82cd16860d6c665830903fa2cd234bc68d05860084013802d016e03741568b3f058a2d0484f82f98c420be413145b38b663f8a346cb3d059e2d0c165884d167d18ce21d85e1173518c63468b3e8a9b2ce406f8b4102d2074c18482e1016e14940a285ad0d421d6459d8b510b562e7a292c10b03720432287c2cd167d0a1e0ef8e6100be03b46638b3f0d361cb400480110e7a0b3c1648b3d16820a1c542850f185e24e2143c287213e24e2291c0ed00e60f441ed8b4716a22d3469184ac8a37077c00380030076051459d86cd125a1cdc287c59d0eee16ec5a3444b80c202440768277061638447328b97198e2d3c0ef8b35096a117c7818b4c82570b4409543e784ea406a1bdc43f016e0b5c84980190f022d421bcc107052602dc032907704a30b5c739424b81d2060403942478df238b439b869b077a001c03b41f383e62d0a0fac59d077d07ce07683611672075c71082a483db07b459e82d305120bf20f6c1ed150a167421280ed00c602dc22082d70c42228c2ef8b4303e63b3406e8b3f012e086405f8b3683e70b3c0338b3503be338a0f6c0b7031a0a4c59c907705062d2421c81e985ae424a0e7c1cf0c5e2d020e7c59d039e07a413c8b3a83d3362c0638b9f04e62cf20e7d0890c52063459c87970b3a10940768063039e2cec6c58dbf018e06445cf8b35167a0bb418787090e0a399484841cfa11218a42ce818d16720a0c5a4842501da018c03281e9039e2cfc06384390bca3e9428786811e3507a621c809b084a03b403180b701ba0b747028b3e839f02441598e0282af)) (q (ReplayFast.packedGroup 6 0x331a0a1c621032e03720a0c06500ce30ac542412b968235b405b806905c216ac63e9023050a18841358ae880ef35b405b8061058e09cc4798253167e2a1404c82dd00ca0372005cb510c5a10d405b8107028216741bc85ab0b522a1459e8b4700ba11cc23b827700162d342ae8563169e2ce44ca81d701d205fc0d68b4508222d240a18093166a0914033891c801709dc1e9818500162d142088b4908520db41de82470e6e34d43528b3f00ee04ac670400b807a0da405b818504ee3a5403b8b350d36019c396800b02160ef20a0c0b716a210d408382d702ae2cf40c9862d028211cc23b855d0ac62d3c59c81d702922a140a18b3500ce002c0cbd06b17f613ec2ea4157851231f20a4d09305260d320a1c16b01d209dc62b835d1685050621a8b510c5a36140a0806500ce01a45428b35033e2cb459e830f1a061ec20a0c4350c5a36146c88193016e002c086d06b0ba903d6169909c81d715cc59b40b5950a02d405d80bd01ea042c05b86ed01d5042e0028029003200ac04d8b4916a210a45a385a919a503d6034909a81d72ce45428b41017e108405b80dd01d62cf407a854d150a05a405a80bd0d1e2d4459d85ab173a1b2477540f596722a140758b3d084202fc0a0868701ea37bc0858e35169210a45a385bb096212f413482631da22d340cd87211e9612da085c0b70d0e02fc0b480b5000a04343bd835b0b5a0c4c18d86a104fe169a07ac141084202dc2ae8469075a228c2dd85b9168e10a45a48b1109a103ae05a80bb017a338a05fc2e105c62cf46c98b42800b02dc0138021005e02fc59a8005168e03ac59b8121024603d4210842d085210945a78b491696144420283fd0bc219243408d791c6a2ce423482e105ae0b8c59e8b411686055c6c98a8481eb03ac59b80bf166a0b340858021004e02dc07a8b4f05d2096c22080dd02862d2c5908ef302022ce45a08a8502d238320a1c2e901ea2d3c12d8149017e2cd4166810b02862ce40e981b48287069c174825b01ea2d3c0a48197167a00145a380bf166a017c1668021004e06345ca86ef150a2d0477282d90e6a1cdc70586a50a0e050c03c42d9800a2d1c37780f5169e069c0c68a85017e2cd4166805f05d2052412d8ee520422d5c5a441a7832e2cf407a8b4f0042009c13581a7167206345ca8a8504ea2d020d3c2e904b603d45a78149000a2d1c05f8b35059a042c00d81d3034e0b6439842e985d2065c59e80bf166a0b3408582e305ba2d0c59f81df06223b6a174cd6d05ae2d0216cc16101122a120cbc19705b22cfc04882cd05a62d046b680bf166a0b7c5a181df02160ba40da8b3885d30634542819705a62d046b680bf166a0b7c5a181df05b22cfc04880c701ea2d3c166810b0e6205847868b2c832f03d45a780eb166e048c09080bf166a0b34085802d029216cc12d82690612397c0ef8197168507f60b780788293008401380b701be03b406e8433169503d60758b37029207f4184802d01ea2cf416f8269024604842d941fd81ea2cf40a482df017e2cd40f08005168e03ac59b812302420b34085802d203e1b3439b81fd1cbe0244049800d167e2d241e0859d1b8609a42f3831b0c9107f60168d6d03fa0be45a0414981ea2cf40168b4305d205246b68b4105a607f417cc59d0c3105265a18005168e042c05f8b3505d2407c36687371c7e03d459e81e101d62cdc090805f059a00b472f8cc7001a2cfc1e082d90b3a1b7c13440f581ea2d0405f8b3503c20b3408582d70e0a096c72f814906220ac67278b3884b700b4048809318f62cfa0a4c0f516820b5c38280bf166a0784166810b036903d605f8b3503c20b340858d6d01ea2a140c68b39029206d60b58730829300b40488093167e2d242f282b081eb35b405f8b35059a078467140eb81d6096c59e80bf166a07641668027016e0b5c38280f52126338c54240f5817e2cd40ec808f000a2d1c02f82cd084210ec22084350d762d245a78b4b0e6e0db436883ba81d702fc59a825b167a0c3c5a080eb04b62cf40028b47017e2cd40108027016e03d45a181490842109473a80dd16422a143bc8b3882932d046b680bf02922cd207ac0eb1ada096c59e80bf166a1e140028b47017e2cd40108027016e108421280dd169604045908a851b262ce2075cd6d04b62cf405f81a51fde2cd40ec8005168e042c01780b701b60b8c16e8b43167e0c4419e80f501d606d42168429084a14145a78b491696101430b8e71091a39a20fec005168e02fc59a810b0042009c05b80df01da03745a58433085e2d3c0fe8b4884b700b484f825b1ada2d04169861884b7427c12d80bf166a0be416c82df167e2d0c18680ea85f3023c05f8b3503b20b3484f825b021600b413483091cbd096e0028b47017e2cd40108027005a02dc210842d084a2d3c5a582e120023b8413480dd02021534542414983b20b34047810b1cbd03ae05f8b35011e0764166805f0d1900160a480eb017e2cd4187800484a309dc59e4149805e05241e3414d807a03b466e845d1692101c6514149800a0c2405f8b35005a036c1348087861e2cf2002c005087a2d3c05f8b35084207842188b4b01da042c16684371692024c71c81610192006c7178714800b02fc59a82cd005e006c05b83c70b3a00145a58149150a063428781011672021c71781d304d6096c0b08f1f1679) (q (ReplayFast.packedGroup 6 0x2ce40308b3503a6017c0718b41211200445a385a91cb20ebc00f80ef169202245a78b990aa61b848434011831a2ce40308b3502d6063459c8061166a002c5a580ed01c62d04844842503a634740788c4d1c1a2aac1e4801106122d141e08c990b3a031c133808681e3038c5a0908900c22cd40058b4b084a063459c81d301da34740b68b4d05062d2421d80910012003459f814701e20f0416e85e51c7e0f242ce86210dca2d140e78cdb169e154c843416d884a074c0b683cf031e0034626418f82da0f3c12740e3a0ee002c5a5818d167202dc1bd80e3168e0a0c5a4406180c2060e0058b4a80c735b41014061831a2ce403081d7169e13145a38283163a2d22030c0b700c22d04149907701c6063459c8b4905062d1c25c80631699038e21d81e880c72d24221806116820a4c04180ff168a10645bd9095124901860d39089031a03b40318b470306038c5a78427031a2ce40b082030dc21d940718b4f21120b940aa84c90982149c33c818f0e7a018459e836505163f320c7c091011e2cfc59b838706c9060e59c80ed088612e42628b4d169e15ac0c184270f7e1eec70f4063831a2ce41418b49000a07545a28065009a2e34212806301da063c1e78b4d032236fc66d8b3b04d612ec2578e0504522cfa0c7c18d16720a0c5a481d5168a0dcc026809b084a018c0d3908900ca03b400280b7031e003439e86e10e8a10ec101845b02c2101c0af8c8b1fba0ff20d3c18d1672154c2aa81a6831f063459c8283169207545a2804d06e610940319089031e03b437287491caa080c22d88230306101c7648b4c83ab10940319089031a03b400280b707920da40ea81911b7e057c59d830907761cd47298e0b1caa09e474887db177a2cf20eac3c9031a2ce41418b49084a018c84480ed169a15540c181d504062cf437486e104e61c3439e837705da02442ce86290c6107560c68b39169a15541418b490792110c0ea424f83a603c20eac18d0516026c032800503aa09e459d821b1b16012c01980c701120dfc8138e37033907562b6892882a72d1c59e82c700c603b4210843b08822d245a7809306da1b440ea8005016e075c0f08b39166a063454290210e6a1cdc70586a500f20c7c0b08152848f075c59c415785ca10ec5a48441169e1b441b6809300c603b4210821b04462cec59f82c502ae075672a818f9ca60eea0abc18f029b07840f1824e829710fc0d680b70295047e05b843d023e0b4c0d6814b82ae2d4208fc4b1169a0f6c21e8b41098a12f459a8b2d063a1a6c35286c30e96075413582e104d2047c1848b37029602ec0ef8b4321162d440a6902916890756132826306120b7c0a581df168503a60bf81d501d20c2402e8005016e091c5a0872304a62d2c14f8db1084a109c4648b4c853f09f412dcb51167616ac4964253820e02dc210810b1d8d091e1729064848b2d0476b817f03aa07e46b6806d000a0b7c18c831b0626091459a8199048e169c3d4825d0f89091e18480b7048d092e5a0827f02fe07541848d6d000a02dc04c906516860c6418d8313166a169c123c69b0d8614940a2424584fe05fc0ea81f9061235b4036800506320c6c1898b350332392438682450f4a169c34d86c31c0e03aa122c59d1b2e1a5a0d6c103167205fc0d68c2f1d6506d60518b4e835b24b459d803b02062ce40838b4b00ba037c06381d504fa2d4403882891cc2098c49c8eb9167e331c6f9824e834f2d3425a8b4e8337306459f419783aa080a03ac03b01be092c03a8b3904f6040c5a0419384ea0b1c6b68005016e398473280790a0e058459681538612057a0a4c37102a505065a2803d07b609d48458cdd208504ae59a81df17e104361e983d9116101de2bb85988017002c5a08b510c5a10d42218077018e2c840808b39150a043459e812b02822cfc0a182c702fe35b418481a918bd050e5a08b39150a2cf40a18b35058e09fc02e817f1ada001405b815f01462d3c25c84f9132a075c5a382530d6a16741e685db0baa2d142c882948283002c5a0844316a201dc5908b3902022a1421a862d021a2cf40a18b3502560b1c13f805d02fe35b400280910282052418480a3169e13e44ca81d71c0a38041298b3b007a16745a285910ba905260058b41058e09fc6b68e111cca1c2415b82e682870c3c3bc41418122001405b84b502be2d3c184899503ae399a095c4350c5a01dc2218b2102022a140868b3d168209fc00280b7169a068c0a08b3f0256384414f830918e505062218077164204045a684350c5a2a140868b3d168209fc06381410b3a16a45a383d31d4626542148365169e2d242f28ada828318946c885db0baa0a5411b82aa821b2d0413f8b3902fe031c6b685ab173e188459d85df20961b242a683e9049d01de5a0862d086a02dc03b8b4d0282052406e8099167e050c59e85ab0c4a18846c8810c82932d34032806700d62a140cf8b2d168e0f4c3da414384e62d340a0862d086a04ac69a8e110b3a0c2c18786250c422d0c59a8d91021a0cfa095c273058e35b409541419ada0b0c17182dd05c22d0c59f8b3d061609cc708812b9cca38b4384869b05ce0acc59d86f7150a061403c83d907a62d145a383711cb101de316843508ee11cc5a08d6d016e15742b18b4f167226540eb812b167a018413980770b3a05040a182e305ba2d0c59f830b0de6) (ReplayFast.packedGroup 6 0x1d240098b4b084e153c22d814916f6018e3818b508027001c5a384c5169e12e45a68b4100222a1402f8105167206040eb855100c5001e00580070d361cb40438b41001a2cf41638011150a017c13a8e2d000a02dc5a58109084a0eec009824d06122922043c011150a0f440c1400780222a145a0800d167a09d402f80df000a02dc003815f02c21d640388079167600f41e883d3168a2d2c5908b51169a050c2c884f32099001e0088a851682003459e827500be037c1848007169e12d45a683d301da01e2003c2c700222a1413a805f085a021c0eb8b3916421bbc0b68507000e04b437c408780be037c0088a8500ba002c5a583d1017d00365a0805f01be03040088a8500ba001405b808702be19a418c831716860b2413f80a3168e003434d85a708be05fc5a78b39085a053459086ef017f3b94000816c801b028c5a38b41010e2d4405b800502be0c645a182c9062e19a405f859d0b4a003432484bf169d02fe0088a85016e00140af827f06322d0c164805f01be031c02e8b9f167602fc5a684b5169e10b40a68e0517322cfc6bb8b48817f0044542818507d1028e05b8005010e057c18b866900be0324260818703b5021e02f80c702aa021c5a384c10992089c7448268810f05540b08b4100be037c0638011150a021c34d87591676086c04bccf504c1021e396815502c22d040438b4f012e0b148508b3e812f00445428b4100be037c063800d0b3a2d4c5cf86c903362cea006c42d0e5a017c06f8011150a01741df83c107a2003459082470e79021e02f80c70022001425f84c70146089c59086ef04d210940fa405f825603845a3805f087a2d3c0f08b35078a02fa02fc00b169603845a3806b00222a14043805f167a09d46b680b701de2d0c16d8b3f0282167469a8e2d0d36025c25c8b4d030a3c0a04bc011150a021c02f8b3d04ea002c5a580b701c22d1c03580ef16860b6c59f81410b3a34d4716869b02162d140958b3503b2078459b8b4f012e12c406e86e302e105060778b430256002c5a580e1168e0044542808700be2cf405f8b3503c22d3c2588b4d1afa050205fc00b169602fc0708b4700be2cf40438d6d00222a1425c84c5169a2d3c1ed854f075e064c5a4874908b605245bd40ef825603840778b46825704ac59f809901c22d1c03580b702960b7406e414b81c20802095c00b169602fc0708b47010e017c59e82c700222a1413a8d6d00ba024469d8e550b3a39840858ce51689042e01e83d720b103be0ef81e31d8103b60088185150902fe0778b4f010e017c59e82c71ada0044542827501da02fc0958b4301c22d1c035810b17ed03be043805f167a0b1c6b68011150a09d407680bf02562d0c0708b4700d602dc213842b16962d241718e42817f03b459a842101c22d1c035808700222a1405b80ef169e109c2158b4b1692390c1d780bf0c123c2c59c40ef81c212c45a340ed81c22d1c2628b4f084e060a070c1830762021c02f8b3d058e004454282751ada02dc0a983d1084a038459f809905ba03740338b3501de1e8c07640ef83be052c5a140e180be2cf40088a85010e09d416384251ada0f4411a859d0762054c10c80e116860b8c077814b166a0cfc04b809b166e2d240ee836d169e1a1c25a8fb70326177c37f8741055206bc1f5414b85c602dc0ec8b37012e378c06e40ef80be2cf4048842500222a141e88087058e09d46b680ed80ba3b92070c05f167a08642128011150a0f44043805f167a0b1c13a80e1049a1be4716869b07ce001c09640e180be0c2c59e405f85c2060c5a885ab01da2d1c04380b700be098c0ab8c7c80bf03b45a38087173e2cec0088a8504f600ec0b686a30e1a35b4070862900be2cfc07786c880bf0b1402f40ef80d2021c1728011150a02dc811824b204a2ce2076c5af016e038e21f80e2810f00445428b4116a203bc0438b3d05a616bc0a5408780222a1413b8b4101de01ac04380b701da2cec0c68b3f1a6a38b434d8191031e2d2404d847e831f03b459d818d167e2d040438d351c5a1a6c0c8818f00162d2c077806b16a2004454280b70846112c5a182d501ba16a43ee4191859602440058b4b168203bc0088a8500ba108421e844b03e62d3a0c6c18f00162d2c5a080ef00d62d440088a85016e3b340c6823f086e18a45a28b49007a0f5c66e40ed80162d2c5a080ef00d6021c0088a85016e03b20c7c00b16962d04077806b010e2d440088a85016e09ac147828916762cf4076c0ed0d3638b410b8b3f087e3b32076c011150a00ec07690591d5a0f6c0b781e51699063616882fc828f004415140ef810e2d1c0778b5104d60a3c0a38b3a82db0f4482c414780222a1401d800b04662d2a043c087028e2d1a043cb510b3a021c5a58b911afe0ebc20e4087887e00445428b5101de0a3c59d803b010e2cf4135859d016e35f45a283d720b21a6c716900916860b540714147810e2cf4077800b16960bdc0088a8516a20a3c59d803b04d60f440f69059169e1a6c3508e2d0dce402415282b081e332fc59c40ef99f62d42071c06b01ba00ac1e3408796a20a2467d4061844e098a02fc2b305d500465a8818d1672018459a805f03a6002c5a580ed002209ac149828b05222d0459e8b3b02d642241878e910dea399470585ad0dce1c240a2806305da002422786b88023002c5a580ed031a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x260058108800b003459e8001000e2cd402f8005167e111412d4005801e2d0c0068b3d0012001c59a8011150a000c59c816900be037c00282230ae62cdc226803500762cec140823a801f017c0838b4b001a2cf40048007166a00445428003167205a400080bd0172037c28d80710d360a1c57b400d800200141678b4301d6001c59a830f00020b2c59f805f058e2d040048011150a000c59c816901be113401e803b168a2cec11f8b508013004454282510022003454240038002017c0088a8502062d041638b3d0012000402f810316820b245a182c5167e0b1c59e80b900222a14001805f1642004454281031682003c5a383d1000e2cd406f81fc801f00041648b43058a2cfc1638b3d0172001c59a805f01be03040088a85000a358c189831b02de169c001d0a30d3500060038b3500be037c0088a85000202ec007800300e62c82007c079168200445428275010e2cf2001c001002201e402f8109001e2d2459c8013168e001c59a8a8500ba2cf4001869b0d8638b41d7859d212e1dea007c007166a0044215800e80072ce402e8b3d000e2cd40088a8502d201e402f81091682018c0008013168e037c038807500062d146bf859d0fa216b43bd405d8002004c5a3805f018e023c02e8b3a811f001c59a8011150a05a403c8b4100be037c15d408780f22d040088a85001300244534079800202ec0038b3500be037c0088a85020e2d2c039c0792135018e0008013168e0c240398b3d010e108c0314087800e2cd402f8011150a2d2c590810716721de45a0407380be00445428073167601e45a58b21020e2ce45a0827b048901e60098b4700222a142138b4f0b76047a039c05f018e004c5a3805d99422d42009c007166a017c0088425085a2d2c590800f816a2d3a004c21b04d60044542827f01ea2d02000c011150a000459e8009001b09ac13f827d16822cec10d80f48013001c59a8011150a05bc0068007166a076459b8009000a15ca006c00900022cf40068007166a017c06f8011150a01747008003007638e459d830901250036002808f01d500060088a85000e2cd40b780090002004c34d4001828e017c06f8011150a01c400780010019004e3618007166a001478780ea801f017c0038b3503a62ce459081e1169e037c0088a8500f21bbc1ed9099168d00360068b41000e2cd40088a6d150900360038b3500be037c0088a8502062ce40e98ce28013001c59a805f01be03240088a8500ba2d0c0ef800f1682041c0818b4b167205a40048b3d062206a45a8800d167500260038b3500222a1402f800f1682040c59c816900262d0c06f877d167600ec039879300e20024394407380222a143be8b3b0076017c0038b3502062ce40b481071696077c06f805d04d637448238225167e331c7308522801f004c0088a85001e09ec13a80871676086c59e400f80be037c0088a8500ba001c59a8b4303be01cc72a8e651c7e024459e83110146003c64d409180260044542809100762cec049c21b00be031c04b4091800e2cd45a181df00222a1402e805f01be01cc725407580222a1401e807480e7004c5a18007166a017c0618011150a001404880930002002459f8b4900e62cec10e902b168a021c03a869b0d8605bc07340a386220932043c05f018e0044542826b04ea098459e407580be037c0088a85000a02dc0858071164203c2039cb4300222a140038b3502de00445428009000e2cd40ef805f01be0c34039401380262d0a039c1451c2e1d62009c013011e2cdc00280b70371004e0038b3503be0044542830900261a4c5a0401380be037c0088a8500ba001c59a81df1caa38fc1848005016e040c59c817b1d9d0036006873d1caa38e434d8e650006003c803807304aa2d141e8859d1afa2d1a006c05f020e2d2c0038b3501be0044542809100122cfc0a2823f0b5a2d143509006800f017c0088a85000e040c59c817f00ea2cf40088a8504ee01d459e800d1c5a004c1848e11167e19a402f800702062ce40838b4b018e00445428fd709da084c257824d169a02e46d8407580222a1402f800702062ce40098319168603a459f81ad04be3f5a009c00700be00445428013167a06b43328074802702dc002815f00be001c081801100260034396805f000e040c59c81071696037c0088a85000a0f442129021077e2d242ce8b5118e22cfc16586b503ae06d203ac0b7000a057c006872d00be001c0838b4b018e004454281ad0efa167459d803b00ea32cc2608b471c1e2c1203ac05f00222a1400381ad0b3a041c5a5810304d608cc009c1a309722d1a006c05f000e040c59c81071696037c0088a85000a02dc34d800d167a06b43328013169a12e42578b47044e0f4403a8dd1197e09ac03c407580be001c0838b4b02062ce40098b4d096a2d3c2a9800d167a1b8406f8011150a05fc0cb401380be00445428007001a2cf40d686650d36040c59c81071696037c06180c1000a0f6c0c08075200e2cec5a2877d04360c5c1ba400d8d360044542827700be001c0818b39020e2d2c06f8011150a00345a684b9168e0f440bf8078801b0f6c0c08078800f001c5a384b9169a2d040068b3d058e0044542827500be037c04383db16962c840098b39021a1b9c0c0859d19dd021e0038b47098a2d3c25c8b4d00222a145a0800d167a017c06f81930dca) (ReplayFast.packedGroup 6 0x11da162c4670c6a106c07c82c388362ed420b42bf857e298c2fe89aa857f17ec2fc898c857726c44d585f114fd0ae6331852f0d110ade04082948567398c32186be8563161411642ad8bb60eca154c6510a3e19fa152c5d10ce10a8e0fd84dd0db90a7e0f881ba852712040da828b89021c4c27981df03d20dc4250428789b62eea125c0fd0929048e0de8123005e092a0f6c1ed037607bc359424b8cd207b40dd81bf01b207c462181ef04960f1a141c9a50066161463a42818a6e41f2132c5eb007d04960ad812484b734b46834255835611f438e905284a303344d2825084a7371468a42518cd2382483f405d80ba21f2127c88711ce04a44ff40a189de02845f9424d8d3e336c653841e849716d4195424788ce18d2122c4890a7e34f410b8513087604bc58986ea847f14ac7a441578912055c2894235891214fc69e8661183908963ff8d1682af12240ab87b684470b84134421984fa349a10bc4890a7e34f433086891e5a084e0f78446840707f462c42019f8e14ac042856883fb12d409787b681433f1c29580a083eb122429f8d3d0cc216dc09784d518b2183c79841f3937e13944db41ed824206f20f4c131026600ca0c1c651030507961f9906e83c7083482a40bf80ca02fa0f0c4250669077e2798d2a83bb19942bf41db890232020ecc065200507561828fae836b0c0c2c041af80aa37720d6c20506c9069631f8ea08027004c26183d3079e0f2c58d4013802606941ec83d5164506966a683db162d004e0098d4e832f0b7c13341918cb619d201fc191036a285c0ea89e1007e281c0d781ad035e28ac0cb89c50ca61edc4e881a51d95065e0da8a17082a28a40ec8a0713c200fe01f8a11035e28ac28f84e5032d07660d781b5142e105451481ad1002200c0ec4197835e065a0ecc4890cd21edc289812f1e7e1bac62c85b11ed23cd402c8fb283af098c496857b0b29075651481d38b9a312a0d7c60b0c1a200c40081b5142e181c471803f1422198408580c505f606bc5148bb10b9a3d0c4418c310c6a245475581fb2002040456e41af836a285c17d81af122a3d442358a5e835f0bec4008803065e0ccc4e28e5b110506b628e8a2b0c9600fc50881ad035e220c6d18a291ee606bc4418a2b176235ac51441af835a28ac01f8a11189628a4274871f007e28440fd88e2835b06b40d78a290b9a285c0dac5fb12b106be4f0803f142228ac2728d6a835b06bc50b81ad1452289c01f8eed142106b65d88a27007e28445158883035a287c78987a10ed6278422b84e70aad06b632d85c3035a12c46cd41ad8b8630f417081ac835f17cc51341ad8882188a0d3c4f71e8900fe01f8191944e17dc4ac403f832200fc0d681a7145234bc3168564835b069c27a8a28807f00fc0d7414d829a128201fc03f110614040d689ef036a19da01fca2b034e28a44e88161035a27bc4f081911002200c47181d309f615945bb85670cb22f046ef895908ca3a640458c53040e287c48a89c5013e100450380dd007e09240378349152206ac16f8b6083a7238c0d38a2902c206b44f789e113f604e4094838d09c213d43ba81cf874a300a0dac5cd0bf2285a0d6c1ad035f069c51441ad832213d47a441a99e0a3da20d3c1ad145606440d481a71e9227ba0d6c803100206b410782070a1906b60c88801100615a4232846d1ffa06ca0d4c4d7032230ec3c486db0e9e238c0d389ef1e9a07e410684ef110627ec0948bbb0392281c0d28fc6834f101c52f419b890a018c7cc41918322119c6a34191984a28a428e819109ae14d40cbcd6b1455064e3338ae083233094514851d0a6a064451589fb1d0a35aa0c8c56d184a28a428e852b0a6a2fcc5158ac30f3a1b6c0938a0703f2238c6f289d0831f03e415e418d84923402009c0131ab1061e2e18c30830b191c18181b91fd1060e2b8859e830300fc28b417d8c2a03742a28bca82f7047418341718bd20b74312416d972a18d20b4c5631c99027604e82b916a9055e09784cc82a70d9c539414d8aca22f42b3414b8aea3d9a09bc057093e04da0a4cd91096a195a0a3c325064e0b7c03041458a3e37aa0a1c2271a8505061a48974825b05546fb8071134a3f7a095c53f09121ac208fca4514960e3c52b410d9ad63c9a005c577001a01dc61c821d00a2002a085cffd19b21432081c5ab1d5503d63ce87190ebe18e41a140f1837206f40f8851281df2c6c2058b1881d32d6462040e781ce03a4497409d813a0ae461482bf186903b601680311efa1a9c1d540eb93be275c1ca89d881d3249c073838d1255039e746892681c303dc056405380a61aba05fc0fd18a102f632f8688817705b421287c68173134c19040b7841237b205ac25906a23e7a051cb7f081a32b204bc5fd0bf22662049c51f1742142a048c51f0cf61db42ac408f8062021e16e82aa80f31614006407580960222039c6050a4101c602a804b033d018e017801f0269017e4fe812911c901764fa812911bd00f601e8bb302f22af201ec16702de2ab2009c4c307ae2c92008c4811cc5003e1508340801b0fdc2f4400b8152031c07d8dcb05590026322863d0645001e5578173030a05f2002c4af0976089a001c61d0c4a10ec2f44001800a0c240068b3d000e2cd4000805f00061df459d8445167e0bd482340038022000c004805e800b0044001805f000a)) (q (ReplayFast.packedGroup 6 0x15ec0f4448f89e6004212dc57904b511fe18e8de888c711ac23180dc88ef11b431a42c588ce3cbc1624469868e1b0222fc1ff06c901867f8806088bb120426a4049833a06840248d7a88b711c4726810706c9113e2418e7a889b12242a08c4288970314064854a888b220419989108883120c324443784620ef2219c15106410c5e323831709a90cfe215833e872f10cc25184a1072e07a2219c485046207a41cf84a880a7105c029841a88633d6401f418f831e091a215cc7f094510a60258343064e3ac432184c11fc1073624181cc884f1104630442385ea0d920e6cf651d6103d61a48ddb0a3e06ac07a414d890205320bac4ef02e905365f984ef0299072610686bc8083072402081cc85a314ac16844218c22184c06e441993be17ec4a5440f85ea0bbc06e43e789020f9a0f1c53f03c510262a380dc85930d84164401781d205bc00b8b290812103c54a440b865a26da200c84906fd0fce12e81dd07790fae70c82948217182c08543e9841e03720d7c0f90159001e00381ae85d7001c17542f9800e0be2145c00705150a4e00382928507001c14142c9800e0b220f4c00703d109460038250825b001c0964185800e06120bec00702f905b6003816c81db001c07643e7800e3972039c00700e5042e003810a87a7001c72143c1800e40aa1dfc00720fd0ef60038fb28777001c31d43ad800e2ea21cac00717950dfe0038ffc86f7001c8004377800e14321bac00717190dbe0038fdc869b001c4cb4343800e26921a0c0070d4d0cfe0038eee867b001c75b433b800e0dba195c007075907fe00381fe8653001c5fb42f3800e0bca11ac0071b41037600380dc8067001c0194231800e359a101c3951135078e33082030469035606a89df0c02078a112c2c30152007c6d241e38bf617b44be413b893204a434e40ef898a40f206ac9df0be6278a069c6151f7903461d18c93094d030e0578c2d00a201da035c00d0afa228a034ca4d1f122942033c007065101962798720804b0fdc3588517092206e2010c3970941005e0778a92800f005c6128006802f001c3ff867100ca001c06a80c3004a008400b80670ba611dc68d8bb102760eac3f8837f069a059c3d640658ffe001c03285d100cf001c19d851d06e9019633880068047115c01e40079012008c3d680170042008c09a8023000e01a40339017197a1fac1b0832080470ddc1bd87f306f62024003806900ce01940108017027a06640fc836106423e5403387ff0fee136c03584790a3a13543448489101a147c3fa4007800e01a40328299067a1f5a003c023000e034c0688017004204d465e87ac81a3034406185630421034e011800709ae110c19e80d303f2083419587f706f6156c3eb85cf0b92078c40440d380ce01940108017033236541bd813c800f019c0328021002e034c1128135000e1f22069c0d3044b019c80983410449034e19e80d3018601a403380650042005c09a82310fae1f3c003829501521eac3dc87b51ae2137c16742318042005c09a87c283c71dc43c5876f0e9e379c3368825107a20cc31b8f6080470cf41dd833f0686202403281e300d2019c3eb901705320a5401184a7034a1faa011c02304610d0e1dd833f0042005c1a18134869b01ac03380651b322adc1a68c44867f20243fb83bb00d601a4033837b09020cfc27287ff09aa147480b83d30fd50cfe1bd87f70f6a13a419f8331101d0eee80683bb0fe10cfe03480670642340c19f8347202220a21ddc33d0fae0ef40328067033207e41dd819f09ae01a43fb880900ce1ffc1df851d07820f4e1908d03068e1e6440643c19f2a11e21dfc80900d6019c19f84d508f61fcc3f5864f0cda1e243c8874f0ed63d842ad87fb08ae3d4440243bd87760cf4035806900ce019428180070f4e1ed414c829516f2004a1ddc7f107760cf4035806900ce01941de8013000e1dcc1df87a6877b0eec034806509ae1f3c1bf83bd0abe0cfc4098299077f2de414a43bd87760d942b48cbd068e14d43e543bb80ce0194106819886ff01ac0328ced180e30041e68aac867b202419987ad067a0dde106806700ca0d046ca8198867b0ddc19e832f06fe1faa1c3c5db0b250dfe035806900ce406468181a50dfa0d1c40688b520210dde19e850306ee2cac68186691a1d0cf619e87ad06f713cc112433d868601ac033833d06ed0de613e827719890dde197881506661ec21bacbb1067e204a1a6c3d715710d0e27e834180ce019410681a0867f01ac0348067034a1baa19ec66916050cd61398ae2865703540618f0a861b0c341858c3284f709ec57e432386462cc480a8d5a85bb17a416e84ec8647347c5e48b26863f0e746e041af823212740d7431d8af6086c2ca41c7838e2eda0e2c31d038a070c5eb431d800207045be40eb81d627e41c689ec838f2dbc0e381c116bd0c6e04f800086270314762430f9aae35741e48d608147028c65b42f99f0a33ca176c2e104c10bae248848f006503a65ac80e916b6103c62342e98ada07ac2b242e78aee184c0b8428d94e634542cc41e18ba230c2021c1e1051a010a172c3d11d450b7e0838cfa856b33345c282b519a90b6e6e58f810d61096e12d8d9c85b3137c26d897885ab08bc4af42d18912133a167c00117ea0ad45fc405f80be2212166cbab00010b2e296851685932e5434442c7820e) (ReplayFast.packedGroup 6 0x9a2393c989076a1c9638685f50bee2532386c70d13e11c8e7e3820120ae06e2365c6af0d960bbc0268294840b081410486fe8e1b17d438646cb9b8a3df436583a68e43242438fc5fd11d91c7664c80fd03391c5621a82c28ddb01dc2bb8f7d1b8a185c37682ab0c751c362fe895a8d733df435c470b89be3852384ca3f0bfa25c2382caeb15de154c56b43db87b618b400947039f4e0c9a37fd06b0711129627984a486230c4458a43898c2e185406e40ab80a202aa1a2c12b0cc2122429f868905c6188421f843b20390a761a28389053a0f8c1c546fd92d217f451a46a78d4e24042fe89308d9b041c23846418c8226342fa89b28d4f17dc2fa88f48bcb1b3435343d1961a0f442f246f9950617b476e438f87421662034c38f00d11a0635780db0d011bd612b82590d5d0bae17580328de717a430b8d708de32d9c5dc80008ddf18b42b446ed803e007430b861505560ff42f446e9837607bc0f886888dcf25d446c81ab133d19062fe85f714d5114e2298640809f3cac0278e450152105c0648f2087073e9405442eb85d60e0a047c067011e00ca15bc2b701b91b96334852b1f8e04bc62c46d38da6021a371c5fb12d11b8637085f30bf625ca370c9710bee2902353ca7b0bee2682351c6a30d4d1b7679c8a68812f025c52d437d875e16dc1be8d2c8daf32541fb81708da700b428c46a58d4a26cc2f989aa8da317f4474420b841601ca1e5c3af032a00c41e542919b1a0a4223bce3b1b1a11da101c89d04062282366c5fb0be6268a351c6a30be621ba364cfcb096a39f220ec41f083a388c08083d28b0717cc2fd88d687eb042406e426984d20a5a1e7c583011f023c1fa43cb8b063ea2187c30f079635541e78d5087ab1b342fc85fb13050f2e1ea83cb1ab50e0e1fd8382871f0e3c3648a708d9b26442fe8a548d970fec1758518810f021c2f446c9871a0e44531438f871e0e4452c445594ba1152148c29101023e8a051c0e902d6028a360ca8d02de027235dd0310a051ae61ba8fa887f300bc1fc46b78bee17cc4378971132226644d082a311a91ad60f28aa300651abe155800287f30fec28c4173991e05cc61143f587ea17a20c4c3f903111ab635685f70bea17cc4c346ad8d5a26a42fe8a608d5b17e42fd898a8d4f1a8c43846a58bee17ec54046a38bee17ec46046a18a06134234ec45714691a6e49d89231282218c49f82a311991a5e49b851f1269055e2a081568d2716442ec42c78b7a0b1a346c68d04fa09dc660468f8f8209dc2af468d95d609bc57d45bf9b7600bc20145bd81b6032417e44ad8a6e14cc179427184e21f021f2c3e512890f6e2de8ff6879b12b42df41c3951e1f041e68b6700020f6c0e18bbe8d0332d40b843d79a2630041e68c0687a30f5c1e88d248cff2aa45564675981641e45ff43db97a20f345e943d98cea0f6c1ec83d516610f6e58f83db1aa919d66ab8d6107ae2cca22aca53148e1154527457b8af61662320c8a51136115444f4271838e09c42af431195820c4458044538c8222ec22988aa8cbf180c1fe46598182033417e46578c620d92320c45108ae22b231dc07706ea0e2a31cc3750bd118de1378afe84f709ec68c8aed04ea335a13dccf104f6330a04ac827103e205c3f087d3012a2082319c63304e609dc587463395fa09fc6784631818e035c108461984ee34041e88d0c8c1325bc4c288d313061b7443545e784fe09f413b8cba80732b9c57583c915c900de01c80370001179658383c91611178e59781731579170e0bc816f175d16f669f8d3287cb24cc1f2893c8b77114453545b585ae1882168c66909ee0554168423f877604ce1a18c74826320b46dc86bf026204cc1dd422589ee1af4233823f1e92082c11282bc846b17c42f5895a831f063c11a45b189063ed473e45ad8aea2c2a2a4ccf90b3514be5dd899a88131524204425b8aea096a18bc641062d03b601480ec8703190c1c04281850214ba254c467083d0b4e2bc84a8830b0c140c241d785a6075a05dc3d1017503b600e80ec87030e042f142d985b226022d3c5c50a8d0b664bb82d909ca263a2d2c391071e22a22d1c32f138d15662ac84db09d2223a2cfc20d034516160fd855a889311240d945819426136c4fe457f8346044c0d045738c9e193451e456b96a60a622afcacb18aa2dc4627455d8c9e3d5a2acc89109c628da2aac2f705360a64170861e8aa3081c267454f909e22321bdcf8b06f51536295814c8a8f15d47f645459f2e271a297c53702990e5e27983968a5307a438942a18542027c5c54527920a0cc442a452586520d92291c2f70c6a3e8c7c58435018e0d6c22d45218c9619f21bfc1b30a6a321c1bf451b92a625444a480f5119d117e22f86348a2f0e2c30a83fc8a2319140a3450f891a131a21bc39b086d1436243850a86e30dc4285c239046e00ca269c23109a5141e06b80c505f91416169810705f913ee48085f1128513861998908886f15d41d1843689a707a47ff44cf8a6215a2140c48109de0a02178c2f101b913362bb8fa083ef07dc2a544c98c0632d2219c3530865131e3348ff4898717f44a5437186e2164a251c645094512fe32284a6894718f425144bd80660eec254c3990b250d062cd83990681129e7c785948497067c125819c89470c9c192831d1f711276231863489233fac1ce831f0b26))) (q (q (ReplayFast.packedGroup 6 0x1c2c28183f7005e122428c4759879e254c4328c3b0f221dac46784811bd6344416dcc3b0f221dac6fc82db05d20d1c1cf82fc8e9721b427288688dc721fc199890e89d32434199887c862f219419988ec85b309747a7420b89d2254a071c0e30bf2082c3ae40b9841a159c7418155016a411476f80b8816f35bc05b40e38cd6038c3ac85fb0eba05444af82d90bf630ec3c4875f062e25444a788cf12a61e144a443178b0e08f43a28489086237e435886c5068e150422386b282a30d54303860d0e95038e33585fb0eb20b6405a877302a21b8c3bb875d05ee17e423186351ce217246fc83470d663e7c1b283170412038a3bbc77302a202d43ae82f70bf2325406e82090ef91b8e3718773816a1dca3adc75b0f31054606b843306a6054481b825d0df63f9417b80028ee70d5463084090412108a3acc587072d1c7633481db17e604d4182815b064e09740c24225868e4042105c4f704160892354c3030eb10e5e354822b072e0c0c12f8de88d53120427981550cd21d140388eb0824b12340924047808e1254080841e833f1c740cf443d8d52077c21e84f3033a07dc0f58f9f1d2e4112396c303064d132e2d48e71099637e2270c8850666245a268c4e110f109060148019048102de05b872d09a10f1605a815509e6077c35480b7078a0eb2396c3c501b91c9e11680328a371d1c28d86010eb9146e28d86e38bf6257a174c3f71f25082e23386bd05d2082a2a8c4fd0ad9146e3b986e30aa217ec28d46e38e8e1b8c19785f910921dfc39646e38e8e17e439387770a1e083427e86bd0dc51dde2fc88490e521b8a393c7930f021c9c48584db0e691c9e2a887930f0230ec3bb87910ed61e243af874f0bf61c9a3c9c7810bf2143c3c985f30b451e4e10684f70d791e063c087468f0b06ac5ea47818aa21e04335858708321e1445a8c3a8f0b1e243a785fb0e151e0642485f90eff1d74394c2f708ce1ca410384d70efb352c6fc45518aa21d72371c5f30dc51dee47687798be200fa2a8c587086215443b98777865e1cb62fd88ec8aa317e433c82f70aa21dcc2fd89490e5a1dd61a48df88ee717ec4a345519092119c2a882070c0a2042385c94f0e1625423b2c4570b090dfe30a837e8ebb17cc2fd895a8eb7419423c428791ca28244fe828714251c9e468896712c62594143c4db050e2f540e0872e8e170e443854207840e1c9a1d4c3a920811d6612b8de88e973e7c6f882628e93139450647478bda00fa3a2c0830bf21b52024c20d02aa13dc0248e828e8713240794741841e108a2d2d05d10f5080e2fd8864827b169410140f3841a13dc0799045005e01fc09e46d18da2235239fc2f70b921d72398c73112111b7619884e31375149e13780e68a1f149c1998ed8890b14740d343f98b0e1b72172c48307f100be017850e84eb09d4172438188760e02010c48500411096316903a85cb109417242e781b60b9a2fcc5f90bf6253239bc71309023752390c20906c91bb683d85fb19051b564aa85fd13d91ae62728f6e8d0341c4657443783f20b5a0dacb7509061e6c0da84368c7741ac03b84cd0c7513261158184893715dc26485e880bb126c70a805c8a23190c28845b5983616d432b44c789020e6c263863b87460e6c11f453d87361282251cf35045510ae1039034877f04641464375838e2d943e08f290abd0bf65ba81fd077d0b5e0aa819885732dd40ce42a7892e280213dc5c50eb909a62b484ab0ad9094e18182628107020c52f419d890213cc33481551f2105f624086d5085605f20c2cbf303b61204277817d80c6131c09a413382aa067c655804d1f610436251859481e7083427b81550339020e134906b00ee15dc041839b074604ca061cc3b1e49020e03b8083205e3df41da906b04d203cc06182d705ea0434331817c821b15dc16b86ae81e740bc1da80771efa15dc3768680818719ac04182b904d201dc2bb83b5205e33946e28f7d091230dc29e853f02e20dd402686f50529020e06182b900ee0ecc134866b01e6020c26b84b704a640e2079c66b04d20ae406184d700ee12dc7be8dc504a618ea061c0771b8a3df415c83b304d219ac12980c304f61704237873701e60b5c17e835d018a183c0dc85ab06423e7428a81550a3a0432079c57700ee41ac079850318de40dc0c2804d0d72082421040f3876601dc2ef863b19b61ae431882ab170e16ac83d863317f230345f58bf501e60a9a35cd06b206a0424210463b80ee18ec1048c99207118ee03b8365034636f4026863a84f701dc12982b91b8a3df42bb906b076609a433585db1a861ae43178fa9009a3f1439f850304f61c8239fc4330e7a068c0fe81988e7b082403947238cd23dec36f42b9857201dc1348577074641ac1cd8132857315dc03b906b04d21c8c1da902f05711c8e134866b0e7a01dc1d98dc50e461cda39ec0c30aee01dc83583b31e7a37147d4862f0d7210ec7e2804d0d960d441af83531b120372365c365010a3f1a15cc6cb06aa0ae437646cb9efa1bd436586808e6f15dc2ed8f7d0c22184c65a82ab0bd11bf639b86fc8987130c4eb45a38b46245a39bc5f70bea258239aceff121d07ce7e0832f03e509a6134873511da0cbc4a3473584d21cce39085fd0e630cbc4dc472d929613944a947298ada0ba4393c20f00e509a639385cf1e6a1c0417b860d1ed6) (ReplayFast.packedGroup 6 0x2441af81fd0641035e0b4846306be0942048c04b1b9e00ec300869b006e377c0fc8dd70796135c048835f1b66377c0258e470c62373c26b85870642094425a833b00ba0e1420f80e680bb04e42c3823d10aa035c34b805d0ea61d9c2c485fb0ade23f2048c58720be39044868091035617ec47840379bbe30c40258e471b9e04e401d8dd7079618042c3823d0cba24e404c809d003a00c425584891e120eac316803702ae04e40c981df84f209f455240378272161c11e869b006e055e3768042806f04e42c3823d20be064c486851f006d04161bc8aee813b089c04c405b80b60272071c3a501ce33245c0808d19a1037e648827715ad02762f3833515bd016e13c826f04fa2bca022cf4110c900ee082860f1bbe04142be865d01c604146ef857d1f4202746e781390096141c0dc8e3d186233fc16385bd0b3a161c7eb811f0c2616a421080df01f200ec0de81a50dd607dc36283a500b60baa01dc1390096161c11e8309064212d401d81c70b0500ee11e905f1c820dd43478a8f0abe1f045b281fb05fa10b410a803b0466011462d409d820a15f46ef865d013a038e181825f0e0502766e781391bbe04142be8fa10096161c11e8c3101c60d441a98dbd0372047c30885a9037a069437581f70d8a11bc1d282eb00b6374c723813d008641ec04e82b502ce114a021c00117be2f945f48be3059a010a09ec3a51c821bc4293855e80b7161c1d2823d00b60cec55a8453027a055c66f41bd895e367a08fc5ab1861038e09c857d0b3a012c2c3823d09ae0d940fc86311c8e36cc1558f170bd216a42d583e304a20c8419d81fd01c61bb45f08a9f17ca2fa413a8bdc81c704e42ef8587047a417c0c980e3023e016c1c281bd05aa2544284894e837b161c82f869b11ee1424486411f8bbe023c31c811e832741ec8308a8c823f038c304897f0bea047c60041578b0e08f42298f410d1a214a082cc31009619ca071c22f151502661318fb90cad012e071804b1016012c0668f4b019e172c310804b01360264082835502923f942f4410580963d2c06785cb019a1892025c04b1e960296071845480d306ac505404b8096038c1e1404b984a038c034804b1e9626c2035d03d098a064a034ceaf0097012c0ef80e300d63d2c2c38139049e029425b850300d102967a585ff0a0600bc052848903ca055c0dc86c4814b3d2c25b824f0272140c2ff802f037a2f1c7a581e880d7012c0ef80e3014a04141278489027219a415f83f70d6207c428c884d00d507c636286b1025e07c42238324820b161c07180a50b96122433480b7020a082a088c4890cd202dc6ef85cb048a0a2431886af03fa3f92082cddf0912091435886d703fa3f946de806a814b012c0ef813901c6161c1a6860f014a093c12b40a5869a0d5466c83890846041407b80fd01be3184213840f0c2e19a4374804b03be04e413580e30b0e0c246188ddf01aa12c425584b509da02dc36f8321060a0a1408880a5074a0f5c33f40a58bbe101c0478035014904462f9805e814b000454580a50d5638fc3888339007a170c54c811115350d36071834d07850afe25b8503057e11bc6064257896e140c12b434d81c6161c1a6839f04150db62378bd11802154c2298c0502d612d45d640bb97fa3004553836d01750e7e14483510b96189406483f10e290da634f841c85630eac6b984a4851330c42e5836505620a241818f5e806f303c6048ab1180a0da401b80ba869b172c0ef81cf9b6618c4312406980d2073a025cdcf00950bf66548c9718ba3bf464e41898676322206bcbed02f22bba025c0d703be038c2c3818905ee0fe40258355084e3184306860706ca07ac0ff833b03c63222025c2e906a20d4c025813285d312040cd82f706ca18c46d9804b02660f1c0f58c4285b30bdc7e9404b85ee199c39f819d0902012c758418981ae038c0c4428386aa109c2da41898b0e1be206bc1df01c614b40c483530b76035c17b9035079609460f581e71fe2310a06bc1890b760d4c06b86690902057405b8fe519b21aba0c4c18907860bdc2ff8601079e0f2c128835106be118c03984a508963bec1414251879e18041b286311b66084419d81050a963de420f85e1073e0d320c4c4830d621b140f883f705d20b94078812b089e04bc223801b05b20bf4128818906be0eb47688f791cda2ad444345bb86a6057481e452d81c6161c10544a580fa029c084446184ba3d3c109903c87d71d0423080dd081e09641b283211f3a1b2c097802d0036145405482430ac20fac20f44618a5a0fbc0c042ef81920fc423082c285630bbc1ae828900121aba12bc5d5182102de1818257044208a4158406580ca03cc12e84330cce055427b80b5016d0b2e2968f3b0595077e07181df1e9611562fd895c80ff0bdc39f819d00fe090a1e1c5870d49077e2f980e3176228b20cec5c9105d02e61fb82dc80cb019427e80b880cb01940ef822a82673e9423180dd08760b0a032c77300ca04cc12e843303390afe22a8a7d0b76294a0f4c5fb0dcd077e35481df078607a2099c6a9090213cc252802f0265082e3568f4b057d038e07185fb0fbd038e07185fb062e17ec1058587191a257c3ae85f90e5210c2105c0e30b0e17ec105870b12be1d7430084308417082c3a5470b81c617ec335858718761e243a7875d0bf210c42ff894b0eb2)) (q (ReplayFast.packedGroup 6 0x8e421a8131027a15d41f9413d85b23edc31386b504b2272a098c5770849048e7c682ae823f017c0048919145a047c01b81111435047e01b8a1b11ce282c518851f0b9e0bdc380863513aa110c0d5867b0eda155c45a84e7087a221a088c5cf0c1a0bdc1aa845f18c1041621e84a281cf194446340df873a066c2bb85991f4208e411f405f80be034203ec79b036a131a02fc07d01be017c073826b06aa3e7c6f88d430bd6183c01f40eb8262020a073c26b0bee0c5a06fc00900cd0276241809c81af0a4c11540a580c208ac0be84d7073a2bd4052819b03163254226840f027e0d941128e7c80fb01f4068c5f712a502ee01b8a0c813b3d945334099806e0e5c222407d80fa18a404c809d18c214746e4864d0bee044430788fc813b0264272807d08ae18a42fb86a70222257c61d8dc70f0e147c6b4903311f1026603e8009123102461e780330a160e8403b407d80ba017c0358c610a3a00240338dc90c9a17dc4ab406b98c20d542e2806a80cf17dc4ae405f88ae00242fb895d12be139402f40618b8a15d412e8fe1087e018401c840e80c309742ba86670b8a07547f0837104f5017e61d87910ed6156c0fc8c3b0f1e1a646fc83471a9218aa010c02105661434731405d806e01162fb89548087086c6a14035890615dc22082e501a20d0a00ad07b0bee017a004cbb1006e377c00481870b96375c506891100c2320c09c823d002a093466d8e4701d500566eb85cb1bbe00d404c835d058e047c022868d0642154c25a8042801300540048f4b082a08f2004cbb100ba30c400a8009047a16340b48067076e0d44001406782d2055a030c4f11bbd01760048169039d00266ef8c31002a00dc0f08285051e00241b28355076e0d44278805d03fa403c00140098012005202ec6a30d6e17943708a7711d60a8c537400998620a141af863100120c846b881490005014e0e3826f0abd011606f826f04fa2b6200acddf00fa3d2c00a835518c2183425a8060802b2ec400a4043820a0de431b401580fa30c4317803700fa10546ef801509e2320c09c8f4b0122244401ac1df0089005632e807d082a3d2c6ef8c31006e0f2c2788139190601741af835d002a12240fe8acd013a14440a3800d042618b41d28043156a016c42f401580fa105401b8ddf09e2320c02e835300e60d7c09c865d1e9630c4091844b0c5a00543218647095e0c9c49c8d430bd200741f18089156a230c45988b911421a2c45b401580fa105401b8ddf09e2320c02e835d0cba0f2c77d835f0272177c7a58acd013a13546cf831500ce0e0401a8053002a0e9405d80439ba604f402140bb874a016c07380ba80bb377c27881390bbe10547a58c310c5e377c32e803706ca18c46d98e4700ba018406b84af00b613b454588fa80fb01f40ae8bb102d30d5432e82830c2e0524030415d9762377c03e8c6103c20d5432e80370506185c6e78245081212ac25a82f5084603dc07e84ed0d6e26a436088c080fb2ec403e861c822313ec2fb85eb11fd038e1cc83a1068501f603e8ddf0cba038c2bb811102ae0d440de80030d5e1bec396415786ca16f46c241119bbe1974318835f00c2000c35784af045101f65d8807d0c3900ee01d8c8880fb0784335807d041503ae075836c80fb0f3c0ca81111bbe13c409c83cf03c219741a8835f06ba01f40ab88a318b1055e3518ab50d3e0da47748e190562106a03ec35d06a2377c0ad831506323e9c14a806706d201f470c41119bbe13c409c81e1006e320c2ef826b051204443188db306c6094450680dd067603f414a86fb1516264446a886f12e20a8c4cc40a59b663c5c73b404b8a0e40da01bc0a5176200dc00c81570b0e012c12080c11c5603340148c3102ba375c131862f00b5057601b858700320304618804b0bae055c1208e2b0cb216ac02d4157806e012c3ec4037984a00da071c5d7186100de5d8803680c31974030832081af00141314037806e1d1a04cc65d0c6236cc71e836106d6141c19283211bae094a048cfa501150176784833b003a098c01c404597c209fc54f403b9e12038407b801f080a0b0a01bc03b186218bc01b403986a605741904037806e373c09c803b1bae0f2c0258587047a377c32e903506ca0d4402e8039091207f4276809d201e051c02d800d088e374c66d8ca7027a055a01cc05d006e40d401d836500e603246e781391bae30c41e586010096161c11e81230a9618b401c805b049a374c66d8089027a00746de8156807304e40258587047a0264827801d006202241d58ab5008a00e413f8090807300e4382889e81230f4443b405d806e0d941a890351b9e04e401d86011bae177c0258587047a377c32e809100ba12240fe84ed201e051c006844710aa2ad46e9813d038e038a02ec03b1bae30c43008037012240d41b280730192373c09c83cb0bbe012c2c3823d1bbe135c34d81230a963bec06b862d00ba09346e98089038e00746de80e280bb012c300869b206a03242a580d70b0e08f4084805d070a039c20b83cf014e35042f083430e4d035e09c858720be3904022890d03f6147c3768bda8123373c09c8ddf09ae19740258099209e027400e84ab0912022434d8ab5008a217442d839100b900de01d8dd7079600dc71e836104a100de6ef804b1c8e161c11e803700b600ec6ef8dd7079618c46d980d7006e) (ReplayFast.packedGroup 6 0x24ca05ac099005d02961828124813b037423283290ad102666128008812f0b2c31780939f6e0d92048c4ef002101ae0048067191a01ac17b80b5014a173c380842b1ea213240798fa51c7601ee23282f080d730943208061191a187401ccc8d0cd215dc26682ef0dea0f3c04881710072142c1818ebd016e08b420782951b6a104405f826880cf00dc0048c251435012e04f80011cda06bc7a3829a806b21cc4578139049e02b418d8850805f019c516400980d600d400480370cd2012c4ef89dd00f621dc08f89e7012e035c0178c3b0f121d7c46e894b13b2130c4e685f10f0a00fc05c89da80f70ccc483406b80d600d44ee406b812601ac088807a80d7012c01a807b0012024c331835518c2109c0358773048a336428e8283081e15dc26686170dfe0d9439180f703f2191c18184ed05ba024481f801f00c60cf425b850308f2005432682cf12f5024e03d8093012f00d403ec9e30bee252a03dc035006e277a025c0350012279201ac0350096017e01f85f112a5012e02f807d006a012c5098037141a0024371815101ae00bc0aa8577099a17fc1e5828d141e01ec326813d0cda05a43c48c370e9e191c0d28fbb008615ec1c28a028097012c04b81110125025e01a80ba809700d402f8a12806b012c01a807d012e18040a8815a812f00d41aa8097009601f402f80e709c1025e025803500fa017c01b844502a22862025c04b006a01f402f835518c2109c03581110a3a3364207836503f239fc510404b806a017c01b835518c2109c122877319b2103c1b2863103fe28643008189134d00d601a8163006a025c03e804b1e4e00dc50e80d7001205542728577099a17fc14683cb00f604f40b48c3708f6191c0d28fbb008615ec1c28a251bce1e243a782a6806b00d452f807d012e00d42728669009610c404c815b02aa192c0ae8511013a07941b78c671f420e8428e828d0b32011c21b8478813b30ec3c38d69007e17c46428950813319a403e809901060274082815a813301f4247815a806b026426685770096002404b807d09ca00d414685ff07960434041812d00f604f2096cccf0b22140c03a83da821b19a405c8c3b0f0e35a41e58157186e191c64284e90d660d1c6fc40b9891202e201ac5770cd2120401a863b18ea0b740828df71b1e2bd432f4099806e1b5404b803700fa02644fc84e518761e243af8669006e273c4708785140a12246fc834703e1012e02f8a2f1aca017c03e809709c2012c086803714321c942ba81550cd2123c09685ab034a3e7c05c83470995043601b805f00fa025c50c84e10012176c0aa86690a221c9408681490b2504b61d98de1036205243c140b58b9e02d479a40df8b9e3dac7aa84bc814b173c7b583b5099a34a41e081b0812f025c05280938e02173c04980b5847204b2052c05f145e025c334807d09ca002405a8489014a020c11c89890aee0dbc1fd82dc814b12243258061192a02940f283c7089a30dc207819a816b1c9403e84e518761e1c6b4809700c2037c0aa86a9016a05141e7819281bf01f42728c3b0f0e35a406f8145990a266a06fc05f00fa30ec3c8876b0f121d7c3a780df050d025e33481b505ee025c2e4825d0e7e06740ee8428812f05f401b81b500fa00240a28097135a17f4532409789ca30ec3c4879107aa269c38486d10ebe1dac1e58785012e122461b851d0d7227b20a2c17d006e06d450e82f700fa1394004864b028a122464a81e5078e30dc0cdc51d0eb5051661d87910ed61e1c6b482f7006e051481b8c850a4226641a385f106ca1cf453a417d806e06d417b866900fa13941cb80c30f0e1e446b4876b143a05f43a281cd028905f601b8a1d01861e443b587871ad2120417b866902fa066c0a282db192a07f417483c708d211720a2c1bd11c2051450241bd916e22fc3979065055106d602f80371431064e35781950c863f9423486ea82c71de44af415b8ef20c5a0a3c7831bc101f6004807d142904b612e81dd06863fcc28540938b9e19a417b87011ea210d40498f3f091615e416982dd05b1024e11c86690a160d0c266815b1f6e0c9203ec07d001200dc50d84890cd225742fe89f301721de203dc669091205540a383030a220f2c16e8d43089a0fec7cf836f06be01cc03d82d680fb01f402f8009012628b4505895d0cc609ac0a88601110e275437488e7055e00fc7d6806f035617bc564824d13e5047e1aa80e79f3e37c43598d430c8a16ac253409380fa09ac00480e7023e25745058a310a3e04b44ff8dd913e6002450589ff08fa22d4518851f11ce0c244ea878503560a8c3b08093110e0cdc3a8815502d207b43878bbb18421b0c0b1412d91ce28c4505851f020a221c27381fb1bd627543b781ab0db6072c7ba809f024e2bd44f9402f89ae12dc09681551e6a096c0178599051a067a09ec5770bfe04f40c98f3d00ee03947d44193827a0f2c79e8f8682d3055c0aecf6902923cd20abce7103d640d401c862f03ad05261d080e30b2211fc11d413d9bee34a402183fd08660324039411f806e002450d40e78012017c516407d80be002401b811f1436246451681111462239c09e86690b9e3dac7f38feb051601f411f836f0686221c26b815b0aea0df40fd845d0dbe288c28e834701cd02e62bb80b8827f173c7b58f550d6904f62e78f6b091219a417b87010c6a)))) (q (q (q (ReplayFast.packedGroup 6 0x2ac05a8001138e0c040058a09014e27f405b87610e360a7205bc1ab11c9029633582ac80ff28bc053800b141201fc5098581001901fe05389fd0016282451789d30002271c1a480a511ca121412a400d8c960124336400b8e1a02d409580b507ee02ac2bb800d100e002c1d0839909120dbc36b8e8f0cca1924114807e816b08d401f40ad8002168a053c725014e02ae0328a18814f123c052c0010a8900c601881d30406220204eceab170500c600088870a1e146c17b88810b9e3d547a8846b1c5e00c43038889000219e43d7866b0a1e146c17b88811ea21c0406f85cf086a119c23582371f3638ec57c82e1006203742d385b9091a0564350403180021554287401f8062007c121409b82862bc204cc03f0be2257204bc31d05d90256000851b1ea5023e169850b0681021e1f88ef480ff048418340778aee0fdc24486d280e70bec085406b8f3e376a007c653001d016e20782b6805b2464563895c801f003c1a48e92805700ac0648f3f07f900ae015802d0b9e026c6fb840300e60ff2016cfc300ee01ac01585cd196a03241a585cf1932126c06c808300fe1704091801d005a3cf4043815f026a246402d8363156a09c442840879ae603941d78713093e1cdc2b489f31462285465285fd011d01fe03f8fc300ee32d424d80db01b22e4a03fc5cf1bee0d9c7b683fc8057026c78e802b08060ff4064807381b201ca015c02b0c6a3c7403f85ff1e6d01fe03f8c8b0f0501fe04a8f65125a02ac043807f0056026c21d8c8b0b2633946c6836305e60bdc09781b7012e1cac09a409783322ad442a887706421864188888d0a9e22442288a96812b322c2ca4087812a021c73e8782812b3c7432185771f06145202ec05d0ab228e426e8a3a811f05044b540878a8210e404d82f280ff00ac04d86350876322c2c98cb516ba14c4179402b80f615dc0d8802b08da2d8c302828107a501b610f817a805701ec0d883b300b20dcc2178cb500da15dc04d8b63090639f403f802b04360dbc33282228057000403d81b1085e15dc65a8b6300da39f47c5802b005a06e2015c06b00f615dc0d883b3085e32d45b1848300da39f403f865b0cca0dcc238810702023934015809b07820cfc29481150236135c2b58b83156a218c43088590eea215a03fc649044204841e0407b9e6626744d7406d813601b403d8605065501ee217845a80db10bc0d88cb50a623e2a035c60108763f62033c67502ce03a2032c0010a3501861c582e71ae101762ac889880931e1c6b48c84806f096c2cc402b818e1a52013c02d0036090a000c06100ba00ac013800116d2000402e906b0fd100ae03080270002033c06680cb018231f40aa8bb100923e7c0d2835500ca0eb401540278002033c06680370cce0974013820d00ce41ac2e28c3d0762323427b82d11bd23e7c31190450d7a0bfc1a382f71ed23d440368095070a110c1ef87390e3200fc3f78fd50fbd009e01b825d0b96199c00080cf0196009c033906b0b8a30f41d881551f3e35bc1a38355157e0f1417b8f691ea206a41c28443027e3e4426b880b1bf220ac41c83dd1069019e01b8001005201fc42140378e862ec400080cf019a00dc835815500ce0d54630884b0c423f947f8851d0b9e0bdc7a8859306ca35fc0fc8da909ae202c3fc84790c9a1f92033d06b019e033431340378002026c014803702aa019c1aa87e31fca021c4204067800200dc5d88845107620fc032883109b6379c3c4875f108e20ec40c8027003200a43f387d50d6a1e1441b406581960ae2030c00100ba01840c380670cce000402e906b019e0334060825d0b8a30f47cd82f70c460d540778c6080c30004030806500cf1f6440583330f5d00ae0158027003200a46698c3680cb000406780cd00ba41ac20a862080c3000402e906b019e0334313800100ba41ac06780cd019603041aa8c610c420bdc7a883650ac2084202ec0370ffa000201dc6f1151e0f2400ac1c518b607145b68bc4801313f426982310a7900060008009002a012201ccf4d058a0e0c00d801f0742414463680971b4900560008065001100060048c8d0002005418b80390bfa134201cc0370002005422280390012024409c815b0bfe081c0474039802a000418b85f709c100560048001002a0bdc21580390e8a00ec2e78f5108ee11b403d403b806e1b5201cc009002a0bdc2158001006e119c1238f510b922874394813301b60d441f5803b06c90056392801500123f1c09784610dc9005603384930002002402e80610072169424980c30f121d3c00a852e80bb00dc02e8a1880cf0024033871d00c200e44c94067801200dc38e89f880c70fdc6f0400180123234004806b00920004033806b0012018c05a8f351ed217046fb8059074e091c2ba83a10732038c1de82f906ba097c7ce40638aea2fcc0ed848100c60ef2000c06b0012012400040358152006c0288340800300240358067030a04e405a80b9011e19a404c86e5013a04e4127895d011600d455a812f015a000405b89e500de1f04473409d88da3e9413485690aee0b7479f903e811f19a423386bd1e9a09a437285370a6612d40dd82f30a22029412683650c920d4404e8fb706060424053808e817300240c281390132093c4ae8067017203840008f5d13e502e61078467040e0b0c3728f3f0876101205bc8cb013e) (ReplayFast.packedGroup 6 0x173c3634021905a0082032c82d0921017e0058a2c8057017c487802b1426019450a80930ba217cc506409380ca312c50a405f80ca28540008093137d00ae0328a150056174c050402b80be019450a80a30c0a0ecc0d8809f1862187c0508d2905ee1b1c14c81010056104414840a3941a17ec4a9409f80ca28542e58001013e26fa050c001137e019450a809f921e024e1968bb110fd019603280d114250196032809300be15dc7b8808680cb0194506409392a61de44a980930bfa27aa049c38512a619ac1ce88b5012601dc50187550f22379c2ff8a0e812717dc509408780021cd2042cbc306b501fe78c8e1480c31e0c030405d8d7e020a025c66b0b8a010a01cc66b008500c605980310095006600c817480573ba471d859a803316440204007800e18b400c4007800e0102014cfd10b29001e003805d09ee159a00cc00700ba15a2003c00700323d442368849065201741b2401985ee001e00c802b00ba14cc29a8007095a024a003c6651ed215d479a85c1007200a45f98feb000d00a602c8df7074d006601c80ab003200a411d8083101500e602e8f4d007201fc317868706c901fe02e846700723fec29d8f4d16e600ac0c740398056017403f8f35007201fc02e84671e9a00ac15e8f35083610e42678b7305e63e94292407f80ba3d342338b73005601fc20d84a9057a10e42c884cf05e6091a03fc46700563a1c051863480bb01fc2e7820d00ba010a03fc20d008101762e6805d0ac619da02ec5cd00560174839816d0ac901762e685010081010e02e807e805741ac10380430aee00ac0428e8701f216641d080a8810b00ac7a6860520d6021c042853701b9021617d804380563d34233856d0c0a41ac3018f51008613dc29b824d07e9010e01585770086119c2cc84131e9a18142b685e904d212cc27640438056091c2338f511e9a15b42c884a900a23eac11d402b800215dc04285930c5a15dc0428f710b3200ac1b38200805715dc30280851ee2166401580d91a5237dc1fe402b8aee02142cc85ff1ee2010c300835b005634a2042c5ff0aee41ac04f85950c5a181404284c9029a13bc140853307d215b2042c0850936027c79e8122810b15dc04f859501423f1c6e28085037218bc0f78364813f17fc30085770b2202d429580a10912027a05ac6051ae2126a055c5cd0cdd028e23385910b82107c0288382809f058402780b680bb058405b404f82c2279422a8a1b0002272402e8a310ca627541a4802f0b9e0bdc7a8804f0156110c27385850f9a19f2047c95d0bfa27ca02ec05d00cf115450d405d80ba173c017405d805e202c00086070aaa015c07e810a80af0bdc1b2863506b204041bb404f802e0104625887f0662285200bc041002e00044df40179896005a026c0010816247a00bc017006a00f600089c8806b000428d8f62802f312c02780350082000405b801705ee18d47d18101086a155422d86071bf9005e01a804f016a0104000846f00fa139c02e8017007a01340338c0d011e015c762817f018a38bc597406782f205dc597826d1971013605b80410a0604dc616804d00023f2c055801503ce0842026c0011f96010406380c505ea057c055811d002a3aa42d6856a807b010400081b1007a013434f83d909720c8a026c04d1aa62e8c2068d5e809b010400084b9064636dc1898794807b3cc41878503095e12ec36485be802f01f4020846f006a02d400b869f007a06c402680671e6236dc187404d83621a7c020846f006a36b43ca80c92092028a01ec04d1c5e03f401e81370172309c0b38bd6817305ac0bb8bb2807b31240b58cb8802f01042378035016a00f40938017026e2acc047401780fa0104237803503620c8c7988f07002d02d600089b8811f000465c8c0d1c3a36b4624816f0bc50176228869c809f00d462580b7008201745f3808f003600d403e84e705a6000405581fb016a02e418f8fed073a121c089863d0aee062c26a804f0a3a14fc6f587710f16030c4e440b9806a02ac02080010272029c2818bd90c620d8c773856a816b151c09c80a70a06304202ec035008200040e980ab016e0bdc7aa863508d638bc2aa85470272017405386bb182100d601a8191006a000444c80b50a36225444985771fda22342fe8866816b00042f88866806b010400080b51126312c03f8503111e224444584d901720bdc31a88670f6634e42fe82c1111a2e9c23580348173225c2fb8866816b312c000851b1131027e28985930f06104483686b11d390106020809f006202ce44285f710c9027e020804b90ca17f443c4041800219bc05580410662012c09c80a7013e02d43a2409f80020104198809f137a19bc05b86cf016609942a2409f8cde02ac02083310002012c4dd86dd136a251c05b81ab0276027c4dc86cf0bee1512025c0410cde000419889b501562fcc0a6854d09de0a0414f89bd1d8a06ac0b940418cde02ac00089c913aa012c5f9854d0ec605d40938a0b146206ac73c83b90081012e337895d016e02ac12781390172012c4f940b98cde1b3c01740b78002143c7e780010a1e246205ac94713723d1c18d40ab81560cc447340ab8002236a053c129137501fe000850f110d002e0058a09014e27f4055875111ca01fc44284e3093101fe05a8bc300fd02d6055878b00fe02d43078a21014e16046f340ab93a6)) (q (ReplayFast.packedGroup 6 0x17dc005401d89ca27da009c3a90e89004608b814e801b0034009832d003a0cbc017400d8022004c1968031001a09ac0168bb10bb100b66eb85ff00260cbc00682ba8023004c006832f0022375c50d85ff0e8d004613580011d56004c1968031001a0cbc135823d176200b47ad8a22801b004c196803100221734009832f001a257404c85fd00ee27ca008c00d04d600f427f87bd002100f60068013065e257413585fd13e6018c3bc4013806e09ac0218013000209ac01e8095128e17c42fe803f00ee1cc2023c601007d00de00b801d976200c2008cdd70b9a19c431f863d1df2164c0148df706ce08ec74d83a700f214641f7899d1d390036006875700260cbc473800d0eae004c1978047003a0044033401d808e00343ab8013065e09ac00e80a703921a9200ec013001a1d5c1978067001a1d5c00988b500560cbc1358001003a00dc034809718d209cc13b826f18ee2b4c6c68c62806f06fc01b80711daa092a00ec32f011209ac1c2801d0e9a1c5c04f8023068e27540349052808f004c197800d0eae023a009c00d0eae00f4009800d04d61d5c054808b016a00040f9806b008e01fc0088733128d011e13580a30cda1e443b580010fda02242e089c300a6020c3988ea708a218b402340538f121d3c3c3826b01460224000848f137611f470a838500a5011e13585571a16147c13980a100e634da009c00d04d61d5c054808b016a000403e80ab03e602b422b801309020044075846f1ac21644250401384d600343ab80a9011601f405580ad08ae00040f98089016a01fc4dd847d0176004c02383850b22125c3a9873b07c209fc13e827719ae141466140478eae09ac2a486f7008e0b7c31940478002040a009c75704d6176c03e80bf0a92011c597801304ee16bc68540bf870a164424b8ce704321d4a05dc07d000211bc04183ed0e6102ae00680aa816b09ac04a80ab8eae00f2054c26b001a1d5c05380950079029e1068757000e01f47a285370a66029c2cf81a10afe131405480ab08e6123c68a8a730a9102ae1068001018e041c04283648153154468a8012814f001c3ab8e83020237d424a8548801b2ec427b800d00d5027e0548a3080d700044db832f13c9003626b806b005613cc04f808904d60004053832f137611f400680a30b8219b44e187890f0e1d3c70a8385071a1cc4029c0530c02012405040539ad2000419787ed011209ac01f85710d220bfc0298c850141014e029866106b20d5c30584631e2a105a006c5db0172135c307800d0141029e26b806b00560224135803d014e176c02f8457015628c430780b88157194c28f8d04814f022427989ff08fa00f4035802b013e17045118249014e28c447380a981ea2752053c03d0caa18044ea803f060202aa04fc26b012a286c2f680a9007d01ae135806b012a2ec4033406b811213e427984f709ae01fc04f82d313fe202c01e8001142a2794053895d016a0e8403585ff0ef101ae1c2826b007a135c0008a231d56092405d8bcd0b1e3a6c7d38ceb061a01ac51886011f7d02ee1358bef1de2304a05ac26b1ed2166c2c98a231d4e06541b386430c7a09240c681d90175029e50a805f014e0e140d88264814f115c00e87530e761a641f0827f0c55027e13589f30bde00fc2bb814680ff09ac043832f000226dc4dd808904d601fc28f80a100a60d6404f89b511b606ec0d58c6b04e609dc1378c7915aa3634632407f82c2000403f805f014619b423c87890f221d3c3af876b1c2a2eec7bf85570726070408781d108b2384a051c0010c96157430380a080ff115c6e485570aba1dbc2ba874f00fd027e0cb8dfb183e03b42cb408b8002021c51d408981120cb40188089065e2ec45054089800226f203ac6870ddd01be3328c3c808b150c83140238046014c022802e80a7014c02280ad0bee23b2029c001065e251c02285f701590116011804310920114085404f808a06b41bb404d9196240c4f983e5007e0a84490404585f61c82011c017006213e46c8401d93fe3854505401b8062005e00b8331009e0074818801a803b006c00b8331009e028c00e875d143100762f980448037006c476801d004617ec4884023802e0cc40e9804e803b006c2fb8916802f058400b801b0002241401189c3003a26da011c1610b96171401a804e803b00740158c250002006c4828161002e013c01a85cf128e17dc02f401d8002236c00d890502c2005c273801d009e00d432685cf0cda017c3c8876b01690076000801b120a058400b85d30ba2271c2f989c0803700040b0826b065a008c6e98e57011201d40458e6f003a006c06380c504c206e402988da804709ac196816100861d5c00088db017e008c04f806f09e213d4053802b03f62a72011c32d009a02fc0b0832d00861d5c000806f09ea36cc01584f1014e008c78b89c708ae2ab2011c16100020cb40218757002e13d431885c704ce0584021875709ea01bc05f8001065a1fb40b0801700861d5c3188db309e2029c550826f04e62a7c552823d06d61734015832d00023c5c01189c6817f0584021875709e204e205dccf719f901a603489d48173099402f40b78c2a19841ca8617081102d62738764814f21d405388da8167251c4a4834912bd02ae2b8834e815317742ff85d88147196c15240978206025a050c0011235027e000840a8127) (ReplayFast.packedGroup 5 0x183c37983cf0c0241ac335848d0782142c1c3401180460f3c012860f20d615dc330866b0c920c1c036836702320654383837f016e40b4281820901020042011c661004a007c0418001004615dc37980d30d02360c324903f00da3512011c0230cc2009c29c8c15086a11d2013c0250046001c224802706b20d5c0128023000202140258040804f06cc011c023003e0094041878d0cc215dc379851700021a02011c9890046198400088490c0e00942e78063004d008e01280831e8e198400f86e9159e37dc0228153009e181c02685910c16042c1e3800d00462314483835f007604040e1404f803e0094041878d1bee145c4c44045803e0094041878d1bee145c0218988806b0a3c1b24025804a2f0c01a402780ae1552012c025012a0bdc01640258002146c06a87490002146c5068025004e18d401640278002011428d85730cda1e443b5801f01aa110c2ad81f9004e0d92022c60f0c0e3aea012c025008a172404a4045804a183c75d40258cd617542ec8035004a000400f80d505ee146c2b98849009e009e1a389c1140a238401589cf09ca0c040d58bce804b0bdc10680751035007e29f8055003e19843448359004a1d1401381b91a79007e4248055008a1d1400f802700b23cdc83a40598372031406c839507fe18fc28c40458f6e0114303812f0cc23162022c0450c360d12022c05509121454022835903020fbc3108059004e06e202cc35900aa1454223835d0b4216cc14b8094808b02f434486210c7e011202ac1e30aea085a029c66b017101462e78068809b014403384bf00a6010c3008661055e212408580c7018a0bec31a849d00f603ec058816500b22bc404187bd0099014603386070002001c2cd8593159e0d9c6fb86430c7a0eec305805500a201ac1bb8069078e0c8c23586cd1c9a06e40e1809d118901ae062810a80d30034483406780d2164c31e806680d337d431a860b01fe100401140678b36164c3218ac480a70c743038d42808719840218053073a0e8c30084810002182c0c88a79055e07d4424860702160bec31a81010aaa02bc533809b01060132031c2c90c6a18341bd4043890218040318053073a3ddc2e785cd074602bc2c585c10d260174157804280c7014c2c585cf073a0e6c30080671e6e018c2db4067873a0e6c2d884410c16048453c80f080a73da40f18f690c02183477b860b00ce3f6c00084811092042c06282fb00d2369c029859b0c6a0884080806a80a73c1c24086010c163f6c2e785cd00a6015602a8a6680d71554791406988c63732033c63d0d063dc401140638d0a008a029c08300870034026403d871e020a016c75d12aa))) (q (q (ReplayFast.packedGroup 4 0x9c48981831bf20c2c2f888ee804f006c2ba8f350b823da401484bf1bee0d9c019821b0aea0f9c0a58665079a01bc0a984c1033d008e011801d802600740f94023800a0284325866d0f0e35a40068023010e012401284890db21c7c398402380260076011801a802700b428d800f003a135c27584e509be00c401589f90392004c0ba401d8a3627040028a1d003a37e2001cd710005009600080250bee2542012c0371412282c28d8a0512a2009c2f8803f004a007e2e7801e804f254401385fd13d1009e247801a804b0034486402389ee029a00ec349139d003e00b8031176200744f28001000a26dc4f3894b007e003c4e6401d883200044a5801d00a201f200ec9e500fa00744db801f065e241a00fc5770b2a08dc0988092803b15dc0288fed0bfa275a00ac2390079004626f801c800b0044002800d0ef500460128023000a2124029809308d6042a002c001004a18042bb8011002e198402e83bf0c1e0294018906b016e031430b8615040a016c0408223033200140d140118c1e1574012906b0022007c330802700460dfc2bb83bf043a183c30082370de61ba42ef866b001a00e404380ad040a176c48381f30b26115c5b58411082634845d280150119009e01280110aee183c3008023046e19ac2ed8fec802300942bb80230022) (ReplayFast.packedGroup 3 0x156c0fc8365068e37e42f8895e8007014c009800d20d615dc00e800b01060024002801b041a00542e2803505c6000a00ac57700c1002611b801500120062005c01d00260244002800b0cd6009c02f400b803a002c335800f09be017c2fb894e8017002c00b8031000a17dc0d3851d01661e6200ec00f0016008c327802b09ca19b43c38d690e4a00146e480270a3e0072013c5f712bd008e005800d0026003c01184d709ca004401085f51465008e37e80050016008c2fb896c804730ec3c38d690bee259c024801da0660092006c849001a008c01f801d0bd6245a00ec03f003a0014050864b0cda1e3c3b4800d0026)) (q (ReplayFast.packedGroup 2 0x286a009c003005d004600189f2801f000c4ea400d80062722005c00314610026001895c800b239c001c0010026003c0068003000e001426b801100420022002c00d0026000c2e7801b000a0194004c043000e173c2914005801a004c0018005003e00fa002c0070126110c002802b1d7e0bdc33687910ed6) (q (ReplayFast.packedGroup 1 0x2c0008004800f005401f4001804a003402f800f001217ec0018007000200aa006c6290025000607a80010019005e01b8047002b17c400440038006) (ReplayFast.packedGroup 0 0x370026001c00485fb0bfa000c0088077002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29038 : (runProg 6 (evenMask 217) (s29038,get4 s29038 0) p29038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h26 h28 h46 h52 h54 h64 h94 h96 h100 h107 h119
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u118 := (R u54 Z2772 54)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s29038 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4298 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z782 u32 32),(R (R Z5381 u26 26) u90 90),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1921,Z7147,Z1921,Z1921⟩,(R u119 Z2853 119)⟩,⟨⟨Z184,(R (R Z4793 u26 26) u90 90),Z184,Z184⟩,⟨Z997,Z5860,Z997,Z997⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7368 u52 52),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u119 Z3254 119)⟩,⟨⟨(R u71 Z367 71),(R Z5070 u86 86),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),(R Z6816 u52 52),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2287,(R Z7616 u52 52),Z2287,Z2287⟩,Z3522⟩,⟨⟨Z564,(R (R Z5256 u86 86) u100 100),Z564,Z564⟩,⟨(R u65 Z1704 65),Z6951,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2548 121),Z3833⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4484 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R (R Z5409 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1977,Z7185,Z1977,Z1977⟩,(R u119 Z2874 119)⟩,⟨⟨Z268,(R Z4843 u100 100),Z268,Z268⟩,⟨Z1032,Z6735,Z1032,Z1032⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7442 u52 52),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3355⟩,⟨⟨(R u65 Z430 65),(R Z5113 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1388 u92 92),Z6863,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2415,(R Z7680 u52 52),Z2415,Z2415⟩,Z3609⟩,⟨⟨(R Z597 u92 92),(R Z5292 u86 86),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1757,(R Z7025 u52 52),Z1757,Z1757⟩,(R u119 Z2640 119),Z3885⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4680,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z914 u90 90),(R Z5574 u93 93),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u119 (R u71 Z2023 71) 119),Z7266,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z318 71),Z4891,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u54 Z1092 54),(R Z6762 u52 52),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u107 Z2230 107),Z7496,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3415⟩,⟨⟨Z493,Z5177,Z493,Z493⟩,⟨(R (R Z1469 u30 30) u61 61),Z6890,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2440 107),Z7783,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3665⟩,⟨⟨Z653,(R (R Z5321 u26 26) u90 90),Z653,Z653⟩,⟨(R Z1791 u43 43),Z7061,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2693,Z4026⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4766,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z964,Z5740,Z964,Z964⟩,⟨Z2058,Z7314,Z2058,Z2058⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4946 u26 26) u78 78) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z6794,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2257,Z7546,Z2257,Z2257⟩,Z3469⟩,⟨⟨Z546,(R Z5211 u86 86),Z546,Z546⟩,⟨(R u96 Z1640 96),Z6919,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2489,(R Z7844 u52 52),Z2489,Z2489⟩,Z3737⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5359 u26 26) u90 90) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1844 u52 52),Z7084,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u119 Z2757 119),(R (R Z4208 u86 86) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4306 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 Z801 96),(R (R Z5394 u26 26) u90 90),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1925,Z7155,Z1925,Z1925⟩,(R u119 Z2858 119)⟩,⟨⟨(R Z191 u100 100),(R (R Z4798 u26 26) u90 90),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1003,Z6716,Z1003,Z1003⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7384,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z386,(R (R Z5077 u26 26) u90 90),Z386,Z386⟩,⟨Z1341,Z6832,Z1341,Z1341⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7621 u52 52),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3547⟩,⟨⟨Z574,(R Z5264 u86 86),Z574,Z574⟩,⟨Z1717,Z6965,Z1717,Z1717⟩,(R (R Z2584 u52 52) u58 58),Z3859⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4510 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R (R Z5413 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1990 7),Z7203,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2878⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4849,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1049,Z6741,Z1049,Z1049⟩,⟨(R (R Z2188 u110 110) u122 122),Z7458,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3373⟩,⟨⟨Z453,(R Z5131 u100 100),Z453,Z453⟩,⟨(R Z1392 u92 92),Z6869,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2427 u43 43),Z7707,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3620⟩,⟨⟨Z605,(R Z5300 u86 86),Z605,Z605⟩,⟨(R Z1761 u100 100),Z7038,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u119 Z2645 119),Z3980⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4696,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z926,(R Z5665 u100 100),Z926,Z926⟩,⟨Z2033,Z7283,Z2033,Z2033⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z322 71),(R Z4917 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),Z6767,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2235 107),Z7504,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3427⟩,⟨⟨(R Z517 u43 43),(R (R (R (R Z5194 u26 26) u86 86) u90 90) u93 93),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1566,Z6895,Z1566,Z1566⟩,⟨(R u107 Z2446 107),Z7788,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3691⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5325 u26 26) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1819,Z7068,Z1819,Z1819⟩,Z2699,Z4042⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4772 u86 86) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,Z5748,Z969,Z969⟩,⟨Z2071,Z7328,Z2071,Z2071⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u7 Z339 7),(R Z5006 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1204 u32 32),Z6800,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2261,Z7572,Z2261,Z2261⟩,Z3473⟩,⟨⟨Z551,(R Z5219 u86 86),Z551,Z551⟩,⟨(R u1 Z1663 1),Z6925,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2504 u110 110) u128 128),Z3756⟩,⟨⟨(R u71 Z739 71),(R (R Z5365 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1894,Z7090,Z1894,Z1894⟩,(R (R Z2770 u118 118) u125 125),(R Z4244 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4330,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z806 u78 78),(R (R Z5399 u26 26) u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1951,(R Z7168 u52 52),Z1951,Z1951⟩,(R u119 Z2863 119)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4806,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1012,Z6722,Z1012,Z1012⟩,⟨(R u121 Z2128 121),Z7398,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3321⟩,⟨⟨(R u1 Z398 1),(R (R Z5082 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,(R Z6837 u52 52),Z1358,Z1358⟩,⟨Z2336,Z7639,Z2336,Z2336⟩,Z3583⟩,⟨⟨Z581,(R Z5271 u86 86),Z581,Z581⟩,⟨Z1726,Z6987,Z1726,Z1726⟩,Z2602,Z3863⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4568,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z885 u26 26),(R (R Z5417 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u71 Z2010 71),Z7222,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u119 Z2914 119)⟩,⟨⟨(R u7 Z302 7),Z4861,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1074 u86 86) u93 93),Z6745,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u107 Z2220 107),Z7474,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3382⟩,⟨⟨Z470,Z5145,Z470,Z470⟩,⟨(R u28 Z1404 28),(R Z6876 u52 52),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2431,Z7719,Z2431,Z2431⟩,Z3645⟩,⟨⟨Z620,(R Z5308 u86 86),Z620,Z620⟩,⟨Z1765,Z7047,Z1765,Z1765⟩,(R u119 Z2651 119),Z3990⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4749 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z941,(R Z5696 u100 100),Z941,Z941⟩,⟨Z2041,Z7295,Z2041,Z2041⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z327 71),(R (R Z4922 u78 78) u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),Z6773,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2239 107),Z7514,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3443⟩,⟨⟨Z525,(R (R (R Z5200 u26 26) u86 86) u90 90),Z525,Z525⟩,⟨(R u96 Z1584 96),(R Z6899 u52 52),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2461,(R Z7801 u52 52),Z2461,Z2461⟩,Z3710⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5336 u26 26) u90 90) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1825,Z7074,Z1825,Z1825⟩,Z2707,(R (R (R Z4060 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨Z162,(R Z4781 u86 86),Z162,Z162⟩,⟨Z973,Z5777,Z973,Z973⟩,⟨(R Z2078 u100 100),Z7339,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨(R u7 Z343 7),(R (R Z5059 u86 86) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1215,(R Z6804 u52 52),Z1215,Z1215⟩,⟨(R u107 Z2271 107),Z7584,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3500⟩,⟨⟨Z555,(R (R Z5229 u86 86) u93 93),Z555,Z555⟩,⟨(R u65 Z1689 65),Z6933,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2518 57),Z3760⟩,⟨⟨(R u71 Z746 71),(R (R Z5370 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1900,Z7107,Z1900,Z1900⟩,(R u62 (R u54 Z2781 54) 62),(R (R (R Z4266 u26 26) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4400 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R (R Z5405 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1973 u118 118),Z7177,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u119 Z2868 119)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4811,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1021 u92 92),Z6731,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7421 u52 52),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3335⟩,⟨⟨(R u65 Z422 65),(R (R Z5086 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,Z6857,Z1384,Z1384⟩,⟨(R (R Z2346 u110 110) u125 125),Z7673,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3591⟩,⟨⟨(R Z593 u92 92),(R Z5286 u86 86),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1744,Z7016,Z1744,Z1744⟩,(R (R Z2611 u118 118) u122 122),Z3880⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4648,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z906,Z5471,Z906,Z906⟩,⟨(R u71 Z2018 71),Z7242,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z314 7),Z4883,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1082,Z6757,Z1082,Z1082⟩,⟨(R u107 Z2224 107),Z7479,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3388⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z5151,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R u28 Z1419 28) u32 32),Z6886,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2435,(R Z7728 u52 52),Z2435,Z2435⟩,Z3653⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5316 u26 26) u90 90),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1777,Z7055,Z1777,Z1777⟩,(R u119 Z2657 119),Z4010⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4754 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z948,Z5715,Z948,Z948⟩,⟨Z2048,Z7301,Z2048,Z2048⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z331 71),(R (R Z4935 u78 78) u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),Z6780,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2253,(R Z7520 u52 52),Z2253,Z2253⟩,Z3451⟩,⟨⟨(R u107 Z532 107),(R (R (R Z5204 u26 26) u86 86) u90 90),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u96 Z1589 96),Z6909,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7823,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3727⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5353 u26 26) u90 90) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1833,Z7078,Z1833,Z1833⟩,(R Z2716 u100 100),(R (R Z4128 u26 26) u90 90)⟩⟩,⟨⟨⟨Z166,(R (R Z4788 u26 26) u90 90),Z166,Z166⟩,⟨(R u28 Z981 28),Z5832,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z2082 u100 100),(R Z7351 u52 52),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3211⟩,⟨⟨(R u71 Z363 71),(R Z5065 u86 86),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1227,Z6812,Z1227,Z1227⟩,⟨(R u107 Z2278 107),Z7605,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3506⟩,⟨⟨(R u28 Z560 28),(R (R Z5251 u86 86) u100 100),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u65 Z1698 65),Z6939,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2541 121),Z3789⟩,⟨⟨Z758,(R (R Z5376 u26 26) u90 90),Z758,Z758⟩,⟨Z1911,Z7124,Z1911,Z1911⟩,(R u62 (R u54 Z2789 54) 62),(R (R Z4288 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4300 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z783 u32 32),(R (R Z5390 u26 26) u90 90),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1922,Z7148,Z1922,Z1922⟩,(R u119 Z2854 119)⟩,⟨⟨Z188,(R (R Z4795 u26 26) u90 90),Z188,Z188⟩,⟨Z999,Z5869,Z999,Z999⟩,⟨(R u121 Z2115 121),Z7377,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u119 Z3255 119)⟩,⟨⟨(R u71 Z368 71),(R Z5071 u86 86),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),Z6818,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2294 u100 100),Z7618,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3524⟩,⟨⟨(R u28 Z565 28),(R Z5258 u86 86),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1706,Z6953,Z1706,Z1706⟩,(R u121 Z2550 121),Z3839⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4487 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R (R Z5410 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1981 7),(R Z7186 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u119 Z2875 119)⟩,⟨⟨Z269,(R Z4845 u100 100),Z269,Z269⟩,⟨Z1044,Z6736,Z1044,Z1044⟩,⟨(R (R Z2185 u110 110) u122 122),Z7455,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3357⟩,⟨⟨(R u65 Z431 65),(R Z5114 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1389 u92 92),Z6864,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2423 u43 43),Z7699,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3610⟩,⟨⟨(R Z598 u92 92),(R Z5295 u86 86),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1758,Z7027,Z1758,Z1758⟩,Z2642,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4684,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5655 u100 100),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2030,Z7267,Z2030,Z2030⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z319 71),Z4893,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,Z6764,Z1129,Z1129⟩,⟨(R u107 Z2232 107),Z7497,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3422⟩,⟨⟨Z499,Z5187,Z499,Z499⟩,⟨(R (R Z1470 u30 30) u61 61),Z6892,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2441,Z7784,Z2441,Z2441⟩,Z3670⟩,⟨⟨Z654,(R (R Z5322 u26 26) u90 90),Z654,Z654⟩,⟨(R u107 Z1805 107),Z7062,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2694,Z4030⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4767,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z966,Z5741,Z966,Z966⟩,⟨Z2059,Z7316,Z2059,Z2059⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4948 u26 26) u78 78) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z6795,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2258,Z7552,Z2258,Z2258⟩,Z3470⟩,⟨⟨Z547,(R Z5212 u86 86),Z547,Z547⟩,⟨(R u96 (R u94 Z1646 94) 96),Z6920,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,Z2498,Z3739⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5360 u26 26) u90 90) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,Z7087,Z1871,Z1871⟩,(R u119 Z2758 119),(R Z4232 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4308 u26 26) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z802,(R (R Z5395 u26 26) u90 90),Z802,Z802⟩,⟨Z1928,Z7158,Z1928,Z1928⟩,(R u119 Z2859 119)⟩,⟨⟨(R Z192 u100 100),(R Z4801 u100 100),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1006,Z6717,Z1006,Z1006⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7385,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3317⟩,⟨⟨Z387,(R (R Z5078 u26 26) u90 90),Z387,Z387⟩,⟨(R u28 Z1346 28),Z6833,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7623,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3548⟩,⟨⟨Z576,(R Z5265 u86 86),Z576,Z576⟩,⟨Z1720,Z6976,Z1720,Z1720⟩,Z2589,Z3860⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4512 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R (R Z5414 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1992 7),Z7204,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z2903 u52 52) u55 55) u64 64)⟩,⟨⟨(R Z295 u78 78),Z4852,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1070 u86 86) u93 93),Z6742,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u107 Z2216 107),Z7462,(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3375⟩,⟨⟨(R Z461 u26 26),(R Z5132 u100 100),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1393,Z6870,Z1393,Z1393⟩,⟨(R u107 Z2428 107),Z7712,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3627⟩,⟨⟨Z609,(R Z5301 u86 86),Z609,Z609⟩,⟨(R Z1762 u100 100),Z7041,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u119 Z2646 119),(R Z3982 u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4712,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z935,(R Z5669 u100 100),Z935,Z935⟩,⟨Z2035,Z7284,Z2035,Z2035⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z324 71),(R Z4919 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),Z6768,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2236 107),Z7506,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3428⟩,⟨⟨(R Z518 u43 43),(R (R (R (R Z5196 u26 26) u86 86) u90 90) u100 100),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1574 u32 32),Z6896,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2451,Z7791,Z2451,Z2451⟩,Z3696⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5326 u26 26) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1820,Z7069,Z1820,Z1820⟩,Z2701,Z4046⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4773 u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z970,Z5750,Z970,Z970⟩,⟨Z2072,(R Z7330 u52 52),Z2072,Z2072⟩,Z3071⟩,⟨⟨(R u7 Z340 7),(R Z5044 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1205,Z6801,Z1205,Z1205⟩,⟨Z2262,(R Z7576 u52 52),Z2262,Z2262⟩,Z3489⟩,⟨⟨(R u28 Z552 28),(R Z5220 u86 86),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u1 Z1666 1),Z6926,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2505 u128 128),Z3757⟩,⟨⟨(R u71 Z740 71),(R (R Z5366 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1897,Z7091,Z1897,Z1897⟩,(R u62 (R u54 Z2774 54) 62),(R (R Z4254 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4346,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,(R (R Z5400 u26 26) u90 90),Z811,Z811⟩,⟨Z1957,Z7173,Z1957,Z1957⟩,(R u119 Z2864 119)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4807,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1015,Z6723,Z1015,Z1015⟩,⟨Z2136,Z7405,Z2136,Z2136⟩,Z3322⟩,⟨⟨(R u65 Z415 65),(R (R Z5083 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1378,Z6850,Z1378,Z1378⟩,⟨(R (R Z2342 u110 110) u125 125),Z7654,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3585⟩,⟨⟨Z583,(R Z5273 u86 86),Z583,Z583⟩,⟨Z1727,Z6988,Z1727,Z1727⟩,(R (R Z2607 u118 118) u122 122),Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4570,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z887,Z5457,Z887,Z887⟩,⟨(R u71 Z2012 71),(R Z7225 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2923⟩,⟨⟨(R u7 Z305 7),Z4862,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,Z6748,Z1077,Z1077⟩,⟨(R u107 Z2221 107),Z7475,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3384⟩,⟨⟨Z481,Z5146,Z481,Z481⟩,⟨(R u28 Z1414 28),(R Z6879 u52 52),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u107 Z2432 107),Z7720,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3647⟩,⟨⟨Z621,(R Z5310 u86 86),Z621,Z621⟩,⟨Z1766,Z7048,Z1766,Z1766⟩,(R u119 Z2652 119),Z3992⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4751 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z942,(R Z5705 u100 100),Z942,Z942⟩,⟨Z2042,Z7298,Z2042,Z2042⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z328 71),(R (R Z4926 u78 78) u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),Z6775,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2240 107),Z7516,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3445⟩,⟨⟨(R u107 Z526 107),(R (R (R Z5201 u26 26) u86 86) u90 90),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u96 Z1585 96),Z6903,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2463,Z7808,Z2463,Z2463⟩,Z3712⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5337 u26 26) u90 90) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1827,Z7075,Z1827,Z1827⟩,Z2710,(R (R Z4076 u78 78) u100 100)⟩⟩,⟨⟨⟨Z163,(R Z4782 u86 86),Z163,Z163⟩,⟨(R u28 Z975 28),Z5783,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z2079 u100 100),Z7346,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u7 Z344 7),(R (R Z5061 u86 86) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 Z1217 96),Z6807,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u107 Z2272 107),(R Z7586 u52 52),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3501⟩,⟨⟨(R u28 Z556 28),(R (R Z5232 u86 86) u93 93),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u65 Z1692 65),Z6934,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2521 57),Z3762⟩,⟨⟨(R u71 Z748 71),(R (R Z5371 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1902,Z7112,Z1902,Z1902⟩,(R u62 (R u54 Z2783 54) 62),(R (R Z4274 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4408 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R (R Z5406 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7181,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u119 Z2869 119)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4838 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1022 u92 92),Z6732,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7428,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3351⟩,⟨⟨(R u65 Z424 65),(R (R Z5087 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1385,Z6858,Z1385,Z1385⟩,⟨(R Z2347 u125 125),Z7674,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3593⟩,⟨⟨Z594,(R Z5288 u86 86),Z594,Z594⟩,⟨Z1746,Z7022,Z1746,Z1746⟩,(R (R Z2612 u118 118) u122 122),Z3881⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4652,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z911 u86 86) u90 90),Z5492,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z7259,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z315 7),Z4886,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u54 Z1083 54),Z6758,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u107 Z2225 107),Z7490,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3390⟩,⟨⟨(R Z490 u90 90),Z5156,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R u28 (R Z1420 u26 26) 28) u32 32),Z6887,(R (R u28 (R Z1420 u26 26) 28) u32 32),(R (R u28 (R Z1420 u26 26) 28) u32 32)⟩,⟨Z2437,Z7770,Z2437,Z2437⟩,Z3656⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5317 u26 26) u90 90),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1787 u43 43),Z7056,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u119 Z2658 119),Z4021⟩⟩,⟨⟨⟨Z87,(R Z4756 u100 100),Z87,Z87⟩,⟨Z950,Z5726,Z950,Z950⟩,⟨Z2052,Z7302,Z2052,Z2052⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4937 u26 26) u78 78) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),Z6787,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2254,Z7533,Z2254,Z2254⟩,Z3452⟩,⟨⟨(R u107 Z535 107),(R (R (R Z5205 u26 26) u86 86) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1605 u93 93),Z6911,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7825 u52 52),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3729⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5355 u26 26) u90 90) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1836,Z7079,Z1836,Z1836⟩,(R Z2717 u100 100),(R Z4143 u100 100)⟩⟩,⟨⟨⟨Z178,(R (R Z4789 u26 26) u90 90),Z178,Z178⟩,⟨Z982,Z5840,Z982,Z982⟩,⟨Z2083,Z7363,Z2083,Z2083⟩,(R (R (R Z3232 u55 55) u61 61) u64 64)⟩,⟨⟨(R u71 Z364 71),(R Z5067 u86 86),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u96 Z1228 96),Z6813,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2280,Z7606,Z2280,Z2280⟩,Z3517⟩,⟨⟨Z561,(R (R Z5253 u86 86) u100 100),Z561,Z561⟩,⟨(R u65 Z1700 65),Z6940,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2542 121),Z3823⟩,⟨⟨Z771,(R (R Z5378 u26 26) u90 90),Z771,Z771⟩,⟨Z1914,Z7139,Z1914,Z1914⟩,(R u62 (R u54 Z2790 54) 62),(R (R Z4290 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4302 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z790 96),(R (R Z5391 u26 26) u90 90),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1923,Z7149,Z1923,Z1923⟩,(R u119 Z2855 119)⟩,⟨⟨(R Z189 u100 100),(R (R Z4796 u26 26) u90 90),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1000,Z6713,Z1000,Z1000⟩,⟨(R u121 Z2117 121),(R Z7381 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3256⟩,⟨⟨(R u71 Z369 71),(R (R Z5073 u26 26) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1277 121),Z6823,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,Z7619,Z2295,Z2295⟩,Z3545⟩,⟨⟨(R u28 Z566 28),(R Z5260 u86 86),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1712,Z6954,Z1712,Z1712⟩,(R u121 Z2551 121),Z3854⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4494 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R (R Z5411 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1984 7),Z7196,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u119 Z2876 119)⟩,⟨⟨Z270,(R Z4846 u100 100),Z270,Z270⟩,⟨Z1046,Z6737,Z1046,Z1046⟩,⟨(R Z2186 u122 122),Z7456,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3359⟩,⟨⟨Z436,(R Z5127 u100 100),Z436,Z436⟩,⟨(R Z1390 u92 92),Z6865,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2425,Z7705,Z2425,Z2425⟩,Z3611⟩,⟨⟨Z599,(R Z5296 u86 86),Z599,Z599⟩,⟨(R Z1759 u100 100),(R Z7029 u52 52),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2643,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4688,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z916 u86 86) u90 90),(R Z5660 u100 100),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z2031,Z7273,Z2031,Z2031⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4905 u26 26) u78 78) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),Z6765,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2233 107),Z7498,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3424⟩,⟨⟨Z514,Z5188,Z514,Z514⟩,⟨(R (R Z1472 u30 30) u61 61),Z6893,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2443,(R Z7785 u52 52),Z2443,Z2443⟩,Z3689⟩,⟨⟨Z657,(R (R Z5323 u26 26) u90 90),Z657,Z657⟩,⟨(R u107 Z1808 107),Z7063,(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2696,Z4032⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4768 u26 26) u86 86) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z967,Z5742,Z967,Z967⟩,⟨Z2064,(R Z7318 u52 52),Z2064,Z2064⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4949 u26 26) u78 78) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,Z6798,Z1182,Z1182⟩,⟨Z2259,Z7553,Z2259,Z2259⟩,Z3471⟩,⟨⟨Z548,(R Z5214 u86 86),Z548,Z548⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z6923,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,(R (R Z2501 u110 110) u128 128),Z3750⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5361 u26 26) u90 90) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1879,Z7088,Z1879,Z1879⟩,(R u119 Z2761 119),(R Z4236 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4310 u26 26) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z803 96),(R (R Z5397 u26 26) u90 90),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1931,Z7163,Z1931,Z1931⟩,(R u119 Z2860 119)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4802,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1008,Z6719,Z1008,Z1008⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7386 u52 52),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3318⟩,⟨⟨(R u1 Z389 1),(R (R Z5080 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1347 28),Z6834,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7625 u52 52),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3550⟩,⟨⟨Z577,(R Z5266 u86 86),Z577,Z577⟩,⟨Z1723,Z6978,Z1723,Z1723⟩,Z2590,Z3861⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4532,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,(R (R Z5415 u26 26) u90 90),Z859,Z859⟩,⟨(R u7 Z1995 7),Z7209,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u119 Z2910 119)⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4856,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1072 u86 86),Z6743,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u107 Z2217 107),(R Z7466 u52 52),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3376⟩,⟨⟨Z462,Z5138,Z462,Z462⟩,⟨(R u28 Z1402 28),Z6871,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2429,Z7713,Z2429,Z2429⟩,Z3642⟩,⟨⟨Z611,(R Z5302 u86 86),Z611,Z611⟩,⟨Z1763,Z7045,Z1763,Z1763⟩,Z2647,(R (R Z3986 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4735 u26 26) u78 78) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z938,(R Z5670 u100 100),Z938,Z938⟩,⟨Z2036,Z7293,Z2036,Z2036⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z325 71),(R Z4920 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),Z6770,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2237 107),Z7507,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3430⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5197 u26 26) u86 86) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1578 u32 32),Z6897,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2454,Z7798,Z2454,Z2454⟩,Z3707⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R (R Z5328 u26 26) u90 90) u93 93) u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1822,Z7070,Z1822,Z1822⟩,Z2703,(R Z4052 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z4777 u86 86),Z141,Z141⟩,⟨Z971,Z5772,Z971,Z971⟩,⟨Z2076,Z7336,Z2076,Z2076⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5057 u26 26) u86 86) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1207 u32 32),Z6802,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2264 u43 43),Z7581,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3491⟩,⟨⟨Z553,(R Z5221 u86 86),Z553,Z553⟩,⟨(R u1 Z1672 1),Z6927,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2506 u110 110) u128 128),Z3758⟩,⟨⟨(R u71 Z742 71),(R (R Z5367 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1898,Z7092,Z1898,Z1898⟩,(R u62 (R u54 Z2777 54) 62),(R (R Z4256 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4362,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R (R Z5401 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1963,Z7174,Z1963,Z1963⟩,(R u119 Z2865 119)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4809,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1017 u92 92),Z6725,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2151,Z7417,Z2151,Z2151⟩,Z3325⟩,⟨⟨(R u65 Z418 65),(R (R Z5084 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1379,(R Z6854 u52 52),Z1379,Z1379⟩,⟨(R (R Z2344 u110 110) u125 125),Z7661,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3586⟩,⟨⟨Z587,(R Z5274 u86 86),Z587,Z587⟩,⟨Z1729,Z7003,Z1729,Z1729⟩,(R (R Z2608 u118 118) u122 122),Z3868⟩⟩,⟨⟨⟨Z35,Z4588,Z35,Z35⟩,⟨(R Z888 u26 26),Z5461,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u119 (R u71 Z2013 71) 119),Z7227,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,(R (R Z2930 u118 118) u128 128)⟩,⟨⟨(R u7 Z306 7),Z4866,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,Z6749,Z1079,Z1079⟩,⟨(R u107 Z2222 107),Z7476,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3385⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z5149,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R u28 (R Z1415 u26 26) 28) u32 32),Z6884,(R (R u28 (R Z1415 u26 26) 28) u32 32),(R (R u28 (R Z1415 u26 26) 28) u32 32)⟩,⟨(R u107 Z2433 107),(R Z7721 u52 52),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3649⟩,⟨⟨Z625,(R (R (R Z5313 u26 26) u90 90) u93 93),Z625,Z625⟩,⟨Z1768,Z7049,Z1768,Z1768⟩,Z2655,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4752 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,Z5711,Z943,Z943⟩,⟨Z2044,Z7299,Z2044,Z2044⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z329 71),(R (R Z4931 u78 78) u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R Z6777 u52 52),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2241 107),Z7517,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3446⟩,⟨⟨(R u107 Z529 107),(R (R (R Z5202 u26 26) u86 86) u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u96 Z1586 96),Z6905,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2472,(R Z7810 u52 52),Z2472,Z2472⟩,Z3713⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5338 u26 26) u90 90) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1829,Z7076,Z1829,Z1829⟩,(R Z2713 u100 100),(R Z4100 u78 78)⟩⟩,⟨⟨⟨Z164,(R (R Z4784 u26 26) u90 90),Z164,Z164⟩,⟨Z976,Z5824,Z976,Z976⟩,⟨Z2080,Z7347,Z2080,Z2080⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨(R u71 Z361 71),(R Z5062 u86 86),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 Z1225 96),Z6810,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u107 Z2274 107),Z7599,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3503⟩,⟨⟨Z557,(R (R Z5233 u86 86) u93 93),Z557,Z557⟩,⟨(R u65 Z1694 65),Z6937,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2535 121),Z3763⟩,⟨⟨(R u71 Z749 71),(R (R Z5374 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1903,Z7114,Z1903,Z1903⟩,(R u62 (R u54 Z2786 54) 62),(R (R Z4282 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4469 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R (R Z5407 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7182,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u119 Z2872 119)⟩,⟨⟨Z247,(R Z4839 u100 100),Z247,Z247⟩,⟨Z1023,Z6733,Z1023,Z1023⟩,⟨Z2171,Z7431,Z2171,Z2171⟩,Z3352⟩,⟨⟨(R u65 Z427 65),(R Z5088 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1386,Z6859,Z1386,Z1386⟩,⟨Z2401,Z7675,Z2401,Z2401⟩,Z3595⟩,⟨⟨(R Z595 u92 92),(R Z5289 u86 86),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1755,Z7023,Z1755,Z1755⟩,Z2613,Z3882⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4674,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z912 u86 86) u90 90),Z5494,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u71 Z2021 71),Z7260,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z316 7),Z4887,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u54 Z1086 54),Z6759,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u107 Z2226 107),Z7494,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3412⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z5170,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1461,Z6888,Z1461,Z1461⟩,⟨(R u107 Z2438 107),Z7776,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3661⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z5319 u26 26) u90 90),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1788,Z7059,Z1788,Z1788⟩,Z2659,Z4022⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4758,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,Z5736,Z952,Z952⟩,⟨Z2053,Z7304,Z2053,Z2053⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z333 71),(R (R (R (R Z4940 u26 26) u78 78) u90 90) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z6791 u52 52),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2255,Z7540,Z2255,Z2255⟩,Z3454⟩,⟨⟨(R u107 Z538 107),(R (R (R Z5206 u26 26) u86 86) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z6912,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2485,(R Z7828 u52 52),Z2485,Z2485⟩,Z3733⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5356 u26 26) u90 90) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1839 u52 52),Z7082,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R Z2718 u100 100),Z4172⟩⟩,⟨⟨⟨Z179,(R (R Z4791 u26 26) u90 90),Z179,Z179⟩,⟨(R u28 Z984 28),Z5850,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u57 Z2089 57),Z7364,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R Z3233 u55 55) u61 61) u64 64)⟩,⟨⟨(R u71 Z365 71),(R Z5068 u86 86),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1231 u86 86),Z6814,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2281,(R Z7610 u52 52),Z2281,Z2281⟩,Z3519⟩,⟨⟨(R u28 Z562 28),(R (R Z5254 u86 86) u100 100),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u65 Z1701 65),Z6941,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2544 121),Z3829⟩,⟨⟨(R Z779 u32 32),(R (R Z5379 u26 26) u90 90),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1919,Z7145,Z1919,Z1919⟩,(R u62 (R u54 Z2792 54) 62),(R (R Z4292 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4304 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z794 96),(R (R Z5393 u26 26) u90 90),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1924,Z7153,Z1924,Z1924⟩,(R u119 Z2856 119)⟩,⟨⟨(R Z190 u100 100),(R (R Z4797 u26 26) u90 90),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1002,Z6715,Z1002,Z1002⟩,⟨(R u121 Z2119 121),Z7383,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u119 Z3257 119)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5076 u26 26) u90 90) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6831,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2310,Z7620,Z2310,Z2310⟩,Z3546⟩,⟨⟨Z573,(R Z5262 u86 86),Z573,Z573⟩,⟨Z1715,Z6955,Z1715,Z1715⟩,Z2560,Z3858⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4500 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R (R Z5412 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1986 7),Z7197,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u119 Z2877 119)⟩,⟨⟨Z286,(R Z4847 u100 100),Z286,Z286⟩,⟨Z1047,Z6740,Z1047,Z1047⟩,⟨(R (R Z2187 u110 110) u122 122),Z7457,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3372⟩,⟨⟨Z440,(R Z5128 u100 100),Z440,Z440⟩,⟨(R Z1391 u92 92),(R Z6867 u52 52),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2426 u43 43),Z7706,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3613⟩,⟨⟨Z602,(R Z5299 u86 86),Z602,Z602⟩,⟨(R Z1760 u100 100),(R Z7032 u52 52),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u119 Z2644 119),Z3978⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4692,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z924,(R Z5661 u100 100),Z924,Z924⟩,⟨Z2032,Z7278,Z2032,Z2032⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z321 71),(R Z4906 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),Z6766,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2234 107),(R Z7499 u52 52),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3425⟩,⟨⟨(R Z515 u43 43),(R (R (R Z5193 u26 26) u86 86) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1553,Z6894,Z1553,Z1553⟩,⟨(R u107 Z2444 107),Z7787,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3690⟩,⟨⟨Z663,(R (R Z5324 u26 26) u90 90),Z663,Z663⟩,⟨(R Z1814 u100 100),Z7064,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2697,Z4038⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4769 u86 86),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z968,Z5747,Z968,Z968⟩,⟨Z2070,Z7326,Z2070,Z2070⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4950 u26 26) u78 78) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1203 u32 32),Z6799,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2260,Z7557,Z2260,Z2260⟩,Z3472⟩,⟨⟨(R u28 Z549 28),(R Z5215 u86 86),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1659,Z6924,Z1659,Z1659⟩,(R (R Z2503 u110 110) u128 128),Z3754⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5362 u26 26) u90 90) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1893,Z7089,Z1893,Z1893⟩,Z2764,(R Z4240 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4322 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 Z804 96),(R (R Z5398 u26 26) u90 90),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1937,Z7164,Z1937,Z1937⟩,(R u119 Z2862 119)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4803,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1009,Z6720,Z1009,Z1009⟩,⟨(R u121 Z2126 121),(R Z7393 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3319⟩,⟨⟨(R u1 Z392 1),(R (R Z5081 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1349 28),Z6835,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2332,Z7637,Z2332,Z2332⟩,Z3581⟩,⟨⟨Z579,(R Z5270 u86 86),Z579,Z579⟩,⟨Z1724,Z6986,Z1724,Z1724⟩,Z2596,Z3862⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4540,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z877,(R (R Z5416 u26 26) u90 90),Z877,Z877⟩,⟨(R u71 Z2007 71),Z7221,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u119 Z2911 119)⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4857,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R Z1073 u86 86) u93 93),Z6744,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u107 Z2219 107),Z7468,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3378⟩,⟨⟨(R Z464 u26 26),Z5142,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u28 Z1403 28),Z6874,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2430,Z7718,Z2430,Z2430⟩,Z3644⟩,⟨⟨Z615,(R Z5307 u86 86),Z615,Z615⟩,⟨(R Z1764 u100 100),Z7046,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2649,(R (R Z3988 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4736 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z940,(R Z5691 u100 100),Z940,Z940⟩,⟨Z2038,Z7294,Z2038,Z2038⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z4921 u26 26) u78 78) u86 86) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),Z6772,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2238 107),Z7508,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3441⟩,⟨⟨(R u107 Z523 107),(R (R (R Z5198 u26 26) u86 86) u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1579,Z6898,Z1579,Z1579⟩,⟨Z2459,Z7799,Z2459,Z2459⟩,Z3708⟩,⟨⟨Z705,(R (R (R Z5334 u26 26) u90 90) u93 93),Z705,Z705⟩,⟨Z1823,Z7073,Z1823,Z1823⟩,Z2705,(R (R (R Z4058 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨Z161,(R Z4778 u86 86),Z161,Z161⟩,⟨(R u28 Z972 28),Z5776,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z2077 u100 100),Z7337,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨(R u7 Z342 7),(R Z5058 u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 Z1213 96),Z6803,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u107 Z2269 107),Z7582,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3498⟩,⟨⟨(R u28 Z554 28),(R (R Z5224 u86 86) u93 93),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1680,Z6932,Z1680,Z1680⟩,(R u57 Z2509 57),Z3759⟩,⟨⟨(R u71 Z745 71),(R (R Z5369 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1899,Z7101,Z1899,Z1899⟩,(R u62 (R u54 Z2780 54) 62),(R (R (R Z4260 u26 26) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4376 u93 93) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R (R Z5404 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7176,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u119 Z2866 119)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4810,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1018 u92 92),Z6726,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7420,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3326⟩,⟨⟨(R u65 Z421 65),(R (R Z5085 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1381,Z6856,Z1381,Z1381⟩,⟨(R (R Z2345 u110 110) u125 125),Z7667,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3589⟩,⟨⟨Z590,(R Z5275 u86 86),Z590,Z590⟩,⟨Z1743,Z7010,Z1743,Z1743⟩,(R Z2610 u122 122),Z3875⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4628,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z894,Z5466,Z894,Z894⟩,⟨(R u71 Z2016 71),Z7232,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z309 7),Z4877,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u54 Z1080 54),Z6756,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u107 Z2223 107),(R Z7477 u52 52),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3386⟩,⟨⟨(R Z488 u78 78),Z5150,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R u28 (R Z1417 u26 26) 28) u32 32),Z6885,(R (R u28 (R Z1417 u26 26) 28) u32 32),(R (R u28 (R Z1417 u26 26) 28) u32 32)⟩,⟨(R u107 Z2434 107),Z7723,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3651⟩,⟨⟨Z638,(R (R (R Z5315 u26 26) u90 90) u100 100),Z638,Z638⟩,⟨Z1771,Z7054,Z1771,Z1771⟩,(R u119 Z2656 119),(R Z4004 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4753,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z945,Z5714,Z945,Z945⟩,⟨Z2047,Z7300,Z2047,Z2047⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z330 71),(R (R Z4934 u78 78) u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z6779,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2242,Z7518,Z2242,Z2242⟩,Z3447⟩,⟨⟨Z531,(R (R (R Z5203 u26 26) u86 86) u90 90),Z531,Z531⟩,⟨(R u96 Z1588 96),Z6906,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7813 u52 52),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3715⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5352 u26 26) u90 90) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1831,Z7077,Z1831,Z1831⟩,(R Z2715 u100 100),(R (R Z4126 u26 26) u90 90)⟩⟩,⟨⟨⟨Z165,(R (R (R Z4787 u26 26) u90 90) u100 100),Z165,Z165⟩,⟨(R u28 Z978 28),Z5825,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2081 u100 100),Z7349,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨(R u71 Z362 71),(R Z5063 u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u96 Z1226 96),Z6811,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u107 Z2275 107),Z7600,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3505⟩,⟨⟨(R u28 Z558 28),(R (R Z5248 u86 86) u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u65 Z1695 65),Z6938,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2538 121),Z3780⟩,⟨⟨(R u71 Z751 71),(R (R Z5375 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1905,Z7122,Z1905,Z1905⟩,(R u62 (R u54 Z2787 54) 62),(R (R Z4286 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4472 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R (R Z5408 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7184,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u119 Z2873 119)⟩,⟨⟨Z267,(R Z4842 u100 100),Z267,Z267⟩,⟨Z1025,Z6734,Z1025,Z1025⟩,⟨Z2177,Z7438,Z2177,Z2177⟩,Z3353⟩,⟨⟨(R u65 Z428 65),(R Z5090 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1387,(R Z6861 u52 52),Z1387,Z1387⟩,⟨Z2404,(R Z7676 u52 52),Z2404,Z2404⟩,Z3608⟩,⟨⟨(R Z596 u92 92),(R Z5290 u86 86),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1756,Z7024,Z1756,Z1756⟩,(R (R Z2635 u52 52) u55 55),Z3883⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4676,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z913 u86 86),(R Z5536 u93 93),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z7265,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z317 7),Z4889,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,Z6760,Z1088,Z1088⟩,⟨(R u107 Z2228 107),Z7495,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3413⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z5171,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1464,Z6889,Z1464,Z1464⟩,⟨(R u107 Z2439 107),Z7782,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3663⟩,⟨⟨(R Z651 u93 93),(R (R Z5320 u26 26) u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1790 u43 43),Z7060,(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z2663,Z4023⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4762,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,Z5739,Z958,Z958⟩,⟨Z2055,Z7313,Z2055,Z2055⟩,(R u121 Z3055 121)⟩,⟨⟨Z334,(R (R (R Z4944 u26 26) u78 78) u90 90),Z334,Z334⟩,⟨(R u71 Z1172 71),Z6793,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2256,Z7541,Z2256,Z2256⟩,Z3458⟩,⟨⟨Z540,(R (R (R Z5207 u26 26) u86 86) u90 90),Z540,Z540⟩,⟨(R u96 (R u94 Z1635 94) 96),Z6918,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2487,Z7833,Z2487,Z2487⟩,Z3735⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5357 u26 26) u90 90) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1841 u52 52),Z7083,(R Z1841 u52 52),(R Z1841 u52 52)⟩,Z2719,(R (R (R Z4192 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨Z181,(R (R Z4792 u26 26) u90 90),Z181,Z181⟩,⟨(R u28 Z987 28),Z5858,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u57 Z2100 57),Z7366,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z366 71),(R Z5069 u86 86),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,Z6815,Z1235,Z1235⟩,⟨Z2284,Z7612,Z2284,Z2284⟩,Z3521⟩,⟨⟨(R u28 Z563 28),(R (R Z5255 u86 86) u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u65 Z1703 65),(R Z6944 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2547 121),Z3830⟩,⟨⟨Z780,(R (R Z5380 u26 26) u90 90),Z780,Z780⟩,⟨Z1920,Z7146,Z1920,Z1920⟩,(R u119 Z2852 119),(R (R Z4294 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29038 ok29038)
