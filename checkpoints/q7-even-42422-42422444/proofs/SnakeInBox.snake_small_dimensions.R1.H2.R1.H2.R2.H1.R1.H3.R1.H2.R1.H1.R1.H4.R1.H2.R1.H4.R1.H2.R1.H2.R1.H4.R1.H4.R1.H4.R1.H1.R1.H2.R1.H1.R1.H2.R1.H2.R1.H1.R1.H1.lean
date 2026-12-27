import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s35520 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473723) (lf 90117) (lf 90117)) (node (lf 1008894837821505680) (lf 1026938369496236056) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235326147) (lf 128657893703776) (lf 15235326147) (lf 15235326147)) (node (lf 130307497435301) (lf 7453160222693544607756) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 79174032212100) (lf 3359091) (lf 79174032212100) (lf 79174032212100)) (node (lf 26940786663433) (lf 9150503880653881835548) (lf 26940786663433) (lf 26940786663433)) (node (lf 57730333745161) (lf 1035951066443415624) (lf 57730333745161) (lf 57730333745161)) (node (lf 1071986469458690218) (lf 7969714098252183502870) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 11879456909) (lf 11543085063) (lf 11879456909) (lf 11879456909)) (node (lf 3288719399) (lf 8855464068462118993960) (lf 3288719399) (lf 3288719399)) (node (lf 101553901283135817486237712) (lf 8634112177562782056544) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507124990160) (lf 855775195645329446) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 5972959257) (lf 1116978477548142616) (lf 5972959257) (lf 5972959257)) (node (lf 134152566636692) (lf 9150539922645040398388) (lf 134152566636692) (lf 134152566636692)) (node (lf 48933972287513) (lf 7305631303900850290696) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178761) (lf 972888577166475338) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1138823) (lf 3293511) (lf 1138823) (lf 1138823)) (node (lf 15235113123) (lf 1144050653250650136) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311491) (lf 136355548954736) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941351) (lf 7969759128750899150860) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 95118293082253) (lf 3473791) (lf 95118293082253) (lf 95118293082253)) (node (lf 92919941079177) (lf 9150593952646429409308) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388921925) (lf 1144046255204073544) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929895) (lf 7969885235038023893014) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10403111059) (lf 13691314252) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 125355869110316) (lf 12819226791) (lf 12819226791)) (node (lf 14430150867) (lf 9150639029324633423974) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 855777394668585002) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236565) (lf 12080021528) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814629402) (lf 139650460008506) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136354476007636) (lf 7969759126551875895304) (lf 136354476007636) (lf 136354476007636)) (lf 3277079))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 125905692598437) (lf 10469572636) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 9150639005135377612858) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 7231799298206673846292) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 385031) (lf 116557292929048) (lf 385031) (lf 385031)) (node (lf 102815948431523) (lf 112161460944936) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886822541) (lf 9150611993433217990732) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192090831) (lf 8781559990880253329434) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117110136348821) (lf 112159514787912) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030849705) (lf 8855473077860397006892) (lf 132503030849705) (lf 132503030849705)) (node (lf 1098995421161226388) (lf 5460866824533992112136) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130791) (lf 7969876249829001691198) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214846487) (lf 15704342552) (lf 2214846487) (lf 2214846487)) (node (lf 11732696719070832476190) (lf 15301640264) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 12913288357932668928030) (lf 7674737322161552801800) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3162407))) (node (node (node (lf 319495) (lf 3359083) (lf 319495) (lf 319495)) (node (lf 10847144904496058220550) (lf 8486367050803601473564) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 40136939708425) (lf 8855464081656258527296) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205487591464) (lf 882786897804951572) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1433759) (lf 139647305891864) (lf 1433759) (lf 1433759)) (node (lf 1351106279510409228) (lf 1080956277062434856) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449862223) (lf 9371972926716181774420) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762365821102) (lf 936836690403262496) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 117657878806662) (lf 1144031962157006934) (lf 117657878806662) (lf 117657878806662)) (node (lf 8855301943827497287824) (lf 8486367063997741006900) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1108004270018969750) (lf 5682272789415183171592) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1720444884563640414) (lf 7674737355146901635140) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 35736342732825) (lf 136347495497752) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592289) (lf 123159530176596) (lf 4362592289) (lf 4362592289)) (node (lf 7181492323) (lf 5682263784414951669772) (lf 7181492323) (lf 7181492323)) (lf 3211569)))) (node (node (node (node (lf 155659) (lf 3277119) (lf 155659) (lf 155659)) (node (lf 1335331) (lf 1035951066443415576) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 126459138850916) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 7010456379322219577356) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 106507) (lf 3408249) (lf 106507) (lf 106507)) (node (lf 57727112241161) (lf 8486457122796149047324) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813212455107) (lf 1035953265466703944) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175177963) (lf 7231979443291280621590) (lf 16175177963) (lf 16175177963))) (node (node (lf 14026940553) (lf 954857688062918700) (lf 14026940553) (lf 14026940553)) (node (lf 4228243499) (lf 9150638995239772962856) (lf 4228243499) (lf 4228243499)) (node (lf 132505178595533) (lf 8855491120846208843872) (lf 132505178595533) (lf 132505178595533)) (node (lf 132506990543024) (lf 909818391173873702) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 10404098780955983101962) (lf 954855485616750616) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 3557105689) (lf 8855473082258443518004) (lf 3557105689) (lf 3557105689)) (node (lf 66526963769369) (lf 6125057697579801018376) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293449) (lf 1071971067906293840) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3195211) (lf 1204363) (lf 1204363)) (node (lf 55528357437477) (lf 9150359765465805717532) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907840311429) (lf 8265060181606887161914) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720846502) (lf 7305766414088694906892) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 112711552966797) (lf 85771235328024) (lf 112711552966797) (lf 112711552966797)) (node (lf 96768366002340) (lf 9371981903129110954012) (lf 96768366002340) (lf 96768366002340)) (node (lf 5436448837) (lf 8486457149184428113996) (lf 5436448837) (lf 5436448837)) (node (lf 69826572574823) (lf 936831192174034966) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161240211) (lf 15301927012) (lf 14161240211) (lf 14161240211)) (node (lf 62125695672361) (lf 136350985551916) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761491) (lf 9372063010803357253738) (lf 1761491) (lf 1761491)) (node (lf 2040053) (lf 936842187961401386) (lf 2040053) (lf 2040053))) (node (node (lf 2214830093) (lf 1035926877187244056) (lf 2214830093) (lf 2214830093)) (node (lf 105015911211163) (lf 117660629778496) (lf 105015911211163) (lf 105015911211163)) (node (lf 14094516378) (lf 792708308187611144) (lf 14094516378) (lf 14094516378)) (lf 3195163))) (node (node (node (lf 10000343173) (lf 3391845) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499013) (lf 123155772080156) (lf 99517413499013) (lf 99517413499013)) (node (lf 118211393151171) (lf 1026926274868215872) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454227529) (lf 675621314274443284) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81605370723245044590002182) (lf 125353386082328) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 6862972516324592599178) (lf 126455112319016) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062962225558880396) (lf 9150666036628746534988) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192058031) (lf 7969786161343779700768) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 954862087519248530) (lf 125353386082376) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 132503030833321) (lf 112162266251316) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232775720983) (lf 7231754255613330292744) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781975) (lf 7674737351848366751806) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228112411) (lf 1116994970222805016) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117039) (lf 16643981384) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690018385) (lf 8781541966586139164680) (lf 53332690018385) (lf 53332690018385)) (lf 3309863))) (node (node (node (lf 1368199) (lf 3506539) (lf 1368199) (lf 1368199)) (node (lf 127005338443943) (lf 954848888547246108) (lf 127005338443943) (lf 127005338443943)) (node (lf 57730333745223) (lf 1053954470104891464) (lf 57730333745223) (lf 57730333745223)) (node (lf 1630363545429098570) (lf 891794097059708948) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187857) (lf 918820095219302428) (lf 1187857) (lf 1187857)) (node (lf 130303739125925) (lf 8265060171711282511912) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893198023) (lf 9371981933915436531796) (lf 13893198023) (lf 13893198023)) (node (lf 62129856913489) (lf 6494001601647080685604) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1677910037) (lf 1144050653854679160) (lf 1677910037) (lf 1677910037)) (node (lf 12550840499) (lf 1026919677798449204) (lf 12550840499) (lf 12550840499)) (node (lf 48934106603593) (lf 7231799291609604079624) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204243271870) (lf 7969930296323065118788) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 87045020344130017658339344) (lf 1026932871938015256) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691323553) (lf 131955623329876) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789603) (lf 6272559594774731063308) (lf 15369789603) (lf 15369789603)) (lf 3326257)))) (node (node (node (node (lf 548883) (lf 3522881) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 1053967664244621336) (lf 11208532131) (lf 11208532131)) (node (lf 55530236715075) (lf 139653278580836) (lf 55530236715075) (lf 55530236715075)) (node (lf 61029942616103) (lf 7305631306099873546252) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1155211) (lf 3506553) (lf 1155211) (lf 1155211)) (node (lf 2751766537) (lf 9371900838335818137628) (lf 2751766537) (lf 2751766537)) (node (lf 129206375243971) (lf 1053968763756265544) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175177957) (lf 855766399552307222) (lf 16175177957) (lf 16175177957))) (node (node (lf 7674638256168252833928) (lf 954862086109429812) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449600047) (lf 8264952087519248678956) (lf 7449600047) (lf 7449600047)) (node (lf 132505178579089) (lf 9372026976508780085344) (lf 132505178579089) (lf 132505178579089)) (node (lf 1666396739890462770) (lf 972868785286086694) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 102814874558611) (lf 1035920280117379096) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120705065) (lf 116560715481146) (lf 8120705065) (lf 8120705065)) (node (lf 136903762043093) (lf 6494001586253917896712) (lf 136903762043093) (lf 136903762043093)) (lf 3162383))) (node (node (node (lf 1597587) (lf 3244369) (lf 1597587) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 7822230220953321111580) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026932878448541828) (lf 8855392020763685584954) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870067985174806694) (lf 891789699013197836) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046286980976582794) (lf 1105944) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 96768365985928) (lf 8264916056523206393896) (lf 96768365985928) (lf 96768365985928)) (node (lf 114912724082885) (lf 9371900864724097204300) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438291535) (lf 1071939182069088278) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46731190542357) (lf 15704612970) (lf 46731190542357) (lf 46731190542357)) (node (lf 91882494649641645491191848) (lf 8486367059599694495788) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1728659) (lf 134699302060040) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 7231979457584931782704) (lf 2023543) (lf 2023543))) (node (node (lf 88521223348365) (lf 12885426200) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816283967642) (lf 128655746220096) (lf 102816283967642) (lf 102816283967642)) (node (lf 696397) (lf 7969849198544423469064) (lf 696397) (lf 696397)) (lf 3211553))) (node (node (node (lf 11074117765) (lf 3539301) (lf 11074117765) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 131951865233436) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 963883583311200390) (lf 8265060184905422045248) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 57731139051561) (lf 6125039689778361270292) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1433745) (lf 126453166161944) (lf 1433745) (lf 1433745)) (node (lf 8633913991695749628042) (lf 8486367057400671240232) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465223) (lf 8634085149367948017748) (lf 5436465223) (lf 5436465223)) (node (lf 131407411994831) (lf 855771897110446112) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 47830433718291) (lf 139647037456456) (lf 47830433718291) (lf 47830433718291)) (node (lf 106114751733905) (lf 125356405981236) (lf 106114751733905) (lf 106114751733905)) (node (lf 135804250415303) (lf 5534689829625983565832) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693419988264484952) (lf 7969903271426765963326) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 6375858207) (lf 1116998268757737496) (lf 6375858207) (lf 6375858207)) (node (lf 864796144299262110) (lf 123158993305676) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101264080) (lf 936823495592640520) (lf 15101264080) (lf 15101264080)) (lf 3244331))) (node (node (node (lf 40134926082057) (lf 3285391) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035923583082487942) (lf 1116978477548503068) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 57729796874309) (lf 1053958868151468104) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407546245323) (lf 972858890352525332) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 2214731785) (lf 1008892087766876188) (lf 2214731785) (lf 2214731785)) (node (lf 130303739076749) (lf 8412670153098246389800) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 9150666041026793046100) (lf 1712209) (lf 1712209)) (node (lf 1657386792662138960) (lf 7010555471708161441828) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1677910025) (lf 10469212184) (lf 1677910025) (lf 1677910025)) (node (lf 12550824083) (lf 7822338320538517733428) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769431) (lf 675614717204676616) (lf 66526963769431) (lf 66526963769431)) (node (lf 3187075) (lf 7969930297422576746566) (lf 3187075) (lf 3187075))) (node (node (lf 106113677910173) (lf 1117004865827602456) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115624206496) (lf 125358687682646) (lf 106115624206496) (lf 106115624206496)) (node (lf 15772442819) (lf 7305577262904345001996) (lf 15772442819) (lf 15772442819)) (lf 3522869)))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 1117019159478976536) (lf 11476983971) (lf 11476983971)) (node (lf 55530236715013) (lf 139653412798566) (lf 55530236715013) (lf 55530236715013)) (node (lf 131407143526599) (lf 7969732107153134878732) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 7046832169) (lf 8412724189696705167388) (lf 7046832169) (lf 7046832169)) (node (lf 15772278987) (lf 1080992560946430024) (lf 15772278987) (lf 15772278987)) (node (lf 15906676909) (lf 7674728322658879438870) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659219) (lf 12886007872) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 112161729380396) (lf 16040468655) (lf 16040468655)) (node (lf 1080978823360118928) (lf 9150639028225121796196) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2007219) (lf 7969786166841337839658) (lf 2007219) (lf 2007219))) (node (node (lf 12550660251) (lf 1144006672784883736) (lf 12550660251) (lf 12550660251)) (node (lf 11511308769137906745368) (lf 126456320278586) (lf 11511308769137906745368) (lf 11511308769137906745368)) (node (lf 123159866687700) (lf 7674593206973476683784) (lf 123159866687700) (lf 123159866687700)) (lf 3293455))) (node (node (node (lf 872488965) (lf 3277145) (lf 872488965) (lf 872488965)) (node (lf 125905692565667) (lf 9150395794262824747036) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 9150593969139103825978) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 972854492306014220) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 385041) (lf 9060286488) (lf 385041) (lf 385041)) (node (lf 90068884478223274941366282) (lf 8486313014205142695976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 8634085144969901506636) (lf 130305886871693) (lf 130305886871693)) (node (lf 110621361578709332299202606) (lf 855768597904474138) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 117108525670547) (lf 17046757502) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318524526761) (lf 8412670155297269645356) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311307415701) (lf 1103500666968145956) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800679) (lf 972874283515314224) (lf 8523800679) (lf 8523800679))) (node (node (lf 86321998758028) (lf 14362001432) (lf 86321998758028) (lf 86321998758028)) (node (lf 69823350956091) (lf 13690830920) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701855) (lf 7453367386077380771848) (lf 69825498701855) (lf 69825498701855)) (lf 3326241))) (node (node (node (lf 13221798021) (lf 3178857) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113757855876) (lf 7527136358968959959068) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489704943750) (lf 8634085138372831739968) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500509225) (lf 7305793440084505690132) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1695883) (lf 131950724382744) (lf 1695883) (lf 1695883)) (node (lf 24741897609229) (lf 1008898681950765096) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 8486529211176512684116) (lf 6375989323) (lf 6375989323)) (node (lf 140203773452495) (lf 882793494874718240) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10256777031044749778950) (lf 1026937272333533268) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 7084346957107568115856) (lf 136351522422836) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1108004270019068102) (lf 7305577260705321746440) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2007277) (lf 8781587032269226901566) (lf 2007277) (lf 2007277))) (node (node (lf 10671579287) (lf 123151745351704) (lf 10671579287) (lf 10671579287)) (node (lf 1144019871287591070) (lf 131955086458956) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 123709555343520) (lf 972852293282758664) (lf 123709555343520) (lf 123709555343520)) (lf 3440941))) (node (node (node (lf 79791760605869319544422404) (lf 3408241) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 2751782949) (lf 8412634117704157593628) (lf 2751782949) (lf 2751782949)) (node (lf 57729259970569) (lf 1026938369496236104) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411962027) (lf 7010483406417541988374) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5436088337) (lf 11275395112) (lf 5436088337) (lf 5436088337)) (node (lf 1062944631225090188) (lf 8486511172588747358248) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192781) (lf 8486529217773582450784) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107217) (lf 972867686445547556) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1677893641) (lf 963856087935844376) (lf 1677893641) (lf 1677893641)) (node (lf 99517816152213) (lf 8855355988668131672116) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882073) (lf 693629116385280008) (lf 66526426882073) (lf 66526426882073)) (node (lf 3318163) (lf 972886378143219782) (lf 3318163) (lf 3318163))) (node (node (lf 123705863938193) (lf 1035944469373550616) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033746499) (lf 136353804124246) (lf 5033746499) (lf 5033746499)) (node (lf 1603338648727339076) (lf 666609716973174796) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3309881))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 155653) (lf 155653)) (node (lf 1008911880453079196) (lf 1053959967663112216) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13624729795) (lf 131956428636256) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820260036) (lf 7674521151578461880332) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 756683911430455428) (lf 3391859) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57727649128487) (lf 9371864809538799108124) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877828) (lf 1053965465221333064) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1071986469458493610) (lf 720658410059857942) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14026940557) (lf 11543830572) (lf 14026940557) (lf 14026940557)) (node (lf 4228259887) (lf 9150611973642008690728) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298487312) (lf 8855473106447699329120) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507124990128) (lf 7969876236634862157862) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 5972893705) (lf 11274616856) (lf 5972893705) (lf 5972893705)) (node (lf 4362510377) (lf 9150593965840568942644) (lf 4362510377) (lf 4362510377)) (node (lf 66526426865689) (lf 7674566185375712411656) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211529) (lf 111057654497354) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204359) (lf 3342663) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 92369446043676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182403) (lf 139654083887216) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 765688909446594572) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112710479126669) (lf 3539327) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318121824393) (lf 9371954881531346681884) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436448843) (lf 1144050653250650184) (lf 5436448843) (lf 5436448843)) (node (lf 69826572574827) (lf 891795195900248086) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12013723795) (lf 14228185172) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 126455380754476) (lf 16040452263) (lf 16040452263)) (node (lf 1745107) (lf 9150666050922397696102) (lf 1745107) (lf 1745107)) (node (lf 1859763) (lf 8781505956480817807402) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 98960878764056) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414162721943142426) (lf 12885491776) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1720522) (lf 765686710423339016) (lf 1720522) (lf 1720522)) (lf 3293463))) (node (node (node (lf 4630618117) (lf 3342687) (lf 4630618117) (lf 4630618117)) (node (lf 99517145063557) (lf 112160655638556) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217821732469624815622) (lf 9372062984415078187066) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500754985) (lf 7305586274501646270484) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 385055) (lf 116557561364504) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 116559507521576) (lf 129205167038635) (lf 129205167038635)) (node (lf 1062963875027697860) (lf 8855473095452583051340) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507192090799) (lf 936833391868379162) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136283269) (lf 116557292929096) (lf 117110136283269) (lf 117110136283269)) (node (lf 132504104607919) (lf 102266661453876) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098997070629994644) (lf 5534653800828964536328) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16712130775) (lf 882809986878046270) (lf 16712130775) (lf 16712130775))) (node (node (lf 4228128799) (lf 16107044888) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405487) (lf 15435874376) (lf 106115691405487) (lf 106115691405487)) (node (lf 105785658228184424395685918) (lf 7969885227341442498568) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3211559))) (node (node (node (lf 581639) (lf 3391851) (lf 581639) (lf 581639)) (node (lf 10847144907794660253702) (lf 8633941003393546321948) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 48933703852103) (lf 954875276826345544) (lf 48933703852103) (lf 48933703852103)) (node (lf 108807751488355205353373736) (lf 7674737328758622568468) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1695903) (lf 810733703893778460) (lf 1695903) (lf 1695903)) (node (lf 97318390292645) (lf 1116985074618269736) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 8634112170965712289876) (lf 14027448523) (lf 14027448523)) (node (lf 9372026984762097385646) (lf 972865486751203360) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117658348609670) (lf 1035953267681312868) (lf 117658348609670) (lf 117658348609670)) (node (lf 8855301943827363070096) (lf 918833285130944564) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1108003719927611542) (lf 5903633718300100444168) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1720444884563640382) (lf 7969885260326791331908) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 53328528777241) (lf 954875276826345496) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738356162593) (lf 125358553464916) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 5903624713299868942348) (lf 15504023779) (lf 15504023779)) (lf 3244337)))) (node (node (node (node (lf 286731) (lf 3309887) (lf 286731) (lf 286731)) (node (lf 2617548835) (lf 1080987063388209176) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 128658162139236) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820014244) (lf 7969687071156861091852) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 221195) (lf 3424633) (lf 221195) (lf 221195)) (node (lf 3288670245) (lf 8634031075386093895708) (lf 3288670245) (lf 3288670245)) (node (lf 13893214411) (lf 1053967664244621384) (lf 13893214411) (lf 13893214411)) (node (lf 15906726117) (lf 7674701301061115166742) (lf 15906726117) (lf 15906726117))) (node (node (lf 11879587985) (lf 12080701492) (lf 11879587985) (lf 11879587985)) (node (lf 7449468971) (lf 9150666016837537234984) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353743) (lf 9150639026026098540640) (lf 132506252353743) (lf 132506252353743)) (node (lf 974947) (lf 7969930279830390702118) (lf 974947) (lf 974947))) (node (node (lf 10404224882845061103626) (lf 963862685005709336) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8120606761) (lf 105565599039546) (lf 8120606761) (lf 8120606761)) (node (lf 66526426767385) (lf 6493992579054663139336) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326217) (lf 118754235891800) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3490125) (lf 1335435) (lf 1335435)) (node (lf 55528894341157) (lf 98966515908636) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182341) (lf 8265096210403906191418) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071983720075411622) (lf 7969849200743446724620) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 6346382602072256233604) (lf 92368305192984) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 792726454291169416) (lf 9150638988642703196188) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535388872717) (lf 8634031101774372962380) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574799) (lf 936831192845123606) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7748434236364146507923) (lf 15436144742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446957) (lf 139649520484396) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134467) (lf 9372063014101892137072) (lf 14430134467) (lf 14430134467)) (node (lf 2007269) (lf 972870984980430890) (lf 2007269) (lf 2007269))) (node (node (lf 88521223397525) (lf 1116991671687872536) (lf 88521223397525) (lf 88521223397525)) (node (lf 104466155454634) (lf 123158187999296) (lf 104466155454634) (lf 104466155454634)) (node (lf 794709) (lf 7231979435594699227144) (lf 794709) (lf 794709)) (lf 3244315))) (node (node (node (lf 11074084997) (lf 3424613) (lf 11074084997) (lf 11074084997)) (node (lf 125906229502117) (lf 125354795368476) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007486173379) (lf 1080969471201968192) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454227497) (lf 6125012668180596998164) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1187979) (lf 125351036649483) (lf 1187979) (lf 1187979)) (node (lf 8633859947400709554314) (lf 131952670539816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062963875027648652) (lf 8265105231896812109908) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 140203907735759) (lf 7231979448788838760480) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 954862087049461892) (lf 126452897726536) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106114751766673) (lf 116560312827956) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106488855) (lf 7453115184498247565320) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144050661371723990) (lf 7969885257028256448574) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 6375596059) (lf 105557948629016) (lf 6375596059) (lf 6375596059)) (node (lf 140200686117023) (lf 17046683720) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332689952801) (lf 7674755336560062316552) (lf 53332689952801) (lf 53332689952801)) (lf 3326247))) (node (node (node (lf 1630343) (lf 3539307) (lf 1630343) (lf 1630343)) (node (lf 783718705347707014) (lf 1008892084880998428) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 48933166964745) (lf 1080976068271767624) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630363545429098538) (lf 7674755343157132083220) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1140957193) (lf 954848891969896476) (lf 1140957193) (lf 1140957193)) (node (lf 97318390243469) (lf 8412634124301227360296) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 8855491114249139077204) (lf 16040714443) (lf 16040714443)) (node (lf 62129856913457) (lf 747687705076613156) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18143619768329) (lf 756690501989793816) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170915) (lf 1035926877187407924) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882133) (lf 7305586267904576503816) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114775742) (lf 936856481612562500) (lf 17114775742) (lf 17114775742))) (node (node (lf 87046200935750735069642768) (lf 1035940071326973976) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115624206496) (lf 136353669906516) (lf 106115624206496) (lf 106115624206496)) (node (lf 15772475619) (lf 6493920523659648335884) (lf 15772475619) (lf 15772475619)) (lf 3391797)))) (node (node (node (node (lf 548899) (lf 3547567) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 1080989262411497496) (lf 11476967587) (lf 11476967587)) (node (lf 46734412161093) (lf 128658296356966) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273252903) (lf 7453205258689818394636) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1269899) (lf 3539321) (lf 1269899) (lf 1269899)) (node (lf 7046766629) (lf 8265105201110486532124) (lf 7046766629) (lf 7046766629)) (node (lf 15772262603) (lf 1080990361923141704) (lf 15772262603) (lf 15772262603)) (node (lf 16175177933) (lf 8781505945485701529622) (lf 16175177933) (lf 16175177933))) (node (node (lf 1204243) (lf 963869285364187188) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 102266124582956) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353681) (lf 8855473108646722584676) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023669) (lf 972868785957175334) (lf 2023669) (lf 2023669))) (node (node (lf 10537361555) (lf 1053934678895296536) (lf 10537361555) (lf 10537361555)) (node (lf 8120705049) (lf 117660227125306) (lf 8120705049) (lf 8120705049)) (node (lf 136904298930391) (lf 7231871349203642138632) (lf 136904298930391) (lf 136904298930391)) (lf 3211535))) (node (node (node (lf 1597603) (lf 3293521) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 8264952078723155656732) (lf 99517145063587) (lf 99517145063587)) (node (lf 1026937276495052932) (lf 9150539925943575281722) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129454243941) (lf 936825695286984716) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7527046286980775231620) (lf 196619) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1400875) (lf 98967321215016) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 8265105227498765598796) (lf 130306155323595) (lf 130306155323595)) (node (lf 110621361578709332567834670) (lf 6125039693076896153626) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 46732801155093) (lf 16107233392) (lf 46732801155093) (lf 46732801155093)) (node (lf 91882494582086001678942224) (lf 9150449846254446313516) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5704818709) (lf 1103463281961631756) (lf 5704818709) (lf 5704818709)) (node (lf 8523817079) (lf 7969849220534656024624) (lf 8523817079) (lf 8523817079))) (node (node (lf 720662262378037388) (lf 589848) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 855786745484361882) (lf 131954281152576) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 696349) (lf 855758702970912776) (lf 696349) (lf 696349)) (lf 3244321))) (node (node (node (lf 13221601413) (lf 3359079) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113757855906) (lf 136349911810076) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035941177349128326) (lf 8265096213702441074752) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642313) (lf 7010483405318030360596) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1695889) (lf 128651921014808) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 918826688061177896) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 8855446078252865290324) (lf 6376005711) (lf 6376005711)) (node (lf 131407411994799) (lf 8781505950983259668512) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 47830836387863) (lf 954875280517398604) (lf 47830836387863) (lf 47830836387863)) (node (lf 132504104607913) (lf 126455917625396) (lf 132504104607913) (lf 132504104607913)) (node (lf 119311441649815) (lf 5903624711100845686792) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712122612) (lf 909831585313407038) (lf 16712122612) (lf 16712122612))) (node (node (lf 10805829787) (lf 112155286896664) (lf 10805829787) (lf 10805829787)) (node (lf 1144019871287689390) (lf 125358016593996) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 15101264032) (lf 936823496263729160) (lf 15101264032) (lf 15101264032)) (lf 3309867))) (node (node (node (lf 79790579942186610048679940) (lf 3309935) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035923583015338118) (lf 7822338307344378200092) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 1080980466318344264) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307900334283) (lf 7010456384819777716246) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 3288473609) (lf 1026906486007955484) (lf 3288473609) (lf 3288473609)) (node (lf 792728653582860428) (lf 9150539916047970631720) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843434569) (lf 9372026969911710318676) (lf 62127843434569) (lf 62127843434569)) (node (lf 1657386792662138928) (lf 7969786163542802956324) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 48929945346057) (lf 837755296490422296) (lf 48929945346057) (lf 48929945346057)) (node (lf 837768498751226002) (lf 8265060178308352278580) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332287348761) (lf 675614717875765256) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195139) (lf 936857581124190278) (lf 3195139) (lf 3195139))) (node (node (lf 123705863954589) (lf 963886874261880856) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953452704) (lf 126458199326806) (lf 12953452704) (lf 12953452704)) (node (lf 15772442787) (lf 7453151215494289850380) (lf 15772442787) (lf 15772442787)) (lf 3178809)))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 1080992560946429976) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 131957099724906) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526567) (lf 738667311682322444) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 42334217805837) (lf 3359103) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727649128457) (lf 8486511165991677591580) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772246211) (lf 1117021358502264904) (lf 15772246211) (lf 15772246211)) (node (lf 15906480301) (lf 7969876227838769135638) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403094675) (lf 12885426187) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 116559775957036) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670224) (lf 9150666049822886068324) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023651) (lf 792726999885283370) (lf 2023651) (lf 2023651))) (node (node (lf 12550627475) (lf 864785690750451736) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 128655343566906) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570708) (lf 7969741112153366380552) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3326223))) (node (node (node (lf 1409359877) (lf 3342681) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436579) (lf 9371756723147742019612) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687899719) (lf 9150611983537613340730) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642343) (lf 1071933684510949388) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 647185) (lf 4832034827) (lf 647185) (lf 647185)) (node (lf 90068884532267569981440010) (lf 102265856147496) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323589) (lf 9150593979034708475980) (lf 130306155323589) (lf 130306155323589)) (node (lf 110621361574202983892762670) (lf 7305793443383040573466) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 117110136283283) (lf 105562444988480) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783085) (lf 9150539918246993887276) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098997070630109380) (lf 1103500667370799146) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8523800663) (lf 8781623053369664536624) (lf 8523800663) (lf 8523800663))) (node (node (lf 87971467526284) (lf 15033171992) (lf 87971467526284) (lf 87971467526284)) (node (lf 69823350956063) (lf 14227767368) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825364418639) (lf 7674728314962298044424) (lf 69825364418639) (lf 69825364418639)) (lf 3178789))) (node (node (node (lf 1105927) (lf 3228009) (lf 1105927) (lf 1105927)) (node (lf 56628003282983) (lf 7822284264148849655836) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120453701) (lf 9150593972437638709312) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751488355205487820840) (lf 7674728321559367811092) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1302663) (lf 136348502523928) (lf 1302663) (lf 1302663)) (node (lf 26941055082509) (lf 1026913080728682536) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 8634103163766457532500) (lf 7449731147) (lf 7449731147)) (node (lf 9372026984762366017742) (lf 7969885240535582031904) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10256777031044682629126) (lf 1053958870097805396) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8855301943827497320616) (lf 139650057355316) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 972895731106496662) (lf 7674512142180183867400) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1999084) (lf 972881980096708670) (lf 1999084) (lf 1999084))) (node (node (lf 12819095707) (lf 125351037042712) (lf 12819095707) (lf 12819095707)) (node (lf 1144019321196232862) (lf 136353133035596) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1859683) (lf 74773770780680) (lf 1859683) (lf 1859683)) (lf 3457325))) (node (node (node (lf 79791760605869320014209030) (lf 3441009) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 22542605918217) (lf 8486421093999130017820) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333810761) (lf 1053959967663112264) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407411765419) (lf 7231844335302459260950) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436219409) (lf 918826692289069096) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693858444) (lf 8855446054063609479208) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192777) (lf 8855464099248444571744) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107185) (lf 765703203097755686) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5972893717) (lf 1026906483658555416) (lf 5972893717) (lf 5972893717)) (node (lf 134152566751396) (lf 8265096207105371308084) (lf 134152566751396) (lf 134152566751396)) (node (lf 53332287332425) (lf 6125039683181291503624) (lf 53332287332425) (lf 53332287332425)) (node (lf 3350935) (lf 108858631241798) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454621) (lf 1053958868151468056) (lf 123708011454621) (lf 123708011454621)) (node (lf 13356277955) (lf 139652339056726) (lf 13356277955) (lf 13356277955)) (node (lf 1603338648727339044) (lf 666609717644263436) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3359035))))) (node (node (node (node (node (lf 286725) (lf 3162431) (lf 286725) (lf 286725)) (node (lf 1008911880453079184) (lf 1117010363385823256) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14161600707) (lf 136354475212896) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820260004) (lf 675616916899020812) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 92368171745412) (lf 3252619) (lf 92368171745412) (lf 92368171745412)) (node (lf 2751782921) (lf 8265096193911231774748) (lf 2751782921) (lf 2751782921)) (node (lf 1663051) (lf 1080987063388209224) (lf 1663051) (lf 1663051)) (node (lf 1062978719843958954) (lf 720658410730946582) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10805715081) (lf 11543085067) (lf 10805715081) (lf 10805715081)) (node (lf 7449485359) (lf 8855473075661373751336) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461298454544) (lf 9150621011627589025888) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1085498367919390896) (lf 891803991993270310) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 84628054144109948558278664) (lf 837761893560287256) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 4362510361) (lf 8486529193584326639668) (lf 4362510361) (lf 4362510361)) (node (lf 66526963769417) (lf 7969714090555602108424) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 972891875701358672) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335431) (lf 3457353) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 94568469331996) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 139654620758136) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805189808295) (lf 7969786150348663422988) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552868493) (lf 1105931) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318121808009) (lf 9150611967044938924060) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388921869) (lf 8265096220299510841420) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929871) (lf 891795196571336726) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14161207443) (lf 14362402902) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 128654404042796) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 9372063008604333998182) (lf 14295916739) (lf 14295916739)) (node (lf 1728691) (lf 7969876238833885413418) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 954862082686615576) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276715) (lf 112163071557696) (lf 105015911276715) (lf 105015911276715)) (node (lf 1720474) (lf 7305703361494888349704) (lf 1720474) (lf 1720474)) (lf 3326231))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (node (lf 125906229469349) (lf 116558702215196) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821735768226848774) (lf 954868679756546112) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273269289) (lf 7674521155976508391444) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 647199) (lf 117656804573208) (lf 647199) (lf 647199)) (node (lf 102816082649251) (lf 123156577386536) (lf 102816082649251) (lf 102816082649251)) (node (lf 936861435992506508) (lf 9150621000632472748108) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203907735783) (lf 972862188887408666) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 810733704834072708) (lf 116557561364552) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106114751766697) (lf 105565196386356) (lf 106114751766697) (lf 106114751766697)) (node (lf 1761367) (lf 5682227753418909384712) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 882809987549134910) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375612447) (lf 16643981336) (lf 6375612447) (lf 6375612447)) (node (lf 106115691405471) (lf 15704342600) (lf 106115691405471) (lf 106115691405471)) (node (lf 12913288357382309134366) (lf 891787499318853640) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3227943))) (node (node (node (lf 1122439) (lf 3441003) (lf 1122439) (lf 1122439)) (node (lf 10847144907794593103878) (lf 9150449837458353291292) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874311) (lf 1008918473160097864) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925227) (lf 7969885233938512265236) (lf 1925227) (lf 1925227))) (node (node (lf 1695919) (lf 10470088732) (lf 1695919) (lf 1695919)) (node (lf 130304007577771) (lf 1144006672785145896) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448519) (lf 8855473099850629562452) (lf 14027448519) (lf 14027448519)) (node (lf 9372022478413690945710) (lf 972865487422292000) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 18143619768341) (lf 1080989263955099748) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466419) (lf 954862082686779444) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 6124994647185017716744) (lf 1777753) (lf 1777753)) (node (lf 140204310388927) (lf 891820485338775620) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 53330676293661) (lf 963882476215304216) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362477601) (lf 126458065109076) (lf 4362477601) (lf 4362477601)) (node (lf 15772459235) (lf 6051198665889813790732) (lf 15772459235) (lf 15772459235)) (lf 3260721)))) (node (node (node (node (lf 548875) (lf 3350935) (lf 548875) (lf 548875)) (node (lf 2885984291) (lf 1117015860944044056) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 131956697071716) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 6125039685380314759180) (lf 1892455) (lf 1892455))) (node (node (lf 352267) (lf 3449251) (lf 352267) (lf 352267)) (node (lf 26940786647049) (lf 8855392004271011168284) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206509478091) (lf 1080989262411497544) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726093) (lf 7969849206241004863510) (lf 15906726093) (lf 15906726093))) (node (node (lf 14027071633) (lf 12080734260) (lf 14027071633) (lf 14027071633)) (node (lf 4228243495) (lf 98967589650476) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353741) (lf 9371999954911015813216) (lf 132506252353741) (lf 132506252353741)) (node (lf 974899) (lf 936839988938145830) (lf 974899) (lf 974899))) (node (node (lf 102815008792731) (lf 1008898681950502936) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120606745) (lf 12482838586) (lf 8120606745) (lf 8120606745)) (node (lf 103972048137830297584074776) (lf 738665112659066888) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3195149) (lf 1071975465952804952) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3178833) (lf 1597579) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 810733699665920028) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026937276964839618) (lf 8412670162993851039802) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1108012517094375590) (lf 7674728317161321299980) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7526974222789667537028) (lf 98965106622488) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 92919873962120) (lf 9371999917527620468764) (lf 92919873962120) (lf 92919873962120)) (node (lf 5167947789) (lf 8855392030659290234956) (lf 5167947789) (lf 5167947789)) (node (lf 69826438324327) (lf 972859989193064470) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1220629) (lf 15435874315) (lf 1220629) (lf 1220629)) (node (lf 62125695672337) (lf 7822284272944942678060) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134419) (lf 1103464381204840456) (lf 14430134419) (lf 14430134419)) (node (lf 2007253) (lf 93465468452906) (lf 2007253) (lf 2007253))) (node (node (lf 88521223397517) (lf 1144013269854748696) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466155454618) (lf 125357211287616) (lf 104466155454618) (lf 104466155454618)) (node (lf 794701) (lf 7305766411889671651336) (lf 794701) (lf 794701)) (lf 3326235))) (node (node (node (lf 13221568645) (lf 3457381) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565637) (lf 126454307012636) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023044291) (lf 1116998268757803072) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738633) (lf 7010456383720266088468) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187975) (lf 125353654517784) (lf 1187975) (lf 1187975)) (node (lf 8633913991695816810634) (lf 136350717116456) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1695823) (lf 8634040113371674230868) (lf 1695823) (lf 1695823)) (node (lf 140203907735727) (lf 7674701306558673305632) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 954862087519248516) (lf 131950455947336) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 132504104607917) (lf 117659824472116) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232641372183) (lf 7674476113383164837896) (lf 52232641372183) (lf 52232641372183)) (node (lf 2039929) (lf 891817186803892286) (lf 2039929) (lf 2039929))) (node (node (lf 4228112407) (lf 1008911876090232856) (lf 4228112407) (lf 4228112407)) (node (lf 140200551866543) (lf 116561923440716) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332287299617) (lf 909801898499457032) (lf 53332287299617) (lf 53332287299617)) (lf 3162411))) (node (node (node (lf 1122313) (lf 3162479) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 1035913683047874588) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259986953) (lf 1117004865827602504) (lf 57729259986953) (lf 57729259986953)) (node (lf 1630363545428901930) (lf 936830093333495828) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 2214731789) (lf 954848892238331932) (lf 2214731789) (lf 2214731789)) (node (lf 130304007577765) (lf 8633995053186144632872) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 9150639019429028773972) (lf 16040714439) (lf 16040714439)) (node (lf 62129856716849) (lf 7969759141945038684196) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214797335) (lf 774704900767711256) (lf 2214797335) (lf 2214797335)) (node (lf 12148170899) (lf 1080962874132201524) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603545) (lf 7674521149379438624776) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114710206) (lf 972885278631592004) (lf 17114710206) (lf 17114710206))) (node (node (lf 87046201075363972919787536) (lf 1053954470104891416) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12953567408) (lf 139652204838996) (lf 12953567408) (lf 12953567408)) (node (lf 15504007363) (lf 7010429357724455305228) (lf 15504007363) (lf 15504007363)) (lf 3424565)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 1117018059967332376) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 131956831289446) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808136231) (lf 7969714092754625363980) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1400971) (lf 3187075) (lf 1400971) (lf 1400971)) (node (lf 57727112224777) (lf 8634040082585348653084) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893198019) (lf 1117019159478976584) (lf 13893198019) (lf 13893198019)) (node (lf 16175177901) (lf 7305793441184017317910) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675923) (lf 1116991672695062580) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 105564659515436) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898670284) (lf 9150621013826612281444) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2007267) (lf 91266445197350) (lf 2007267) (lf 2007267))) (node (node (lf 12550643867) (lf 1080956277062172696) (lf 12550643867) (lf 12550643867)) (node (lf 8120508441) (lf 123157785346106) (lf 8120508441) (lf 8120508441)) (node (lf 136904298930389) (lf 7305658325498614562824) (lf 136904298930389) (lf 136904298930389)) (lf 3244303))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905424130211) (lf 8412526031313100505116) (lf 125905424130211) (lf 125905424130211)) (node (lf 8412670172895966150788) (lf 8486511182484352008250) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755045) (lf 8781587004781436207116) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 139275) (lf 1138712) (lf 139275) (lf 139275)) (node (lf 58827831877675) (lf 810740296735686696) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082829) (lf 8412724216084984234060) (lf 114912724082829) (lf 114912724082829)) (node (lf 110620845065368920025317422) (lf 7010483408616565243930) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46732801187861) (lf 16644104312) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494649641645491159056) (lf 1008900880974020652) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 12544182333624451366932) (lf 1103469879702585366) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8121147495) (lf 7969930285327948841008) (lf 8121147495) (lf 8121147495))) (node (node (lf 87971467575444) (lf 13690830872) (lf 87971467575444) (lf 87971467575444)) (node (lf 1564735) (lf 136352327729216) (lf 1564735) (lf 1564735)) (node (lf 630813) (lf 8781505937789120135176) (lf 630813) (lf 630813)) (lf 3277089))) (node (node (node (lf 11074183301) (lf 3424615) (lf 11074183301) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 139648446742556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575395639430) (lf 8412670166292385923136) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642281) (lf 7453205263087864905748) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1302667) (lf 131950455947288) (lf 1302667) (lf 1302667)) (node (lf 26941055131685) (lf 954855485617012776) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 9150593983432754987092) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485263) (lf 7305793446681575456800) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10256524826167014998022) (lf 1080976068271767559) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 132503030800529) (lf 128654940913716) (lf 132503030800529) (lf 132503030800529)) (node (lf 118211661586583) (lf 7010429355525432049672) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905708437720) (lf 7969930293024530235454) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10805829783) (lf 116553870278680) (lf 10805829783) (lf 10805829783)) (node (lf 1144019871287689374) (lf 126457528238156) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15101198496) (lf 8781587002582412951560) (lf 15101198496) (lf 15101198496)) (lf 3375405))) (node (node (node (lf 79791760533807327459983364) (lf 3342703) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 7896125283639350624284) (lf 1384489) (lf 1384489)) (node (lf 57730333745221) (lf 1117009263874179144) (lf 57730333745221) (lf 57730333745221)) (node (lf 130307900137643) (lf 693636812295585814) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 5435957257) (lf 1053928083772227612) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693907620) (lf 8412679160297501147176) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750395977) (lf 9372062998708729348180) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657386792661942320) (lf 792723701350400036) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5972893719) (lf 864776894657298456) (lf 5972893719) (lf 5972893719)) (node (lf 1482805) (lf 8412634130898297126964) (lf 1482805) (lf 1482805)) (node (lf 66526426882121) (lf 8781325793804024987656) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227907) (lf 8781587036667273412678) (lf 3227907) (lf 3227907))) (node (node (lf 123708011454623) (lf 1008922871206674456) (lf 123708011454623) (lf 123708011454623)) (node (lf 4765294659) (lf 128657222615126) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 7674512144379207122956) (lf 1876069) (lf 1876069)) (lf 3227961)))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 1117021358502264856) (lf 15235080355) (lf 15235080355)) (node (lf 97926681079912863791333380) (lf 136355146301546) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 127008828350631) (lf 7231889365801174908940) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7046766601) (lf 8634085118581622439964) (lf 7046766601) (lf 7046766601)) (node (lf 8634004080183119200394) (lf 1144042956669141064) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855504637150434525356) (lf 882787997316579350) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013707411) (lf 12886040640) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 117659287601196) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898653840) (lf 9372063007504822370404) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2023635) (lf 7231979454286396899370) (lf 2023635) (lf 2023635))) (node (node (lf 6862900449933387776138) (lf 1026915279751708696) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576050203) (lf 131953878499386) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354006221012) (lf 747672311913824264) (lf 136354006221012) (lf 136354006221012)) (lf 3162391))) (node (node (node (lf 2483101701) (lf 3162463) (lf 2483101701) (lf 2483101701)) (node (lf 99517413531813) (lf 102265050841116) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687883331) (lf 8855473085556978401338) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129454243913) (lf 5903633724897170210836) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 385035) (lf 9328721944) (lf 385035) (lf 385035)) (node (lf 102816082665643) (lf 105564391079976) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724033677) (lf 9371954907919625748556) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192090855) (lf 882790196339834906) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 99516339626117) (lf 954868683179196480) (lf 99516339626117) (lf 99516339626117)) (node (lf 132503030849709) (lf 9150593961442522431532) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098997070630109332) (lf 134703328591940) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7986798679) (lf 7305793463174249873470) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302559) (lf 15301640216) (lf 1302559) (lf 1302559)) (node (lf 11732417495893935505438) (lf 14362001480) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 69825364418591) (lf 7969876220142187741192) (lf 69825364418591) (lf 69825364418591)) (lf 3195173))) (node (node (node (lf 73735) (lf 3309929) (lf 73735) (lf 73735)) (node (lf 10846892702916925472774) (lf 8265006121918684200988) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 48933166964805) (lf 9371954901322555981888) (lf 48933166964805) (lf 48933166964805)) (node (lf 108807456308923179341512744) (lf 7969876226739257507860) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1433735) (lf 136348770959384) (lf 1433735) (lf 1433735)) (node (lf 1351106279510458404) (lf 1035920280117641256) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989319) (lf 8855464092651374805076) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762366017710) (lf 891800693458386976) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 86871553228934) (lf 1117009264881107028) (lf 86871553228934) (lf 86871553228934)) (node (lf 8855234388183685070992) (lf 864790089333997620) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1108004270019068054) (lf 7969660047360073564168) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2089087) (lf 8781623061066245931070) (lf 2089087) (lf 2089087))) (node (node (lf 12819095703) (lf 128649974579224) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 139651667968076) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 1071931485487693832) (lf 6913040483) (lf 6913040483)) (lf 3522861))) (node (node (node (lf 92918464454789) (lf 3457393) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727112241189) (lf 8633995046589074866204) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852041) (lf 1117010363385823304) (lf 48933703852041) (lf 48933703852041)) (node (lf 129207851638955) (lf 7305631311597431685142) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 9731940489) (lf 1080956277062172679) (lf 9731940489) (lf 9731940489)) (node (lf 1433647) (lf 9150593959243499175976) (lf 1433647) (lf 1433647)) (node (lf 62127843385361) (lf 9150612004428334268512) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507191877809) (lf 7969786164642314584102) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214797321) (lf 1035913683047514136) (lf 2214797321) (lf 2214797321)) (node (lf 134152566751380) (lf 8412670159695316156468) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526963769429) (lf 7010483398720960593928) (lf 66526963769429) (lf 66526963769429)) (node (lf 3482023) (lf 1071965570348073030) (lf 3482023) (lf 3482023))) (node (node (lf 123708011454609) (lf 1080980466318344216) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624713411) (lf 125359358771296) (lf 13624713411) (lf 13624713411)) (node (lf 1603336999258325028) (lf 8781316788803793485836) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391803))))) (node (node (node (node (node (lf 548869) (lf 3244351) (lf 548869) (lf 548869)) (node (lf 1008911880453062800) (lf 1144031961552699416) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15235342531) (lf 139653010145376) (lf 15235342531) (lf 15235342531)) (node (lf 1099004218327990436) (lf 6125012663782550487052) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 92368641532038) (lf 3375481) (lf 92368641532038) (lf 92368641532038)) (node (lf 7046766631) (lf 8412670146501176623132) (lf 7046766631) (lf 7046766631)) (node (lf 12175328513094792527882) (lf 1117015860944044104) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1071985919098699946) (lf 747680008495218710) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 11879456905) (lf 864785690750451719) (lf 11879456905) (lf 11879456905)) (node (lf 3154468903) (lf 9150620980841263448104) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 9371981940512506298464) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507124760752) (lf 891803992664358950) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1269787) (lf 92363808899096) (lf 1269787) (lf 1269787)) (node (lf 8120705077) (lf 8855464075059188760628) (lf 8120705077) (lf 8120705077)) (node (lf 53332287234073) (lf 720650714149552136) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260681) (lf 8781623070961850581072) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3490121) (lf 1597575) (lf 1597575)) (node (lf 55528357404707) (lf 7822194192156302082076) (lf 55528357404707) (lf 55528357404707)) (node (lf 117111747289221) (lf 7822338323837052616762) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720846534) (lf 792710507210866700) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 112711552835717) (lf 85770966892568) (lf 112711552835717) (lf 112711552835717)) (node (lf 792726454291169416) (lf 8634112140179386712092) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 42336231399437) (lf 8412670172889455689804) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929839) (lf 7674755344256643710998) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12013756563) (lf 15033491552) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 131952938975276) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 9150666053121420951658) (lf 14295916691) (lf 14295916691)) (node (lf 1108019663920054450) (lf 882798992432857130) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143888187405) (lf 1008905279020367896) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276699) (lf 116561118134336) (lf 105015911276699) (lf 105015911276699)) (node (lf 1654938) (lf 7969786148149640167432) (lf 1654938) (lf 1654938)) (lf 3490073))) (node (node (node (lf 9463472261) (lf 3375461) (lf 9463472261) (lf 9463472261)) (node (lf 125905424130181) (lf 117658213859356) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217821735768159698950) (lf 1008911876090298432) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642341) (lf 7969669061156398088212) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 647215) (lf 123154362794008) (lf 647215) (lf 647215)) (node (lf 129205167022243) (lf 125355600674856) (lf 129205167022243) (lf 129205167022243)) (node (lf 1062963875027697804) (lf 9150639015030982262860) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507192058063) (lf 747685506053357600) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 954848892909928580) (lf 117656804573256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 97318390276241) (lf 12080185396) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232775721031) (lf 6124949611188743929864) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783959) (lf 8781532989073698357310) (lf 17114783959) (lf 17114783959))) (node (node (lf 2080595991) (lf 17046683672) (lf 2080595991) (lf 2080595991)) (node (lf 140200686117051) (lf 16107044936) (lf 140200686117051) (lf 140200686117051)) (node (lf 1843297) (lf 891787499989942280) (lf 1843297) (lf 1843297)) (lf 3260711))) (node (node (node (lf 1237127) (lf 3457387) (lf 1237127) (lf 1237127)) (node (lf 127004935774371) (lf 918820090991411228) (lf 127004935774371) (lf 127004935774371)) (node (lf 44535120453641) (lf 1026932871938015304) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076604459) (lf 891794096388620308) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7600842271574581133446) (lf 85770967253020) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 95119232770189) (lf 7822338313941447966760) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 9150621005030519259220) (lf 16040730831) (lf 16040730831)) (node (lf 1974385) (lf 1071944679627227168) (lf 1974385) (lf 1974385))) (node (node (lf 13745439023113) (lf 1080990363466727526) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959857203) (lf 1008905279020531764) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 7010438362724686807048) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114775790) (lf 909834883848290372) (lf 17114775790) (lf 17114775790))) (node (node (lf 53330676293657) (lf 1008918473160097816) (lf 53330676293657) (lf 53330676293657)) (node (lf 1441187619047604256) (lf 128657088397396) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789635) (lf 6124985642184786214924) (lf 15369789635) (lf 15369789635)) (lf 3309873)))) (node (node (node (node (lf 286739) (lf 3473729) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 1035953265466703896) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 136354743648356) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 7010483400919983849484) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 614411) (lf 3473785) (lf 614411) (lf 614411)) (node (lf 57727649128485) (lf 9150539909450900865052) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758980291) (lf 1117018059967332424) (lf 13758980291) (lf 13758980291)) (node (lf 15906726061) (lf 855766398881218582) (lf 15906726061) (lf 15906726061))) (node (node (lf 14027202705) (lf 98965375221812) (lf 14027202705) (lf 14027202705)) (node (lf 7449468967) (lf 7822230229749414133804) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 9150666047623862812768) (lf 123709085556881) (lf 123709085556881)) (node (lf 811059) (lf 8781587019075087368230) (lf 811059) (lf 811059))) (node (node (lf 10671595675) (lf 1026913080728420376) (lf 10671595675) (lf 10671595675)) (node (lf 4362412057) (lf 112162668904506) (lf 4362412057) (lf 4362412057)) (node (lf 123709622509781) (lf 6272640657369000624136) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244301) (lf 130849266532446) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3211601) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 7527082315773431414812) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 954875284410613892) (lf 8486457139288823463994) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1108016365720617126) (lf 882782499758440460) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7527046280383705464964) (lf 98959536357387) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96768366002312) (lf 94569274638376) (lf 96768366002312) (lf 96768366002312)) (node (lf 12248998395249496195084) (lf 9150539935839179931724) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 61030076833871) (lf 972859989864153110) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 29139004497941) (lf 15704580202) (lf 29139004497941) (lf 29139004497941)) (node (lf 91880723694654925561987088) (lf 8265006130714777223212) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728707) (lf 1103469878763061256) (lf 1728707) (lf 1728707)) (node (lf 2007221) (lf 1071950177185366058) (lf 2007221) (lf 2007221))) (node (node (lf 86322065875085) (lf 12482723864) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466155389082) (lf 126456722931776) (lf 104466155389082) (lf 104466155389082)) (node (lf 794653) (lf 7674701293364533772296) (lf 794653) (lf 794653)) (lf 3178785))) (node (node (node (lf 10000375941) (lf 3506533) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436549) (lf 128653330300956) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023109831) (lf 7822338327135587500096) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738601) (lf 7969687075554907602964) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1302673) (lf 126452897726488) (lf 1302673) (lf 1302673)) (node (lf 8633913990596238000266) (lf 139649252048936) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465227) (lf 9150548947436481200212) (lf 5436465227) (lf 5436465227)) (node (lf 140203773485287) (lf 7969849211738563002400) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1237015) (lf 136348770959432) (lf 1237015) (lf 1237015)) (node (lf 132503030833297) (lf 123157382692916) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441748167) (lf 630578721601978376) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121032793) (lf 8781541996272953114686) (lf 8121032793) (lf 8121032793))) (node (node (lf 6375596055) (lf 1035933474257109016) (lf 6375596055) (lf 6375596055)) (node (lf 140200551866527) (lf 117661435084876) (lf 140200551866527) (lf 140200551866527)) (node (lf 123709622460577) (lf 7969930263337716285448) (lf 123709622460577) (lf 123709622460577)) (lf 3195179))) (node (node (node (lf 40133852209157) (lf 3260783) (lf 40133852209157) (lf 40133852209157)) (node (lf 1035920284480454790) (lf 1053928081825792028) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 48933703852101) (lf 1008922871206674504) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630361895557480490) (lf 972858889681436692) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5435957261) (lf 1008892087498440732) (lf 5435957261) (lf 5435957261)) (node (lf 130304007577741) (lf 8855355982071061905448) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071971074416656582) (lf 9371999948313946046548) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129454063665) (lf 765702103586127908) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 48930482233367) (lf 810733698323546136) (lf 48930482233367) (lf 48930482233367)) (node (lf 12550824099) (lf 1116991671688036404) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348809) (lf 7969669054559328321544) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204243271870) (lf 1071964470836527172) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 87046201075363972785569808) (lf 1080976068271767576) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12953567392) (lf 123159664394326) (lf 12953567392) (lf 12953567392)) (node (lf 15504007331) (lf 7231790286609372577804) (lf 15504007331) (lf 15504007331)) (lf 3473717)))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 1144039658134208536) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 136354877866086) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 720652913172807692) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1663115) (lf 3219847) (lf 1663115) (lf 1663115)) (node (lf 3288670217) (lf 9150548916650155622428) (lf 3288670217) (lf 3288670217)) (node (lf 129206509461699) (lf 1144040757645852744) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906676941) (lf 7453367393773962166294) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812127763) (lf 12885426183) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 11543314476) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322190992) (lf 8855491123045232099428) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007251) (lf 1071947978162110502) (lf 2007251) (lf 2007251))) (node (node (lf 10671579283) (lf 1116985074618007576) (lf 10671579283) (lf 10671579283)) (node (lf 1405158271601672216) (lf 125356808634426) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 1117015867454570708) (lf 7453232278088559411208) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3260687))) (node (node (node (lf 1089541) (lf 3490133) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 8633886960198017777692) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026937276964839556) (lf 8855446063959214129210) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 57731273498697) (lf 972854491634925580) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 253969) (lf 105557411430411) (lf 253969) (lf 253969)) (node (lf 90067113590792198824411146) (lf 7822230227550390878248) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871749) (lf 8486511192379956658252) (lf 130305886871749) (lf 130305886871749)) (node (lf 110621361578709332567638062) (lf 7969714100451206758426) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 99516339626131) (lf 16644137080) (lf 99516339626131) (lf 99516339626131)) (node (lf 91882494649641645356941328) (lf 7822338316140471222316) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 119311307530389) (lf 134700912672800) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147479) (lf 936845486496284720) (lf 8121147479) (lf 8121147479))) (node (node (lf 87971467575436) (lf 14227767320) (lf 87971467575436) (lf 87971467575436)) (node (lf 35738356244511) (lf 139650862661696) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825498701911) (lf 7305793433487435923464) (lf 69825498701911) (lf 69825498701911)) (lf 3293473))) (node (node (node (lf 13221666949) (lf 3457383) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 864776895194464284) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575865442438) (lf 8634031095177303195712) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 62129453998121) (lf 7969714097152671875092) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1433739) (lf 131948911722507) (lf 1433739) (lf 1433739)) (node (lf 26941055131661) (lf 963862685005971496) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 9371954912317672259668) (lf 5302214727) (lf 5302214727)) (node (lf 140203773485231) (lf 7969876233336327274528) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84023517438318590189256710) (lf 1008922874092453972) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607889) (lf 131953475846196) (lf 132504104607889) (lf 132504104607889)) (node (lf 135804116066455) (lf 7231790284410349322248) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712106200) (lf 936853183077679166) (lf 16712106200) (lf 16712106200))) (node (node (lf 12819112095) (lf 117653516124184) (lf 12819112095) (lf 12819112095)) (node (lf 9371810785588751483038) (lf 128656551526476) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123709555343520) (lf 972852292611670024) (lf 123709555343520) (lf 123709555343520)) (lf 3391789))) (node (node (node (lf 79791760605864921497911300) (lf 3375473) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 8265060165114212745244) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166948361) (lf 1008923970718318664) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411962059) (lf 6125039690877872898070) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288604689) (lf 1116978478555529244) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693907596) (lf 9150548923247225389096) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843418185) (lf 9150593984532266614870) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792259289136) (lf 7969876235535350530084) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 2214797333) (lf 85766739034136) (lf 2214797333) (lf 2214797333)) (node (lf 1387137825643986964) (lf 8633995059783214399540) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106505241) (lf 5903651732698609958920) (lf 48934106505241) (lf 48934106505241)) (node (lf 3252619) (lf 972886377472131142) (lf 3252619) (lf 3252619))) (node (node (lf 106113677893777) (lf 1026937269984591896) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033730115) (lf 131955757547606) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 7969660049559096819724) (lf 57731139018789) (lf 57731139018789)) (lf 3277113)))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 1117024657037197336) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289283) (lf 139653681234026) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941383) (lf 7674611223571009454092) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81000833945388945089052676) (lf 3408255) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318121824421) (lf 8855446047466539712540) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679437) (lf 1117024657037197384) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 7674737329858134196246) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 1105992) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 123156845821996) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 8855491124144743727206) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 7969849217236121141290) (lf 2023603) (lf 2023603))) (node (node (lf 1286173) (lf 1116987273641295896) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629418) (lf 136351925076026) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136354476007638) (lf 8781397851398063046664) (lf 136354476007638) (lf 136354476007638)) (lf 3227927))) (node (node (node (lf 4630585349) (lf 3277151) (lf 4630585349) (lf 4630585349)) (node (lf 95119098552453) (lf 105563585773596) (lf 95119098552453) (lf 95119098552453)) (node (lf 98530627489893313900199942) (lf 9150620990736868098106) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243881) (lf 7010438369321756573716) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 647179) (lf 112159246352408) (lf 647179) (lf 647179)) (node (lf 129204361732267) (lf 11274879016) (lf 129204361732267) (lf 129204361732267)) (node (lf 130306155323533) (lf 8634103159368411021388) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203907735787) (lf 891797395594592282) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108525670533) (lf 1008911876090232839) (lf 117108525670533) (lf 117108525670533)) (node (lf 106114751783081) (lf 9150611975841031946284) (lf 106114751783081) (lf 106114751783081)) (node (lf 9002984002601856041108) (lf 1103500669920936016) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114800375) (lf 7674728344649111994430) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214846491) (lf 15435874328) (lf 2214846491) (lf 2214846491)) (node (lf 11732696719620923834398) (lf 15033172040) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 12913153249393488019486) (lf 882780300735184904) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3227941))) (node (node (node (lf 188423) (lf 3342697) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 8412580074508629049372) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 8486529200181396406336) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751456828358694338600) (lf 882786897133862932) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1695879) (lf 139647037456408) (lf 1695879) (lf 1695879)) (node (lf 1351104630041640972) (lf 1053934678895558696) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731143) (lf 9150611997831264501844) (lf 7449731143) (lf 7449731143)) (node (lf 8855513644349823500462) (lf 891800694129475616) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 963857191810515078) (lf 1117010364392734806) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8855301943827497320592) (lf 7822284277342989189172) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9076770979996205891734) (lf 666607518621007880) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826438225983) (lf 1071961172301643838) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1318945) (lf 131948912115736) (lf 1318945) (lf 1318945)) (node (lf 4362592305) (lf 117661971955796) (lf 4362592305) (lf 4362592305)) (node (lf 7181475939) (lf 5534689831825006821388) (lf 7181475939) (lf 7181475939)) (lf 3178801))) (node (node (node (lf 756683911430455428) (lf 3482023) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288670247) (lf 8855355975473992138780) (lf 3288670247) (lf 3288670247)) (node (lf 57729796874249) (lf 1026943867054456904) (lf 57729796874249) (lf 57729796874249)) (node (lf 1071986469458690250) (lf 7674566193072293806102) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10805715085) (lf 1080956277062172683) (lf 10805715085) (lf 10805715085)) (node (lf 3288719403) (lf 8486529186987256873000) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 9371972933313251541088) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507057660081) (lf 792724800862027814) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 48930482233353) (lf 1053928081825431576) (lf 48930482233353) (lf 48930482233353)) (node (lf 1098977826827436180) (lf 8634031088580233429044) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426865737) (lf 7231844327605877866504) (lf 66526426865737) (lf 66526426865737)) (node (lf 3514795) (lf 1071965570348154950) (lf 3514795) (lf 3514795))) (node (node (lf 864779649745649808) (lf 1117009263874179096) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14161584323) (lf 126458870415456) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727093284) (lf 7231799293808627335180) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3440955))))))
set_option maxRecDepth 524288 in
private def p35520 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1162813c281204d439e8258806a13f14a42d4480b9082202a813c0f321451f1618680610392427c3e29026a1cb0c340e4839d204e0f043e2c7c5110a201a871c031003610ca041c04b01054386151810b00d2021a86fc1d501cd43761088254a0c311948304faf812a3eba86dc04d1f7109960308264a1b318f428e479780963ee2064c7970191434e08784e501cd1e4602e80c900ba1e4444a878121a601ca86bc6ed0a01435608181baa1a709d413550d190321e02867c5050b5a1402866d08b03d9410e82180c8a1970c1c81350c9821e431a414c81b112e20a2863c0950626039a862c05d01921e4444a878100ee001412c50c3869e039a860c10b040117163af85c4a09303248248156a17f163c21750bd80d20c5407350bb8392022c08b906aa1731a8464e50ab81e6135c85550b5899e01741fc90b4a16f017485ac46708811e563ca80c8a16720b428047958f2a1e1403b479b8f360322858c75f078142be02e816b02ad42b62e58fcaa1570a6c236877780ba1dda854c7910191429e0648791112a42963ef83e50669096612c825ea14705c43e448839132220c3884abb87722aea850c05d04f600f4039509f873a0ef284ec7850fc5426e0b580f105020c043e4509980ba00fc23c8074a12f0f8c19a509587c20efa81ac5cb0a091f2602e905310821f2412e800f000a40d2829c05d0f121e8c8295043a086098a404c87110111e4e82587aa8ee7005406487930ee51f4e42087d2902f221440b4823901a208a7e5c0c90a0a3f2c3c8509386321c02848d06f03d11e3e3c2878ea11f045c0aa42b7873a0ada80cc0692031423604682b68ffb22643fe508ba0961eca823c09102020bac82347798ef220d2844c31504d5406618a90189117223444547998f320322843c367074142165f385ab1801420e0fd83f0a103076c1ed507f93820e345aa507da03e0fca83dc04701fa3f4a80fc0ff203d41e60258084a0ef139c0735075809202123e6c8950f9941ce107861504c941c644287c4a0df1ecc3c2c8850f0941b60b581e8a0d7017c064904902b51fee44e87faa0d304342e78204a0cf038c1ed50658f9e1f84199478d912e1e32831d0230665416e7d08846a05f1c448178846a08f01440555043a08e1f12554c1fb07e51f06030905a8ef71a8c554477981921dec3cd47718f821f243b887790f022084821481d8f2a03223bbc0c90f221e543b887770f022074821d04300ed418606484410f2a417e442881ca0bb1f244208820a0b7083c12f4c3d856a30f282cc3f90a9a111a82bc171204141560248fd48f3f017c079829702e203243c887950ee21ddc3c0879f20a701cc00181548fc3225c3f05051812e413e27180e6a09b41240645045a08a0322825c8850f3d41263cf9047910a1e52822c7971fba05523f3c7790fcd410e0038440a03f02440d8901e8f3b22543ce504180be00f4078816b204301cc06490210f0140c681887c0a07f071c0aa503d87ca0cba81dc8950f8101fe032807e8f53225c3d44819912a20623c9c8970f2507ae3d781eaa073023417f83e501ee07a406490210f5d40de08c815c8f431e8443887c6a06b055403990338f3a40c644a8780a05f2274440502d8ef21f22815c1fb0ba940a644f88639132218a12cc7c901921de43cc425384a6007412c5027841e0972812c32f204703243ef9021912a1e4280fc04f0155407606883daa03701a41909019842209aa042c065010921f60348321042209b23bec77d10f9405e39987631f473e8c3a84fbd809a3ef21eac24506f50f4e1ea80e107a51d5639685910ea9405610d821d0e4d404e396875aa023028c265500f8e6a19043a847eb91321faa806cfd700693dd6354843b1ee9402e3948754a013144438247a78e7e1da23bfc77f0f4d401e39487410ea540161d683af06de0b2a3f6c88d0fd9400e1f8900186ae0d0c0734fff814607e40db4ffd84420c7c1654ffb83ee028c0db4ff98e2a1d6a7fbc31d05913fd618d82ca91371a3424984c28a3b1d84378889b113a21da28ac51501a614727f9c72b0a753fc600d8031085d085610a821307613fbe1d683b1012a084c18e82ca9fdb0f1c1d6437b8e5e0dea7f5cfeb1b9e11946e14feb9fc6374c2348dc09fd30ccc7f3c7c1112a1f7a402c89510093f9606980e304013f8e23d84631b8d3f8603584530e9211427efc81f1fbb21c43d04fdb86d20dea7ecc0d901be00d27ebc215042e1c9a2adc7490ab601ac27484529cdf01ac27484508103019408680809ccf1c6c390855c9c9339bc724854b1ccd3f560828fd380ca020241ec8951079081e08c81468407081c06782028eaf1ca43ab4fd18e521cfc3aa408380ca041c15280829f9f042c1af4fcd90323f2e44a882c9f930c6437145618ac21c742ad4fc78e5e09143054fc58aba156c3a48fc389ca3f0603583fb08a53efe272851a9f7b019408480829f77019427284529f73019408480809f6f13942284fb58a5614b4392871706f63ece127823b00693ec638b875a9f5f0c7c1664fad84320b227d5c889109322644244fa98e2e3e9e34d875a9f4b188c7cc4fa3910e3e8644e889a9f3f1c8438e862d0c4e0c8c1354f9d8a4a149c01a4f9b86561bda7ccc219063609ca7cbcf97177a16145f74f978ae215d45df4f9586560b727c9c4f709f632ea7c8c43b0905) (ReplayFast.packedGroup 6 0x17a42f38034a373148c2d150c38e3a168a19ec33d218546de0f985d4a36b1b3436580e703e6144c2ea41f98d9a039a0f9c1f903e6039a8d9c14106fd46be24991af0b4546c619286dea35f1c5c87851ad869a0fca8d5c2c30d0146a6395875aa34f0b0c1d551a586d20eaa8d1c213059546860a08380a33f222c432519d868a0fb28cdc5df0cdd46660a0853ca32f1a3c3ad5081863a0ea48404eb980c2208482f902d103a002c12f4e8f811e136c4224e75812203fc07343c1873a0f02739ce73038e3a3a739ce751ce6073c75c4e75839a07240e88e749d1f072c0e48e8ea32b0fe423691938882464686880769fbf017c2a6887f1fbe056a8c7c30307c60ef28c6c03f01e60a6c23c8076a31717ac33f518986060f8c3cc880b0779461e8688074a30b011c056518386321bf427386de9cab048472a518183b204840ce517f8d3613228bec6e90c1e1ad28bdc7470ed145e60938369033945de0e68154a2eb14a42d151738236074c0d5819c84a7094c12a836b06f945c623d874f0cc143be34590eea2df067409485a2a0cb0b541069064a2db0d7407285188fa30c1c107839d0fa145ae389875aa1e715142e145f38be643ca8b4c6190c3e1c9a8b3c407080a1c9a8b2c1071fc5458e818825ea11f423c3d0825ca2c30a14865515f89ca114a8aec5210a75443e177910e8fa31f4415d515b8d961d9a8acc3e12121455e38d8752a2ab13b4229515380ce077407351518e8e1daa8a7c68d0d0945362f28602a29700647e95117860e083c04680610f321f4c88b514984ea01fa86fc06721bd451e37f875aa28b0bb43ad514383ae07fa8a0c3c501cd44fe0a3814d023a0dea89ec1071fa544ee1fa843e8d831b0407351398a8a057a89bc6930eb51ec608c815e8f1b1e343d85135a17610ca899ce552263006c7e9512f8072068c848512d84be004c220512b87f61142894c3010c221bac35a51278d121a12885d10b219544961b3839ea24710cc34b84c6a243139428b511f87f610ba88ec0330861446e394875a9fd30c0430886eb1fd2097a859c54d02b507ae42281ea8f272114859418982ae1e4c0c45111a2220f4288cc3fb08b1445e15d839b07a144563068458a2273f5c12b505d8f0a01da7e0c4ed1f811f4682e87d0a2230c943b3510f897e02ba886c1dd206d442e3e387f7072d4426192910789da039a832c2ff20ca0ae2882c02f02460df412b51038f3a40fa880c39b07ba0f4225ec103097a02ba87fc3fb08654396025807ea1a705e403950bb88020ffc39350b780a20bc426080aea15f01cc819903ea1570bc43ad50a987a20f4c192909b8e8e1d9a84bc10d0a2d41ce0258fd2a0bb41c4865505982d640fa821c7f50f654106131905d08811e46034879084b3018412c503580c2410a7f1c0491fa5227604790aa8ee3018c3b84899838241022adc55b0ab9225e03090e4856f023415b489589a640d2446c303212d171627085c4910b0c3485d488180c641ca43fc4d920b121d603590d290e7070485748718382426a436c4d1216d219e23e8fe280ef017403b407380ba01ca03cc05d00f101d602e807480f7017403d425d80c2097215cc08d0571062604581888317022c0c5444380c6110a220c06308810276044809c887f018c21f444780c6111a222c06308890986030826084bf018412f426380c2098a0adc05f02b5055e02f815682b3017c0ac415580be055204fc089013d0aee04682ba890f023c2434855911a2152425c88d10951f5e44c87d6802b221400a485b910a216a3fac8850fe91efe44287be908b22548544813912a21b2408c8131021200e40988028fe3204c3f847dd90261f7241bc845106d20ae422882a904f2114413486190fe219a42bc87f10ad209643f8824909b21fc4264711913a1c4242fc89d10c1214e44e8852901b203443a485d901a217a421c80d108520ee406883a906b203441a4841908221ca41fc84110b91fe642087f8907321c441f481590e220e23fbc8710fed1ed643887b48f7b225c40a4775912e1ef2388c8810e2100563ba8014a12303c402e9090a1fb0c7435f83c705a1432e03090caa07f045c02f903ea11301a484447558e861d527fec0951ff93fd604a8ff49fef02547fb4fb780d63eda7dfc1091f7d02ce04880b2815f024405746058e5618121bfc72f06fd3e960348fa484d701a4135449d812e1272139c06904e509be034826e84db01a4136427180d209c2168c09505a10b2604a82c88597025416542cd812a0b327d6c0951f590b3e04a82ce8a7b1cb429e445380d6114a0aec06702b9058e0338162810f019404340ad812202b2055c091015502c604880b082c3019c0b0415f80ce057a301c72b0c05182e395860a8c0f1cac30346098e5618222a1c72d0a8514fe396853e8a771cb429d45418e5a15021bec72f06f90e0639783808ea71ca43a9419d8126067222ac06b08a9115e035845688a301ac22850fb8e82402a7edc72f1fb539be2018e6ea1f301347ea4f9980d23e6287bc6970eb542468488072a1eb075481bc067206d43ce2f88034a1e31a343ad47db90fe1f6a877c5e50d09395603381d502b9384e70981a3034237ca709ce13034a39523f0c30301ee0f8c19747cf8fc21f3a845d08b03d143b60258fd4a11f0724030908ea1d7008c0188452a1d3173c28d445980d6)) (q (ReplayFast.packedGroup 6 0x1a44301533d82d235aa99dc06b2676119c2398e58a67701ac03293399ab2116c6ab532f80ce0194997533780d6019499b8f7b08fe371299bc46708ca376a99ac7430ea5231e46384fb11a9375e49384fb1265157e3a1806b00ce14842af4d7180d6019c0328dd71ae2152c6e2533382ea358a997ce3d265e05dc998c16d1aa14cbe0338e3d00ca354e6b181691aa538f60be817902e238f2996c2650f42056a995c68b0939374645887291ba21d6c994c0df019a146c993c6930a2d374603380651ba13aa67548f7b0c223df2754c6130c2a3e3a6e8cea902e237426d4c2771b51238e00b80250d2e1a6c12b48c191c62302992c73f0ea54c8e46788b9087623128fac699049647d41bd53218d2e474298fc14707014c7645888f90712242a73fc06700ca39fc6b6816d1b0539fe0be81711cfd4c6e1058821205a098298cc2a300fe007413553178f0e207c233843f000e01d233ec67b0cfa189a8c7c1c3231d4c561ef827f06694c4e18082588ee31dc412f53118e421c94111530f8aa6057a986c3f508ba10fa985c20b061e097a984c4ff20bb41744185307809a0212982cfd908a525be4c08975070e25ba981d01504d54c061ef8299066942c60e8831121614bfe0e3811702b54bf602f81cf0f314bee29592f988161c9a97bc11d003a0dac0a252f5860e0992979c05708614bc60e6815aa5df122c8ba4189838e045c0d0816503114bb62d98be8a5d71cbc7d352e98726270a475c1fd11d54b9e275867708161272956c58f2536174c87a92ac8e1b14a4386870b0b4a168c0c384850742465433452e5830e4b8e24285a691d7143c2ea48c1914e230409a88ac91c74b8c471813311d54b8e098812f12214b86033815f0052039a96fc6c525bb1d143b352db8e6a1d4296cc41725af177c2fc52d58a52168c9038562a5a7105432685f8a5a3075c91c50298cd240a43b052cf8e661d42966c1b7036a013c05752cb892613228fbc6050c0601648fb52c986da04ec1bf52c78bbe4b16423885f0cd14b0e35085e10cd14b0634d80a905ed4afe02980b2a57b0fb495dc3270de54ae63949204a56f212c43d52b58122025434c824b05f14ace11e82f2a2c7458c03b5123812e0244016801922461312958c0d901ae025c04a871b0e821cfc9534e0389ee1bc26ffd2b11c0612846ff52b1894a129c74c512f837e44ba957c35d07e547ce2c991f2a55b1484955c7470ab94a7e04b809521de024401680190d1a4a7a954c69f0ed94a9e34286870d121b8a952c6bd0e054a8e12292a18e460dea94cc69325314a7e21984c8a53b21343f752938122024c949529b8b1e476294cc0970122143426352978bbe17ea94ac0970126169a949c1fb036d4a4604b8093251f148c2d4528d807201ca942c2b5074619ac8cac86110013ad626b91948ff31fe41cb4e0f847a0be2704ce0f1c11394e01480d502b9383e9428e53034a383a704ce091d691fe63fc8788a517020c1f952898a36131a84fc0970126427a943c091012606da726c0d90196146a704ce4d034e3822942c1a1034637b270ac1a51c294a0e18d821904d94a068198154a4ff042c14f8211062a09541ae86910eb52bc618a8211053e09b2573c053015d2b565788ae7082a2b5210fc21f04421c9a414c08d05fe1e62243c4d707f2111c4148486a4fb136c1fc8615088d49ee30a8444a4f3045c8245277811e13644225275861a074440e52738b92170a938c1db07520672937c7390ec549b6085926b83ae039a934c4b70eb5499e2768456a4cb0c4c171926384260b22930c1d7062e0fa41e8525da4ba36a41428efea4bf0414872525d853209fc14b8d9ca4b719343238c92a4b318ec32086351919491e0339246a4af14a48e352558b1e46662909198a4a7177c2fe5251a472039c04983b0a49f12942508deea49b1bcc925c77d111d49262ee85e11815461e8c3843e82e737dc0b98ddea48f01ac2b0524589da1d9a921c10d01fe37d28c8c4d108ce46442225241880e1d9c30c8452a47f199c832523d80aa052a3c7c62304e502763c7809ca477199c35b5239812a0c7407352378d1a1a0291ac115022e3782824c05f209148ce1a5869b2463029417b522f85fe0cbc3e7908ca45b0bfc10682d5057148ae26f860f088148a607280d304da489e00e807ea44b1bb419a522383b204840af520789d2481a826c1c1209a0562910c1db07520c741e8521f87523fda90ec2ef06c70404057435b86c603441ad521b856a1a8c7915219862e0f6a90bc5dd0bf548564298846a4271c7c1be52118a5216920a6c11b033905260a6801b0291483e3518762a41b0c741ec520b8b2a47c2904c6890eb5481e2018452a40b1a643ad52038a4614ea900c5f923ff212c43251fd844a0dea8fdc6910e1110de34d842d885a007c21b51f9820602ba8fbc3fd085d47d63918608a3e71d0c80551f18a4614f28f7c49322e947b61b483b0a3d7148c2a051e984960dfa8f3c36906fd47961b4837ca3c710942a051e18552179419186e4a3bf0d4c381453f8a4214fa8eec2450701476e34891a8a3b3148429e51d790be1f528eac4930b51474e2128608a3a31cbc3ad51cf8d4619b28e6c5e50cfd472e0fd83eea393124c2d151c7832a16928e2c5e90069470e3979196a3830d4c1f9482f8f7a20ba8dfc72b21ed46f609f8540a377) (q (ReplayFast.packedGroup 6 0x49ba9ffc19527fd48c604b84eb064a48c29e1d3c30ed524f649e838712b95146286875b0e320eaca2880dd07b1514619e9231064a1c12a27c34d05ee12d43845231867a48c4073544d8962480aa25c7470e4d512632c864115fd511e27185d0939b0e344e65445812e3e7429d853d07fa04e401a5443a586467ca1554418ea24b3c39b8bfaa7a3025c01a814527a150fe07183d8a87b191c3248c9aa877007c1fe943aa37b109c8de543b8a82046c0a25439a2e6174aa1bc387174d50d61c38baca8670d1417d54318a5600d2a17c4f10de150b61c6897e909f1d0c2ac4837906e213aa15c63b25b550a63298750a84f1aa431d9016a84b043428d53e3878e4f8aa11c6470de5508627586e0a83f21e4378541d8e721aa43b05419a83233aaa0dc7410c4d50663548ce299271a8c3568c92a82f0c3485154158d461ab46814ce58d461ab467254138a5a1c9a8ffc73f22b53fae2ef91ff25b1219e7f58866a8230164219540f879e5032a05c5d50eb64b44a05479381f61e4aa06d16b0ed5502e38c83aca81313ac3825407a18e0fb2a02c51b268947fe8ff866ea80706547d485a499d31a8467454018876185a9d7d3af19314ffe7d885a4a7fb1a8c80b53fb870e24f29fcd1cf0d464fde43088a10ec50936214824d0c110d3e06680a5069e00d29fac50d27e716742e853f18d5249ba9f5c48b091e025c0cd82c112160af401a850f014a1754265810b27d54fbe550838714b94fb666a838718a50d3e288834f09964fae02c82faa09b017c8264fa38c263e8a9f4c38719d94f9e1a683eca7cb086418d82d0a7c71db43b5874523254f8639f876a8acf15ec2be856718f90af615e819901cd4f7e547838714b54c2607a9308a48315449205105823244128acc17d22b14dc639c9370a62f03d498b531586064c52851c28521454c061819300a44b03ec912527580c249d2939c4d324e5464607a9190a07b03dc81e4fdf839e3f7a1e0c309078145f626f917ca11f0c348474fe985063fa2813c301204d4f760848fe2a17313c485c50d38076434a98cc31526314d4e2369352a6cf4d949b3527b8396062a936c4df24f5496e31a925a912b0c5c93642b786120ada446c0f91129220607b888c8b8b07442e2487f8616220204fc06310fd0106020809ea7b707540af51cd8c66485a3c7c3230f1d443e081910e9ffb1a2c8e6455f8b22157a33cc6791ff93eb618d8faca7b3016421853d7a78a4f3c05753d580a2095a9e9c49d0a464f461fe8540a79f007400f93cd8596039424e53cb832a169a9e4c195278f169439283b0a78b034406982cb006612729e1c71f07554f061a283f0a77f06549cf4fed8e3e3fb29dec32707e54eee18a8270a773084413753b78e4618b2818c5e50d16181208ac171050a045401d93b702aa030c05b8263206201ca9dbc03b050a1e8c7ee902d0f0e098c05c90d2a76b40cc03a53b386d20eb280cc29f2031110e1fa8442a5eb0b543f0519389d60c7c33d86de8ee3464c3b84eb7841609e412e4e15841e4bd2705c7470a5215626aece0b1c2a3ada6a8ce3d1ade05a46ae417b82f635424feca1313de106c4fe53ab8c924eaa9d8c6490c7a194c68a50b988ce4df264bd3af2172325a9d7c6a90d46324231fc63f0c76195456e463f95c618fc64a4feba6aa3faa9b1c3b105c63fba5aed36316ba0e344e55363870e0e4c4d14867a6aa374c4338dd8a6ab4d8c9aa53ada756323c32a8adaa757195c3298b02a753106c20b8ad2a74f18cc32486471929496664792591911027601c809ca74b1e840ac508b82da045c0d180ed21154e8e105830d04b9461607e9184a743084c12a539f8a4616929cec72721764e6e2f780349f471ccc7d18760a7330fec7db539787620f6a7fac2191fe90276075809d00e54e560828086a72705f40788072883b011423885f70839422e0e083e1211605529c8c68d0be2124433f538f86b21a541b0538d82160d649ae8360a2b3070c8ac538b83ba0f6236ec21104e51b6e36d80e50db93f2e18180fb0dde3f2a118c20b04ba08c43ba87c2a713014c0554e479aba05c472353878ada15cc2bc8cd4a70b007c228537580ce4dd423084671d314e0e38b87130ac54d6e105935aa657037c0138017096e4cac2184e0b834e06847055381839e4dfe2a68156a6fb4df423984791ee54df67b0847f1ec9027e0d380ed013d4dee3908540a6f316842cf93778a4215026c1cd7f1b06116c6c0537580ce01946b4937388b635b29a9c46526a51de692586f08a071de428153718d52185a413c82709054dbe392936d8e3e158a9b5c0f305020c0442290490f02000c039536988d211d46db5367a6ce3d8c2408f64a6cf11dc23c8f78a6cb1184236846b1ed94d8e235846708da3e129b0c20f04b11f0618387c0a6bf371c22e8dbea6bb1a543ad535b84ee4c4a6e5c023002e1cbc396814a9a9b372c2538d4ca6b312cc28c5357804e005c2198697085d4d569aa847d08fe3de29aacf7109023dca388c711110d4d4e22f8dbaa6a3178c3024da99b523672413c82711214d3e2ee85f88c5f0c343e4462b8c5e1c6c315534d807240829a5c79d02a9478e29091e2a6931ccc3b05347892619fa9a2c69b0152132a9a1c0df004e4cda93cc1c724f14d0611585fea66f1a4c344849ca327004c00291929ba3374499b891ea67f) (ReplayFast.packedGroup 6 0x1cec2ef86ad095a10ec31b886510aa185a4b7c96f0442148c2d281990e5a1d6c4e686930d224efc54c8a350bbe2a842b28aa50b6a28b451d864d27d12a96110872d0eb61a4c5a48a9984424efc54c838d12e12a862918cb495330884396875b0d2616d4517c38d136927361e39092933717a411a860492eb1a442f1860292df08844b78691202525be11085230b4a0664a2e93bf12ea27344cd93bf14ca0e144b7499b844225d429193bf28ba16940cc899b145e29662d78c04939b27345b98a2f8d264bca4e6ca3913372e0c54c497584424efc517899b27a20e344ba499b8442148c9df85a528ba06645508a2f14b21a4c24293d1175a273428685d5071a07fc4cd810b1549273651785af139a4f461c38a2e96bf1d243934a598a462e0c5af838714b229725afc5b50b5e2d7a517c221277e28ac1108523277e1694a2e8199145e16bc29193bf0b4a1a4c0cc8b4f25e714342ea81ff02161c22517cb83145d32d629d91f118a30ff49794b83970612740198027003e4f425c1c0d309c607fc2ea4b75881e04b42a04b73970616bc51c4aa18d2a404c1104a8195322a042d68aa0953316d42d78cba94f32a642d685af14f12a8e52c8c510b6a297252cc5ad0b5e296254cccb50b6a2a62519ca33197a16d45514a338b5a16bc5414a2f945e2dcc2da8a32945f16b42d78a2e946b2dd42da8a34a807148c02c80550a814fee1a982a8a7d71a4438053e9882a518a9efc69322354d0e20d841718d13176a3092d68ec31ab439c876096bf0e1c628495b870e3172110c2210d2a1a4c4ad8b5f268629129ebc54d1bf14d0e1108b5f0b6a1a4c5e652d3820e4c628ffc5b1150147162d88b48a1271a4c9a18695012e1db49e184eb0d9a4f140734c578e7e4f848ff8767093a4b9c20485a5074e1c9a62ac3c727852d7e2d88b5e96f720fc4104b5f84421a54349895b0b661a4c5214a5f8b6e1d824adca73279125660cc83cf0b4a244638e876a91e7223c42b8616844323cc11093ff148924262f086ad28010af6305860508524712110d1a911e6088424582bd2126446c28685d5012e121452f89111212256411593fb12b64b4c62b49598a1a17544ac92d318a9242628685d512124b4c59649118a1a175448892d316bd2a9611585df0e0a2dec9ef4a5f96964fa4552838719be08ac52f509391e616bc5f04d0b86a60fb2552c387167528a6849870891e746a42d98221057a23cc9eb93ff154a342c514822b27d64fee286848514bf177c52f53ef81c207fa9ebc8f30b664f5a9f5d11b15554f5e9ff911b279f16ac5504a29a23628a2685d11b14712a969ff911b1549298e2d58d0a91eb04cc4bb48f38b660884245809727ae23cc9e7850d0baa4ffc47a838725a6298a9e7d3ff0b562a72479d3d70b66088424582bd012e4fac9f793ff11e6177c2868485144a08ac52fd3cf27bd23ce28685d514be23cc96953ef8b664ffc9f6c5ab14914fae1c393d78b664f5c9ff8a36a7af16cc11093ed0a1a4ffc9f5848527ad4fb69ff85ab14654f5e9eb8c4f14594fae9ff8a34a7bf177c929840f09961c0438480990d3e0c9c33491d705c14f5e2ef93cf908e217c334869f0e014b4e3ad88eb0e324b4a9e6c3530e094b4e0fa900101ce1c141e192d2a5f314342ea52d9a0020fca969c31f07554b1628685d0a46314343804ca586aa0d040734c4f8c9a4b625bfc73f0ecd2df62da8ca696f71a7c9624b718b6229e2110c22127922dec5b88a4496f708845b885b517992dc69e48b378b6616c45214a8b80a202ca542c71f0ea524f620492f8895b1784356866884430af424282b3127a088488d8b7d166e2dec53984ad151529ce49e93cf27ae2a12256ca2714e62a1c115919b10ca21ac42587dd24a612b416f4b37833e16d4a348b3716e2329c65785df233608ac432884b0bf619346314b7d8b6216cc9ff8a4296f70af449e8221056612145b88b7f16fa177c8cd911b10ca2e0442592d2950b06540a581b894631c742d2493d805e00c49e64221a79e0884477c40b07fa180a110c49d1fb20884109842f0c110af688d8a31057a516ca06940f0eb61c5c38985a50ece0ea40ca923111de24f448848ef8b66239215eca310916446c04b82bd278e06640ca944f28a223bc54285af27bd2a169f68b7a91df16ac2d9911b012e51449f78a32857b28c4a0188ef057a0d3e2d78a44857b23bc518809728ba123c160834f09160af45f08a850a1a25761a68708857b446c4ae8cd5057a1434a054a8591de28c404b945d091e0b041a7848b17c23ea42d282bd27f64faa477ca31012e517424782c1069e122ca01911b0b5616cc3ad87170e26169415e806700d623bc2b193f494ef29dc6278a730b5a2a12627c5af0b6a329253bc5b10b5616cc53b4a31a7fe446c62794671461313e9ff8097189e0d343ad94090e2e12742d2802707520af41f8810d0e11313e88d8a31a8be313c518946b951e16d46574c4f989e16d452d5469995616d45454a31a8d20e1c51854698b6a0e1c5b8545fa23616c42d9945f145d50de5f5943716954f7e9ef8a30a8cf0d3417a82f700a202b40818708a8cb090417a54638bf251867d592cea8bf29641c38a80a813138ca04545d8a62066c2d2545b878e5032969d2d316c95166271849ca8af0ed41f654558ad615fc63d5453880613a424e526f8d5a)))) (q (q (ReplayFast.packedGroup 6 0xebca4f8bfd09720da4a7583af293e32d225cd3bf28fe12e41d7949f0b5616b46538195238e3fbc1d6909307623fec39083c51fea275a65accb516a112e6a7583af293e12e41b4939ba86a2d42971c44d0c4d0ebea7193bf075d2abe3a4872712b717b49cd43af955e30041d7941524ae159a1d7c3af12b65304557819507620acc7f794f70716301c56292e3259e191c9fd8c02954b17bc133862c92b750541d794c129ee2abc0ca925707620acc2b3895b25c64b3c1c38aa4a9ef52bc5578b4ea9eb06541d654f3872a26eaa78c41f0a81539602c843127a300cc12a47b9906a1ee25a2d3d116892abe92b8aaea04b0c0c07d9024955f4efc25c94eb29ca52bc0ca8fef076253bc55785710afa2f7a557d4f1164a0acc0ca92e307164b3c557864727f62c9aa78c733045616ac5f394b10716191c56193fb17d153be2d58b4aa5c7222443192e3233512e69df94ef0eba52bc0ca91c7075a0ec4906871703ae169c53981b709721d6aa77d3bf29c953b69f58b58a9d74efca6054e98466090c01a54e79fde06ac1be54e58b5653929fdcff527f553961d78beca9835054a608c04a9c71c948e354df8d26132aa60c5ab282a2faa67eccfd0b56337a1d7c3af29be2eaca7183872982537c5a754e3a82a3012a6fc5ab282a5304a1b54b18ea23eac94b54a5974e0e4c4db54618836105c6354191805e0642a0ac1950e52527ca3094b10eb652948e3869d0e4a3feca3f83ad21260f141e18d11804a537c0734d07a82a341c68854a5832a471c39290930a4652924ebd4df13ad52969ef94a4a9c316ac67754df89164f2aa6ed05b252d533e19583e72972533c7ca53f7a7ee536aa16d42d070a0e0c4c154db8bbe19aaa6cc22b05be535c94b5461832a471c3929093003a3fbc29885231fb65182539c19514e6169aa6bc7dd10a153561c28a12a9a704140dd54af832a52baa68c48b0b4d441e0359106875f06541d7528f832a4a3aa67c2251fb5533685d8430a997459c22c54c98d3a1d6aa52c01d005e5292a63c1b5036e5316027814aa9870c8c98154c1832a52c2407c77d101d52fe0718516a97b04940b054bb848a3f6aa5cc3b505664692a5bc52b289552d61228606a967298c67654b186d252be7f78fdaa95b1d4c3ab87430b3152ae2db941ca9535254a53c053037152960a59494a41b0ec490683aca9470cac3794cd78b622f82429c85310ed32f666b85b11979341e3508d06a93b08443164cbba93a32eaa4fd1bf293e4efca50c5ab0b5a2f321d7c3c7075d527ea4f91bf0b622f42a4fd3bf17c152762d585ad195d32ee66a85b1197540161099004a937178c30354998d224d42a4bc6910c1552560da81b901fe02baa49c01d006610baa48c04d0555523e63185ad18dd5236123860a989b15f4626548b95660e445a247118e6a1784388942a86530ca416e5489980a15ec5e45487a1ea3f12a30c14b28c152163218b6aa9072f84626c57f177d2d765ae8b6f13c20e14626547b870e0e2c55e52898122025c06580d925114e1e7c28ee50b963e2a665c36f0755275e0128223058a039a2b3cccb0ace275c4ff9387199d332e665948328f5332e6658cd50aea31baa41c56b0afe31daa40c4510c5551fe049802b212551f60869010a8f7321c2b48cf6a8f31ccc39a8c18a8ef019403482aea8eb2d3ca39c5ad169151c609c8540a8df13ac5bf546d8bc21a8433554698e6e2d32a33c62d0c4e09a4370546386d205041be477989ee1de2a30d3e3075a517e0eb81b4a8b748741f954518ca62daaa27c59f0a75275e2c485710b0a275a1b8c0cb01aa081494341918322424a1b7c36f06e200d2a26c093012206e2a16c9b107122af268bc73717510ebe1d783ad012a1c7c68b53eba85a4faa7f6cfed193150ee1e383eea85b0f745c1838513894fae5c18bb4a7c706d40dc80ff04094e76566838317694d2626481030a35482e4dd83851755401618982ca9a2f0f1c80283af196f0c7c3b44cb38e6e2fba64cc3c70ed5322e1c685ad1369315e34b860298ab1094628c3fd09392dde351934895571cac1b785e90e4d2a761c689c695331a4488d4a938bd2178c9824a7d980a0e1c5d54a798c5a18a453ac4ed08a128de1c689ba94671d149ce49ed88764dc24b7c96f0c8e194c645496f9a2e193464c48efa7c6315242ac733183d213e0ae85628443088429188ef109e165490585d10a76513442a8c50909f08849df884f146a25bc51b85b516ed25be4b7942d155525be51a85b5198e0e344f648ef8442213c54c93bf11de4efc2d785ad14f923be65c85b51539215634884e311de1272427c22112de213c2ca85d109c6513424e852307fa14ea427c96f04421cb4427913718ad213e4b790070442148c2d2896f1532514c42793bf2876127427184eb27d612149df8a79277e28cc54985ad0b5e299c53a885514f52a4e65985b515262a6c42a8a6a996732cc65b885518c9213e2c8884ea81f1c3c1bb540d8bde1c9aa05c04f2813040405553e98e92167a9e8c393134148062ef84ad0c6a4802979c64d16b9424e1d883ad063a0b2a65ac38d13792e0e1c3838d13612dce7d58750954b19346234a99844228d6396913688d311ec23a84691ec125be4b78221146a4efc5294a3592de28d41104a3b8fda212c1bb8b750bf928d6396875b0d2627362da8bda90ab) (ReplayFast.packedGroup 6 0x461a93cc08b24f1565e28686bd093949a6025900ca4970d2411e82b092630d2c19d80e68b27015c7f8814682cb0594ad4450f8e7e1d9c19293e082cb4c944e0816517ae2f142c98bf50a1a306c287850709e249a4498892f183a194cadc888f0efa1bdc193924b156e0fc22c9c16517ae143c28389c124d224c449791510ba62adc2c9924bab362ec20b2c165255a56f20b2d5b517ea492c2898bc52b2e1b14609845708764c944e08bf5178a15dc9348c1d2b623de47bd8edf0b3a4e7caae8ea502d60594a928fe31cd1492eacb869f18362fd427889c1178a492c60e95bb0b2a56f62d88be6a497194c378924b2b7156ee93485d2ab731cdc2bc8750ab2f2f14acb8c1b2b722dfc3298c1cab2f2dfc60e876d0a262704ada8931125e2adcacb55b996fe306c2788c1d21362fd439b89c10af21d44447877d0dee0c9c93483f32b2d56de11e837aab6b139c27190c30ecd56ce1f591830ed956c632092df182556be52785b317cd56b602b842eab570db41be55a9a4d21752ad2c10d20ed49a6ad292692b3d565e1c98bb0a4d349a4acb876aab4f08942ff55a5a64a3072ad1c1fd156d56863488604a4d31cfc60e92692b3f2ec41c989c087cf0cac1f35269ab2e07ec52781f503fa1d1438e8931125e1db40fc92692326168a934c7130e3e1c741d585b30b6a2f9c5eb85a30b4a1b2e93491730a8107e636581f8ab3b08f47ed559b87263072acbc1fb149e07f4498892f156e565c38e85b517ae566624585a2ab2f07ec1e3892f126207f455b81f50ece13acacad16f0b4d564e3b58ab787960f2407349a5934a0e341ca8ab6934b26941c58988ab23034406986e0ab1f038407186e0ab1b024404b84c8ab17024c04b85a8aa874d9c6de95431bb156261a086c90e0d523638e871f025503f63488429291902be07e80aeab0f179c2118602a9db3f540dd53eb83f64702764cec91e660f947674a7d94fa2d3a5a2d4ed27d62d12ac2c69108565232814c5e12051560e3108726ab0307ec0dd49af877226baa47d48f0b5616c4632548983ee0fca2bec57d2911548e2159522aaff076c0db557d8d7a1b24168557b837606dc08d923caaf3015c0a55577a13e550401a557583ae06caab9c55122cd55c6295840caadf3be46ec827b1e2554ce1279532aadb0e544d8556b83564ecc0eb920c9e3306ec0db81371e310b7615a82dcaad3108c2928540aab71af43405521832a06daa09c74928253c6604980349de7024c04a83b09ddb54a43834cbdaa4232f2712c0972ab5388602b83809c33386478c8e2505b23bca70cce1905aa0b6c7104e199c320b5c776556787722c4a597c3b907412cb659685ab165d0d6606680dd06b1333e3158ccf1cdd522e0c9948aa903333ca40556586260b22ab1c5e10d5a4a12a5fc0cf297d558610982ceaabf0e245ac4e479c8e05e40b48d6eaabb0764090815caab70ff401a555981ca0b22aabc15700122112aaac34d05ea0fc4aa9c31d05a10ae633382b8aaa3019c0ee81252862057aaa7c1412a9b1504a41c72506f915f6a4185850af9552e28691f8aa930c9437255478a9a49e2aa2cac30b562b124c2c39d1309550e22f8dc2aa8314c42d185a5093a064c7ec553f831e169256cc5ab15b115f65dd8bbf0afa2f22a9ec54d18ed54ce7d9952b2a655416a828bb4aa770ee45c6553990be19aaa9bc3fb2a552aee55d8abcaa6b04943935533826e0df2a98d2a10c0954be34286c3059154b609b8034aa570dac1b68034aa47108ca9144bd80a612f2a94c0d101a61b92a93c6e50e0d54966b9854d1b8d31be191826c8b07160c4ea858918dd160e2c1857d13b14dae030936aaa470504964837f06d600d2620c5170e0930fe62086ad187d54862d585ad1961547e7ce8035027214f2a8ec0a9098d546e4d995198aea26e25c9c3b917255226a448beaaa2f54143b15515a8f21d42a89c4f71f213b261ef83e11d9154461dc839eaa1f1d2c393550d976a542e4e2838f159954261c983911305541e5db8393138d54161dc8b9eaa07540492ed25d053a0a641438d90aa0350b4559411d823a047c39351b58e6646d2a7fc367172953f61dc93f08af713d42bd548b8a6216929ced47b273915ee209857b1ed14e769ce8b58a8f751eca45514187864502a73d4e706f551568e393cb282b14bc24e45698ad254022c0c57f0b013336014941498e331c42bf856b177931c65dd857517bd27cea2a8c710aea33322c0c58b13e515a62c08a030ad22772667c7490c5131ee66794ff29f916062c0856d18f5540666689fb0aee31c2a7fc5810ada2ef2667cccf13fe15dc63a54fd93c215a450254fb832a4832a7cca7307e553de74c8d6908ce3a525c1cb83168906469df8190a9d71a7480954d781a2033c1ec54c78e3e402aa60c3fb08a94946285851324a152be2ef8668a93f0abc83982a8a8ff18dc69154358c9a193c3238ae094e7451c8154191a9c60642162c39313a906461d794af032a0ec484982c5004a0644a3f93cb14e6122c0f994c6a49b53a41bd4cb78d464934967441b883632daa0fc4bf0ba9505600c814b289950063509400a7f72124a0f53bd8b3a174a170d4d705c146d639d8bf89fff4ef43794d11a8fe0ebc0ca90931ffe34427fdc3cf031a0eb265bc41718d9329e8da876693af0f3465b83aa8973143c28380e6875f)) (q (ReplayFast.packedGroup 6 0x4ede38f93b6a297032c8a556779bca17dc6f752a781b2035c04b8095254d59d66c786671b3d418629c843281df018c0779060ace7417c22051ed812a024c8f656378e8a17acb1b5671805a00649488434acdf05b46c042bd8d2e0af2b36c03300620dca9bdc42526f6474aa06c745281959ae32687372cd1314e29785a294b7314c2d78a5aacd32dcc96b56678c9a588a9e7c6a30c8e1ccc3a88cb7109a223a547d3cf151d599604a809721dd598e08080aca40b1cac9025661847a0bd2837c649256d07be83781eeacbf16ac602565d8b9607140f6565ba0f606ea66ac5af19a9596624294aeacaf123433f565589da437a7d5cfab2399594e1c58b4ea73b1ca4397939caca312d408184e30a31593e0fd85d2a05f40bc2fc564d8f0201cab25d0d100f1592613982a694732a3c0998a38ac8f05740178272ac8b1b3438156438d9256921e0c0fb078159061b382b507455376a6e920e9fdb074c7f6563f878e4f82426c327109958f61909302ac770f1c1f65639843e0b2ab1bc6cf0c4d447600e911cac6b013c059563386d60deab18c69904964d424d3ca37134d58be212853aac5b124c9e554018e8a1b3c3144eff8c7a50026d4ceff1b52363277fceff050209ec77a4eff9dd60a3477f4e83838e06fc0e58e82ac57017402f80631ad558a60e381bf1ac5589e079829b0dde2a6a057d603051a4272023c047015d589602891f8ac47313c2bf8b72ac434a6c2c7961f80ae14eab0ec6a30cd5556e2f5955a8c171a5c3054e078236047c2d2451d8c661aa439c851c834f025418f95a48343069c0d08e06ac370c3413156198c2657c2b0bc2d307360b22820c613061a4102552c749154a577c01a42579fee0b2c8f28ffd04ad5856190826aac2703ac03b56118ed61b6ab07c31f05a1395e27284569ca310542fc4e4f8ba204342e94e4b9c96379a0d1cdf71c9e068c72b4e4b9c96068c728478d8ca2346a020c0ed034e01043c681eeac0700f4b01560d853601ea855d0ab097935be0b6817d030235ba98bc281262d582e08e8144ac13087c164560783b60ea48b75605838205ac0f4509da13a0cba837d06f00e5580e1468072ac03033c071851898a3138c62855ff890a168a721c4671c8557f60ce9331803657f2811c17703be38f499843c1860a408c1e0522f841a0b5491755fd806210c23e8cded1bc2379c3e88de8a17700cc01890baabf7041c1f950bb86e642ea866c1c1219a055254dc2ff06692986084808692fb1a3c88d41e7953625f40f38a60abf3086418d826a86c3041c18a8360a7c74f8c0ea81b4abef01240a5513182c605840679130abeb13a42018458abe7184498587cb10ba197298dc61326361102af8ceb9088257be006801304b157b634891de8d77138435d55eb8d2a0bd2af4c11902c1579e1918270abcb07740b15447a88e168aa03d141280e4692af1c4cf0a01578602c8256a5470914542ca8506f51816122869125461812aefc5ed089a18b2aeec7250e3e1572aedc14123e15766346911aa57b1aa490b905b10920ed443c92bca56f13dc20a86f1256e17e2aebc71f06f55756ae2920eaba7191c20b857f0bfe3eaca1452bb87d64aec447502589a6074481248a190ae2282ae3ccb72b8b0ed4ad84827904e1d42addc49b0b4547861a994990e121c0c30284e723c1416e9f8905b2399435e7cc82a8909b177c42688612b7617ea7ffc6a30e660fbc1da920f11421df47ff43a18ff60e82859c0591c49413e0e98093021a413a7d1c1d303393dde07d90d68f2b01743ca425184a247947fb4f1185423b8e108826a9d5b128420e4e4989ba4c3271bc4d10a964c326b8c0950636039a4b4c4d707f210fa4b0c1c702ad257e0e790b292731afc381491380d201941a982ae8ae315c448595c1264a24d247bc8b1070a246246dc0f300ed15c64928927127215c46e8859e8ae35714493806700ca23dc2b8891312be236cae68dd092bf15cc7234913a016257a2b8c06700ca15c446285891c8d15c6033806500d601a42b88e4711be57346b88f771e223ab47248fa3022923de47b8961124e019c48a8d711226237a48ad5c7124d23de011801711ee052a489c57302e23ab247bc9270046005c29185a5122637444928d7111ee24542b8814500ce3ab40d58ee3115923de6b88dd10a46169449380671c6e25a447b95d303563ab446d8ee382d63b8a71bcd710ae216bc29185a500ce3ab40118017028a06ac0d78ee31c6e05ac0e08039070e0e2c84849698046005caea4913924e57142db8969122557560cf814492d357341c6900b12d1574e493857311b5574638e91c6ab9f19ec24e55c592165704ae24fa38c2a3e8a0f4c0f103d241bc03a55cb88c23daaae4c9470b6e2542ae2d5c5124e5724ae395caab9b237c2db88c492d325a42db895eab97374449a55c98e7e24d2ae3c925127316dc49c55c58e86570e49a890b2b830e3445852bb8efa4aeaadfd173146156f62948562ab77536c11282b305e956d634a834d0e0556c619383eca3571a3c8d552258c4631ba1e0c305244907260e483c0aab71a24aad55a9815245fa126c69b0499474e34b91d2a5971a3496553db82324f6aacdc4bb20254c6e149931aa08b017c822518983864622980c3030f321f9c98053178f8e1e1c039800504bd461e0b5931708ce3f7443980110006) (q (ReplayFast.packedGroup 6 0x197421f881509d637ccaf1882f1d59205608290df0f7b4f5c6ef465d8bee01141fa881b0f7a3ab46f988230f16208441f96a91076350421e854709d637ac37788150cb920ee07a8076902b183c6fe86131bce0c8c03488230f16417c94a84d100c603ec8c696a51a82041407381bd03ae20741818dec8b1b2dec2204547a1f237bc1fa96a909a2020c6f2931b25a6379a21ed0f91bde0fd46fe885b0dd237ac04185471bc91076082843d1bde0fd471b96ab1bd6012c6f2841d1bfa1ba42a3c2932d451076b3b8de51bde0fd421c8565252a5aa426883191bf2151c21f881b0f7a3ab420e8df3093e13ac97390df0c0e158463c443da52a0414b54806509a2018c02696ab001a0fe46f99149102a13ac8b88613087a379c19190df01ce377c0de81d71bf237b42e48fcb1bd64e2c3d2874f02ea20ec2c65171ad5213448b85149809a5aa42688dfd0c1e45248b8d2e108894526374860f020a208441f914922e15aaeb5496ab1bfa216c307922b0dd237ac410883f22e20a1c1498de72d5b40646f256abad52134440a843f25c3151c6fc4815a52a5aa4268881f20be3f744188815271637ac970930ca7170414032831901ce437c6fc81d31bbe48d44af4815a0be20c4410902d103e20e440a81052d5213440728df90a8e17249868deb0e9e16340ba808300fe377c6f282750546379c30993a30416097c6f680c307d24e2c3ae9272a61b03ec37785049c6f216c6fe86ef2d5203ec71b84eb1bf237cc2a395e31f9a25a271bc85b1bfa1bbcb5480fb09a238dc82f88310a0a4b862e48df89c6f0fd408296a909a238dc98684411bbe151430981d525c20c8c6f356a988ce116c6a096a7a1f237ba8c9c31f09d619ec8c9849d00664d7416556a58c1a023c6f9808d1bd234cc42d86131bfa379c33d919326ba3fd213bc2d504ee0cca98cc29707be2a6a788c0e51e22034c27284e309ce37c46f98dfd263237ac6fd83f91bca1bac14790db2d47183c6f7967708be48ac5bdcb7b0cb95a8614e8078ad3f11947378df0a6c302349b052219bd248846f0569d850637ea628c4b118a10b3607b81c5059959e6375861105060824005820f1bd20c7416883a91bc237e427081cb2cf144a6894969b89c237e2b4cc3932c190b36375861105060c04b3c808d0116002c6f48de11fd2097c1d4831d05a61f2c166880d0cca1ad2b3cc30100c209643cc90630412083c42082d31bd21ad490f8ff70cca0e9484951638c22458cb3c56979bc65a560e28df8ad275a4c6f081cb1bf15a4e6fc81cf2aba377a8b1c0010016458a267c08f099e4312813d0271bbd1f266ef81730f915a46699875aad1f05746ef568d90b637ea8bed5f91bd13dde1468de490b70a6430784650dda03ec268885b0882417c7bb485b8dda03ec23284d110b63dde4188f7690b70fd46f78013000e1bb418280fb2d1a0ccc169860f08ca13443c2907110b601dc12f865d1a82379c2fa804d2d1e379416a8de91fea19948be8813105a3ddab47c2a121b95a363078465060a1bb407d84d10fc61f7c3f4905f102620d422286b90a0a16dc6fc568b90421e24915800700ed3dde7bb85ad0a095a2619a83e51bc53ee67dc8d40ad0f020c13c8de490df0c4426a845108a615142a9860d1bf237dc3af81d10d7249cc41c886e8aab37f47db8fbb0a8a154c3068df91bee13842aa8ded06221d7c0e886b910de20e42e185c721f647642be45559bfa077408484e500ce48e46f4830b1f6e37e427085531bee3eec30685551fc234cc6fd929501ce0c8418b8de7290237ac10785eb0506097c3e5880d0d6a199c6f9921128a6048425892691bde3794b3b84752be55a0e94a86e90dd637d46f5831710e9028605081ba9a6b1a4c9664c4da2b6039a4fac9f51b7a119c7b449f588b611846e745838b0631342c5858513e934be229803304e5317e02a8146970b317c5c28385141d34b66968d2f02e234d2696c17d02da34b2b30c69506925982ab3cbad07722e5a5cccbaf07722e62999c5510a9e1c9a740cb152ace2caa138d68304e126be4d789c69b0b4ccc6c281711d014cce0c19332ad0b5414612506d81e241b2b41c6dd05615a0631192669cf705f40b88e7a9cd75a0473584a71be95a0625584a11be5417607a905d2bc559fe0b58158acfb13b4912862300661162b3dc01f08a5578e25095e2acf30c3c14490c4a73b013403f523b89c22262811c349069a4e72775c30b247536268118eeb053a3622811c29105263672774c3b103b60eaa4d7c9af136138f65a78b1f04562ff26d4c3b917293646093819c9b1736a46c88ee91c7a36a46c88ee91b1536466d4828f052a09f46c84e3d850636226a9ce3d2046354a845c46708b636fa770cec31eae3aac770908b1c6547de2388f70a24f47dc2164e0f8d12446a654c5b30b6a32a26aec52116bd255e1a982b092a70504a26490f870e243a478c097012a449a476c6972cf123a604880951c1d068e6ae81a2836702440499291004206cc47485b30b6a16bc4a9929912ad23a647685b10b5623a494c88f0acf31094ac6561381f648ba48ec91d072622d2010d291004202440168029003200ac0a38f19029554e638f87230c4d198e16e82b52a721f5201cc0390cc6584c42e878aa6fb11b49be4ee985120a6c14a8ee89c1b1a5c9444dc98c2637220d2c1a51c19) (ReplayFast.packedGroup 6 0x37ec082806521f237bc23a841d1bea139c32f8df107ea110c6f492d11bda37e426e90408887379c6fd865f1be2184c32d841d1bea43e46f78475272a09d494a810500ca1f4407088170f82377c3e58823088615140b14817a1961f2c411854b08851f466f3820f060e0acc27387d12b49107632d939504ea379c6fd9295020a019420e8df109da3adc6f48307041e205c07387d1a1be075c0e98ddf1bf237b46f087d10a92464444b86650c1a1d7437248178cb64e5413a8de71bf60c9418c8ded1bd603ec37793150e9f3f9c865465f8cb613b49ca9295020a197c6ef90df20e60c64154465f8cb637ec87c8def08ea04148398fd32cee007c8aa949b02ea276a32dd0f91bf6379c6fe8611061e4e5413a8def0cbe196c6fb8475102e0a946f5874f0cc2216481d88132c36097cb658ded2cf21994894465b9bfa197c6f78dfb1bce18449ca827521da3794b3b8817261611c43e58df510ba173c32d874d26f1197e6f78dfb1bce18449ca8275020a1b9c37486eb1bea37ac1528de52cee4c2c3e5882310ba197c6fb85cf1bf23efc2708df108be0fd4913465f88ea1d3c32f48179bca59dcaf94807803e01fa2c6c01f1fa50206082881700fe205c19081d7020a019413a82a11bca37ec94a880701ce37c404084e71bea10f62c696a6810310f40408df4902f0c840eb80650032012c0268de51bde205c13a82a31bd637ec4038df107ea16346fa95a51bfa1bacb5148179bf60c8400e826d009a37bc0258de5100e59dc149949b1be2117c56d480780ca04140eb92950642039c2728df509da37f437484e91be6201c38390f91bde1314927847118d5201e032810503ae4a5419080e709da13941f482a3271e1c041b04231a1f2020c6f78dfb293659dc1188ded03ae0fa48348df508e22f02118d0f9010637ecb3b8de5052637bc4038df104623f542a2801f1cde3edc2628e6b17a5201e6fd90f91bde13741fa854708be37d48208a610546379a118cdfb0106379414981070462021c3d182a3205a4e8c6f347bfa40e37ca3cfc4790d57114c1fd8dee87ef073418183df07ee350407990a302e20a5c6f3905310161f9c1df83bd065e0cd43ae839b05a61b9c7d68de9011a1e7c26686ab1bfa0c8c31186e287ef0f7c1818327039a041487c90731fa6021c6fc8def1bca006400f83f7100e5b441df80e30ebe114c6fe862305510fde8258817046215147378fb71be637d46fd83f71d5908c603581cd00be4bfc0ac92f11bc205b40b881130012000c0078de31a8243e40e981051bf241cc0438de504ea08c4403880b0f7e41c49d18de7054637ec6f59677060608bc16a8de91ae21334272879901f637d2118c1711a8205b46f18105010e09d47e9801f003a41cc6f281d30126073469996d11bd60a8c6f38dfb061a59dc1188375070a0efc1de875f073637f41b9915514ea14a48b456d180d60c9c18183df077e1d7c6fe84ed22aa039c13482a8ad9f152c0ba81589d6f13b40828065012a4b4418f8ded01ce437c18681bd03a6377c6f096cf0f46202c3f3902d1d6e379410980831bd609fc1ef8263077e0ef4306875d07361b8c16486e705a60cc2b67d2ff0a8a3f54b66c01f14e9442694a86130c2237c48848dfca26744cc6ef56cb84fe03ec6fa80b904be082c3cb8de490df37f437684d501f6183417e80e50a8a21bc6ef805f039a5b1c6f3831b1bd220a442086b92d931d7c6fc56c7839a017c996881d20d641c40078264a65b0024005932c90df1134437535b811a083c9ad93131bca09d414090e51a81464613287a125fd1e4e3768792a2935a6c6fe47bd8a3637d23c1c08d0c4637c40318dfb01d2034c06780d101961e0c6a08109020a5acc6fa8de31bd6134437782ff05aa0a3cb4a90628f07083411286231be237ec30680e901a600f4236829500ee3ad43c087830f1237cc3e687bd0eea1f9c6f582ff05aa48b411783330cca59dc37783fd1bea12c424e47bd821e37d43de84d109aa37c43118dfc8f7b042c6f1810f1bea03a4067803d0c1a023469996c71be246442a29149061637f430d86210f7a54d60af81232a69452602e889922922112b63c10b1bc603a402e808d0c4637f4185969510895b0e0878df52d8a03a40838d410216378cb618de701a25b246f896c704e55b260858de3020e35040878df501d24f5c8c356c78066034c22956c589a637e2b61c1c1060e428ab60c16b2d1d440617f82d5015e440484656bf8a8a153471b56bd839e072c0e28ddf1bc239546f156bb90323e947cc8df10c1a1114b5cc46d1bf542b626990acad6f19ec2d456b5801e097aaabc831105a412caab56b380ca041c07356b18736067c0ce56af83860c0c42250d188da0a7422090d100f55aae04683091039432618083071bd643246f456a988063eda913c441245618343098dfd1bce0a8c9138c6ead4b401c2cf538b8dc61d742e05149837e452298dc4651bf54b8622091718c2637ea8a4cddf244637827e5c03d1d6938de0af8dde956308446f292270b9b34cc00e8033043a086c71b8219044a041408481071bd60bcc10c8de905aa37dc6fa8de30b9a175c6fd828f156138de999845101a601fa63cc211054209b25bdc60d04e520be26e8df8902b073c6fc465d83aa058a2c6c3f52d52134494a843d0a8e17dc6f580fb0dde16343098de70646))))) (q (q (q (ReplayFast.packedGroup 6 0xb5481e44879cd6086c6fd82a31bd602046f183e501ee25a46fe80e10c1a099c31186211be21ef44408337153637b41698de903ba0b2c33e8ddf1bf219946f9854d090d1ef607180cf0dce1bbc3de4969860a25a2820cdfb043639ac8208deb053e379401e8fbf272601e46f1846d03aa37c46ef8623016a37f2820c21b01c60384079918d2c1a580c6f7848108da37946fb8df10dba188c8958dfd0aa602d46ef4fbf80e601e407a847908da37d46f78fc31be13b8e0ea81d31d6f377c81f8de09cab075c0ee81db1bc639546ef40af81e60f7c18180af077a0b4c16a8de907363eb24c2c4571be1201e2cf8df68437086c15bceb71a81086e10d81d51bc605f4403821b03aa378c078805d1bf207646f081dd1bda39ac0de80cf01c201cc3c087890f0a1f343f3826b2bf208241088de91bca4bd4b5582b71bd6138426982d306ba37f437e8df4900f038401e8ee31bc9086e75b8ddf1a82276c403821a876705c46a0421b81c209ac6f181d71bda074c6f08e6b043608641d98de8900f350473580f102d63efc6fe89850422379401e80730f021e7440381bd03b6116491a81569f7f35040b580f1037a5a6c7df8001000600f48228de5060a40646f54fbf82d639ac07881bd1f7e01cc00492809f7f276c02e8e6b037a03c485790211bc20c440ed8dec9e23038c067938500fd39ae13a8e6b04ea3ade06780869d5b0a646f54e6b9a820384135821105212616070826d1bf648946f880cf130a35042368986930b37ec03f93070096526cb3b898e87670ecc4c24c6b83aa06046f1417f9bee05cc0bf81d51bc5276e0be8de303aa202e0b88dde8f23153422240b584ea02d40eb81db1bc637846fc8791011605ac6358d40816b09d40de8ded062202d404082a31bc637ec6f583e30dd603dc19a87df100a045eb6483be816b37b413a8d41022e022c0008009016a37840e98de302d601cc0e4c7810f3a45da08bcd4102e235046f68311100e378c0e98de11bf213840e4803d1bca0a7c08b80f31bd507266fc875f09c2074c91a8de1062209d402f81bd01c6033c81080f301ea37ac6fa8dfb22ee1e8c7ee880b0f0e072485880791bd20e6c24082192aca37dc1a490e8900f25546fd479183b637846fc808b18d6350444b8791100e276a635c4e1054637ec6f583050dd603dc1f292fd0fce0cd23c8cdf909c2076c6f0808b037a038c0708d4101e2225caa387911be1225e44b8dfa92ab350414e8c6b1bfa350407881bd12aa379401e80730f021e746fc967f0a8a1534b408df09cab41646f04e499a820a6c6f683e3060603c44aa8de5007a02bc16982d51bd208647d28f99059637c4306867b1d6a37ca635cd41112e0a746f68df90ebe03c40de9053101642524edc2111bc925a6375833492ab077c6f690191bd60fac1f189b0822f045c04581bd2089225e07180cf01c2036c6a080b906160c441828de91bda37ac10c92d103ba076c6f18ddf246a37e40b590191bca00f414a80730f021e741398873270215146f8861d225637bc303967708f2276a3c8c08b24f21e442a2803f225637ba42ec05d061e184412c8845000a593242cc06b252a039c91c8321062e37a46f38deb011a083c88480f32d264c4a2dcc30f0512133427284e90d7237e46fa8df308fe03d426785b90a09205e307846d2c961112403c1d71bc648ec6fc445988b2188c40344598a8a00cc22c8807a7ae37c222cc4ed08b11f461858dfd05fe37ac3c196c28f9f4a543e78de901720bf408790bd10ea139c2718df11bfa37cc30787d11a8257e480c82751f9637923e8c2a32bf11f3e17f830b1bd637f408784e72179197e08382a3062a09b403f8dfb00960134a4d804d009659dc6f28ddf0102378c151816d0526263a148c2911bc9196e268803d08fe20ec3c5883501ea196c6fe86e9219d196e01e847f10761e0440c84eb1be637e485a89690a9a377c30680e3062a591a2fbc0f502fa59722a5c6e91bf5151e19184ed0dbd110e6f783f52d4510f6151968d1bd510768b8820b0102378c0b681c104c21f1c7ee93d702b108c620780811bc60f841da82251bf6181c149845f0bee2b6c62482a307d502060828dfb01f608c46f8841d272a0a846f2843d1bea43e46f7967708be02046fb8f110b9e145c3058bc0810303ec87c8def046237c40408ded020a44cc0e6854b2d9e1e944118e491bf108c6118841d84ea37ec0828293066343946f2423181f608c48708dea846304146fd929501f608c420e8dfd21f202046f686eb08864e541ef8330888737ec6fe86eb06060c9c6f784cd09ca13a46fc8df50e0e37cc2628e6b03a211c404789550f250cc607d82a11bca02046f6830303aa04140328d711bd2395416a820d1bc20cc43e782b6883b0c8cb2a42319bbe08c49ca43f7900e3eea118c0fb010237b415183f71bd503ee6fd81051bce4e5413a865b083a37dc87c8df901f637c475b8fd520e637a400f80371bca59dc107915514ea18342a987c11bbe1f0c3ba822f05aa08c46f540fb9bf243e46f7865b272a09d46f38dfb252a0414032861308be0fd426e84411042417c81688310f8237a418f84431bbe075486f95a509d637d46f985471bd603ec37795e28887379c9ca82751bf6184c87c8def08be0fd46fc84dd08822084816881f1fba0984007895e883b196c9ca82751bce) (ReplayFast.packedGroup 6 0x43343d183e5205a37ac0418de5041609e41304159816a37d407a821b01f635040c080f91bc605646f880af1bce01840de80e3019e0c3406487b503b2377c6fc85cb07c207b412d85530b1a114212dcc6b1bed07660578de7016a37d407a8181037a0c340ac8df12d8e40d42a282751e21060605a8df501ea05646f880af1bce038c047808b017a37cc6f0840303b2076c6ef8ded2d8e151422840fb81f2378c05a8df501ea03ec0458001001237840ec81db1bbe37b40b593b522ed03ee05a8df501ea086c0578de7037a37ec14490c5061a060207cc0b51bea03d40578de7037a03ec0ea81d71a82377ca0b8dec81eb03d407c8458845f02046f1421b8c1a086c1178d4084b3084c17182ca845f05646f880e3019e1634229421b8c1a05646f880af1bce06f4071821b08a6481c1fd8df31bde023c01f82850f29086e0578de7061a096c0c0cded0302086c72a4159815e379c0ac8ddf03ba37b418680b51bea07546f180f9045e350423384d104c6185412c8dfc84c70a143b84259816a37d40ac8ddf03aa378c07c84d103b2378404581bd015e379c03081dd1bda0c346fc85cb045e350423390ad0dce032441c80e301c218349c5422f815e379c03080b51bea05646ef81d51bc603e426881d91bc2022c0de81dd1bda0c3440e905f019e3f4c02691311bde151422d913a82b34f5c05a8df502b2378c07c84d1045e37b40ed8de104b205b493c4259815e379c1808deb016a37d40ac8de309a203e48c38d41015e379c0418de504f21072117c0b51bea05646f184d101f202bc6f3830d22e25b1a0acc0b51bea13440578de701f6074c0eb8d411bc237e46f680f50a9a221205ac0af1bce37ec143815904b237ac6fd80b51a8202bc6f380cf01063794105826304c1056605a8d410102378c0578de7037a038c69987c71fba1fdc404822f1bbe05b481f8df91bc205540ac81db022615142a68ded1be20c341f083bd08ae3edc1df8397073600cc202875f06ea0dcc8b48dfc84c71634131422f815e379c0ee8ded061a07646f080b51a8209646f580831bca082c3e388090f861dd46fd80811bc606f406780e121b63f4c1f087c52cee007401b83bd1bd2585c11742638c1a184c7dd8df084b302bc05a8d4104c6096419382a884c7033c8394259856e02d605a8dfa846303c485140b5815e379c14480b501e2378c0ea81d303ae377c6f08ded13b63b8c84787a31fba001481687871f7e1834b0d417f8dfa146a05ac0b5015e379c14481bd02fe37c4309846d2be20c346f6818120a6086e819807a82ff276c0bf418183ae07746f1816b1bbd05fe0bf8df3011e02bc6f382891bf202d40de80e301b60354699885d1bfa06046fb821b213242840398def1bca00dc002912b07f63f0c3a4854f0c1a1864393825926260dbc1838deb24ca37a210dc08f015e379c3c087850f3a49d46f681dd03b63ada0c0c0af1bce0a246fc848100f61e043c2879d24ea37b40ee81db1bbe37842a4923512c105fe20180af1bce0a2407180e11a66481c7378fe10c1a05fc6f7803f08f201dc3c0903b0f8237a40c092110a5206640efc21f05a106062f5867b0c5105fe73792070806038c06784b1297e1464a29929b266e17ac89340b5815e379c14480e3019e5a6c6fe8df909ba13646f88df3080602d423c92071bde12c4a5f95970a3102d605d8df909ba37c405a878109b237cc201807b00ee05fc01b803f1bde39bc25890bf297d02d681d80c7015e379c05a860d04c502d66fc84d90f7d02be05780b51bc602040ea880b1a8102d6057821b037a077c2438d41054605b46fd8deb1bbe0f9407b81dd03b237b41f58de11bf2022c05a8df509a6172c37793010baa24fa05ac0af0436121c6a0816d1bbe0a8c6f58dfb054239ac06790db1fa6007c05a8dfd0dd6110c2aa8df0816b086c2438d41054237ec05790db2cee37bc0c08df702da377c0ec8de1011637e415181df03ba0fac6f68deb01ee0f946f281bd01c6038405a8df100c61374118845f2602186c62486e720621b7a243c17d015d02d631185531cad02be10d81bd090e1e740578deb054637ec6a080b500ba41046f68df90f0e1e143da8ee31bc603c41f081ed12aa17dc2e38ddf1bea07646f0808b0f7a1bf46fe889709c220723dec0e3019e146a057c0af09af03dc07984599bc602046a040b5890e1e7410d81bd03ba076c8298ddf246a37c405a81571bfa11643c740af815e0f941ef8de303ae37b2057c4870f3a06f405787e30fca1e143da90411a8202046f18dfb03da1ef426b8df08f7b171c0408de3064e06f407180cf20a637b41f58df90b961ef46fa86e70a351ef603184dd116e4c0226bc5c7043637ec243881309ae183431187bd1bfa02d46ef81dd1bda37e43af84e1060a1ae226bc0e301c234ba057c327043639ac26b80af1be20ac4108878f1bf625a46fe40af89ae3504820878500ba121c3ce81bd01c2414c6f68303015e1b746fd860d1bf2137440e800d21a102be6a08487100a06f40578de489af121c3ce821b1cd6038404082a11bc637ec6f289691bfa40f46f482191f4a37c403190531bda1f8416982cb0cf637cc04784d72d5d414e0de81dd03b6377c91a937f1bf1121e10d8e6b037a1e043d787df2082350404082a30542378c6f58de507ca03dc0f685c7090e3e646f4903d85fe)) (q (ReplayFast.packedGroup 6 0x32602f8015022603247ee895f1bf104aea4695390c4e1c84095415b89ca37d203ac0751bf204846ef84cd039e13946fa80f5022600542748df3011e4114069801b1fa60eca03ac01b093e37d47dc80751bd600c4228852d0a8a114c0908ddf022637e40e7815b1fba05c426b860d0242377c00a8d33262e379c0608623024e37f46f084e124f101d624f8df5004600a40578075021e086c8a4449f9bf203d401884530c1a114429685450242377c00a81131a66073c269906b01164cb46f08de7024e0302243c28104c6001412e40758242377c089803100ea0c5418b83131bce37b46f4845108a6151430692f108b31e8470a40758242377c00a8113004600a405780e710ea5acc074810b1bea35046f1816b038205548228fdd00021e1c07c807483171f0c3d4818a887b1e5c6fa4125807e1aaa090c121024a169221ad69d1bd60a14b438d40867b02bc14182891bd65acc6a04309804600a405780e901ea039c2738df4845f020c6a041bd89be09d421e8d4108ce1ddc091c60f1bf5030630e86250e4d00560178d3305fa00540de8dfd04e603046ef8123024a02f2060c02905fa008c05780c1037a37f4017801504e61b440738dfb0d7a09ac1178df102260c2419e8d4102e20dbe9c08df8867b020415181091bc637ac6fa816d0dde11944ef430980520bf401180af018206f46fe802f002a09cc36880e71bf618341178df1018e02e43d28fdd10461e1c13d827d88ca1e446fc427b9bea490c08781091bc637ac6a0816b08da58320dec22f002a02e417e802f0d3e0c146f5827b1be637c4139826b2032183413a81bd1bca35047e58dfa84f70c146f5830b1bd20c446f6869f045e37c4060801505fa00a401780af04e609ac80c8275037a37946a08dfb2c6e19f43e783d9210252346fa83510cb6454a117c01504f637f4188822f1bd909ee017878e845f00a417e8023015e08bc6f984e901ce0054017830b060a37a46f5826b068e0d4413e82c8845f1214060801505fa00c400d8023005200bc0578d3304e609ac3c785eb2316189413a8dfd1ffa1a1c346868f1bf60c4418282c91bda37ac1b7968310ea406415187271bea37946a08f9d08fe00f482e84351bdd030600a80c11bfa0c2c6f483051bd63fd417296908183005417e802f04e603042768df109d637cc1fc8df909ce37d400a80c7022600c400d8023005234cc3068dfb08ca110440d87a9045e0e6c1b7927b017a04a46f0422f81821b6417e802f015e0b446f4830907b637b2060c01505fa008c014802f015e039c06082d11bd20bfc6f5822f0f065ab2117c6df06aa09b2060c02905fa008c00a8031003600bc699836f0a6209cc05ec61b2b05005617e80310036008c014802f015e379c187830d06020c1c6fe8ded1bd637a420e8df5002a2254b598de31a8202f41b783a901820b2c9b1833d1bca1b8436f803d04f637e43b285cb0a62183406380b91a661c9c8b48df11bf6119c75a93091be6127c97340c19bce0c1c6f4830d1bda02f41d4830f1bfa14c4b5b40bd9bce0c046f580af00520bf400a830d1bda008c07383071bd200bc7fb834b07a100566f3830d1bda0bf4057801507b60c3c6fe84eb1be613b46f883f91bf2008c20e8df5060e37a41868ded018e044c1cd83a91bc249ec3d5905f26364b8200ac30f1bfa13ac6f984ed1be20fe46fc8023083a37d41838de9060237ac1868ded018e030c06080bd05fa044c017875d0daa0b2c16882e307360ea46f28de1041649ec3d587ad002a210c01e85c11a82172c117441d861e37f405784e721910efe308830f0512097c3e58835101a16e215bc02f015e5a3c26a80f50c1a00cc699805f102a0adc6f383150432099c31293031bd237ec046830b0dd21e644228841105a1ad433286671be613a424e8529093e5a7c28042b7902a03d4104802b004a02bc18782b7011a023c6f48df30626084c2748de52d66039c6a0810b04f6378c12f816b20761e0485042b7861e017c26a80f5041220748388264843b135426f84db1bea37c46f9809710e90046191803d04ea03d40578dfb252a11fc20e8077217a1e043c3810b06a220643ce883d0f6a378c0be821d1bbe0efc00882b72d863e646f4421d9bc608746f683e10bee37e210ec323015e34cca6b8df90eba1d9426981c50b96170c2a29535043a186c13943bf815e45dc6f683d104fb535c8f293251689053e0e6878500be03d4b558de9012a1e0440c814f015e00240088003108a0c341818de71bd609f46a082b725062bc413a8de51bf6107485e83bf0216378a20ec4ed0cb637c21dfc7870f6a07340b583e122b20ae62d781ec856f1834311886d1be109f610c865e800f073402f80f50002001c001803d02aa37943d2904b15e2208c306886d1be2188c6fe84d506222072131c28111b5098627680af06324a54b59425b860203dc0e0820b04be1f1c81688391bf2134c97e85cb011e37cc73785450b7d086e18c907683b31f2c81d88230f0211040038078837b0a8c315418186160ae20acc0af05fa0c14b598dea81f74e94b0d40b584fa0a0c6f280831bd502be07d8d41015e02d46fa80cf1fa601346f784711bf503ee05780b51bea03e623f8dfa815f02d46fa96c5016a37d407a821b01f2378c07d8d4102b237b40ee8ddf02da37e42e581db246a37840578de7207e) (q (ReplayFast.packedGroup 6 0x2fc21e421b821237ec94a8065015e184c3078de71bfa0c8c83b40bf84ea02046f180bf1bce0f940948ddf038205b41dd821b1be10eee6fd86ef09ae02046f183df03da1edc3f38a9b12d237a47d28dfc843702046f181291bbe05b40e083e509ae37ec1dd846509a207b43dc930c817f37ec37782750102378c00980af060202fc6ef83df02de37c412d87e9106a4c3c6fb847b0435096e26b80812d1105be18084d108ca184c986883120be41c489640bf8602135c13a8dfb0102378c0e080bf1be213442329618817f0f7c0408de303820c040308dfb0dde135c13a80bf2d8a429a05fc0811bc60704180806109ae37ec04780bf001637cc20184e904b637dc23d816f261a20c4aab90710a8a445412f425b811e37cc27484030102378c94a8065002634cc73792071fc2153c306926904b63792223c0812d2d10fe27583192d650f7e0408de30777172c6fc43b38102378c2688df92636172c0ec436f9be2379c180806301ea133400980af2d1a37f42758df31bf2023c1fc931b06dd0e766fe84eb1be637e498d83f9011e018c07a84cd002602bc10c8de905fe0dbeb5e881d20be5afc21f43099bd61bbc26b84ed09d237f46f98273042208646f28de9051e48fa13dc47f00ba023c18284cd0f261e54927803707f63f62132cdf909a603d46998af11bca00f413284ed09d237f46f98dfb08fe0a54374807720ba1e2c6f7883507f614142e48df708aa153c2a8901504e5099694a8011815e004485e422f853a37ea008c10b1bc605f45788de5007a042c6f1810f1bea03a49dd8275002201cc6fd8dfd0f1611fc2a58835043722346fc41738502135c00980af0f0a01ec0ae817283b34c346fd41c79bbe07343e441bd9f8637ba0c5c5e50c1104ae6f492711bc104a600980af02b902ee8138d4080db37e44058ddf252a135c6f580f51bea02bc03680fb10ea37c423680bb025604a43c880690c26379a095c46d103e208c7ee878b2702000cb5040fb9a8203c46f184d71bd603d46fa80bb01d2004c05780e506320c541898dfd1bce37a430882890f821f2c41180fb1be211b4091926d03b20fe41fa85451be637bc0af84b102e6173c28b40fb9a82135c6f583151bce0a2418c8dfd0c220c4c6f487c10f8e20e418b8ded01f6004c057815f0a8a17146fc40fb9bbe135c6f583151bce0a2418c8dfd0c220c4c6f487c120761e043e38fdd062e37b407a8df5016e05c407d91770a8a000c03c8479273237ba094c0af01d203d46fa929509ae37ac10d8dfd10ea039c6f884e302460fe46f9412787be25a2091c46d2455048605780691ae237a43c487e70f02204c02e929501ce42f419183211bd637f46f684d705361bac26d8e8f12d20eec7754075821e086a014c32310e2379a009c0751be220bc0098df8802b05c403d401380263784094812700ea37c40908ddf005e34cc2a6812b1bce00a4190827304d602f413a8dfd002a135c6f59019054637946fd8d41007a05c440b401580263784014802f0256379c19082731a6604a409380bd024637a40468dfd0c1a09ac0908ddf039e01d46f8854d00be0054089802320921e6c0de88231bea027c6f9816d209e378a091d2dd210100a60958de700ea37c40118029015e062c07480f509ae37d46f5821b062a37f4091827a831737b403a8df1022604846ef895f0f4a208c825812b1bce073c2a6805f002a00bc83596ab001a37a4223831b16f504ae0958deb00ea37c40c58dfd0c2a071c0908ddf039e153400a811304f64cb483541c780ea37c40908ddf02260c4c6f4845912bd062e0958deb0242377c0e780751be2153400a811306320c2483580131bc200bc046808f1bd2062c6f9412b8242377c0e780751be2153400a811309ae04ac6a080811bc608bc6fe81c702da41220e3c02f011a023c6f48df3038e19ecb07422f89ae04846ef81cf00ea37c42a680150c2a5a7406441c78026378403a8df10242377c089839b075237b44af90e7231d04ae26b812a831719ec0cd82d0825704846ef8015039e428a064ceb92bde111a009c0c9002637f40958de70242377c0e38015005202bc18c830903165acc8518d408317004c6fe81211bbe071c04580751be2017c00a84cd09d6139c3cd8df31bf237d441183f90a9a4c6c21f40c980ea37c44178deb09ae0322009c18b1bd6135c009418b845e01d46f8812b1bce04846ef81c702260c4c18b8de91bda0e740c5887e845f01d46f8812b1bce185413d801380ea37c426f81211bbe071c00a808b00be1e6c4118799205a04ac6f386150226411481a82652d3a004c1058deb08823794038822e84f701d46f881211bbe044c0118029015e03a407a80e71bea138c6fc8fdf1be504ae017812b04f6135c6f5827d862a09ca13dc12b019201d46f8802f09be37f419182728257061c0908075025609f46fa818707660c8424f81211bbe01d46f88113004600a405784e72b4a37ec0738de304f604243c08d410f3a05ac1b7427d830e0ecc190849f0c1a04846ef81c7011601d46f8805f002a13443cd882304fa37ea24fc07502420c2409543b3876637ea064c0751be204846ef808b038e03221d9c18700ea37c40908ddf004600a4057812b06460ecc26684d101ce37d4921810f0212378c6f58d4102d639221d9c12100ea061c09583230612377c0e3808b1be2) (ReplayFast.packedGroup 6 0x37ac0848df5009637c423284d10c1a02bc699800d1bbe0f7c986883120be11142a29534801b02d405f8de7021237d40838deb01d218340258df1013e37ec0408de3001a0bfc8be400d83821194268806302de2064422800d088105be37790a4817f012c6f88dfb021237d40838deb01a6034494a833d02dd02d60258df11bf64a5405a8de7017e0344069810702120cf46f58df502df0f7c0b740bf809637c46fd80b51bce184c0308dfd252a02046f18065015e02fc0ac8deb00ea10fc6fa8df309a211941fc8df908823f3444641599bce012c0308dfd252a0194057815901ce139c1b78df482b337ec141804b1be2184c0308dfd0102378c18f83251bd237b43e08fe7110102fe0258df11bf602d46f3861300c237f404f92950102378c03280af017237ac37782831bea139c07383251bda0f8c1f58ad08173012c6f880611bfa027c6fd92950102378c03280af00ea10fc6fa8df301ea134423283f91bf211042e5905f106202e427f40b580c237f404f95e6809701846fe809f016a012c0ac8de5017e379c2e68c6e817f37ec0308dfd04c237ac05a81091bea1bbc0ac8de5051e02046f180bf10661f9c4408ded0096034426b84ed015e34cc1808277066a0ccc6f483dd05a619e4a6b83d108ae114c1d294b682b3012c6fd80611bfa09846f580b5021237d437780d118f2379c1808283017e20cc3f3825a817f012c6fd80611bfa09846f580b5021237d437784d709da0564229404b9bf601846fe82611bd602d40848df50dde135c94a8065002618343118de706020a0c05f87e30fd241c441a825f0412082c6f2804b006a05661fd84031bde37cc23895e2817f01846fe82611bd637ec3118de705060c0405a81091bea1bbc12d40b580c237f41308deb09da027c6fd92950102378c03280af01ce0bf4191831f064a379c6f48ded0506083c05a860d04be41c43f192f5066102d60408de300c237f41928ded063e37a41308deb1bf60c8c6f38283013e02d46fa86ef0e9e2202030c09f1bf6018430686110c1e379c6f881591bca31e406880be82b337ec030860f1be218446f3860d013e056406885cd04d905666fd809f00c218343078df10c2202fc6f3411785aa0cca05fc07f245259ea05ac10907ed018605a8df51bf601846f8809f016f3ef46f7845f013e3ef40848dfb21ca3794b3b829315b6526c56e40b580c237c46fd885b1bd6041c374809f01064e746f282930885018604f8dfb00c2034c27284e91bea37cc05b8deb016a020c9ce8def098a493ca4d967708e2319a05ac0611bf602dc6f580bf013e02d49148de6817f02046f18df909ca37d42e5809f017e175457c40bf89d237cc2728df501a6027c6fd8083273a59dc262924f29362baa05bc06109d237cc04780811bc637e40e284e51bea172c6fd86e901ea1334069869f013e0c9c1828707016e23f428180b9a73a493a05bc0d3013e37ec147833080c337ec0308ead00c237ec94a80af020e42f405a8de680c34a5405780611bce02dc6f58107217902de04f80611bce2ac40408de3016e37b40e183e3017e37d426a80b8817f027c53040b99bf61bac193869f013e37d438388ff11fa0f0205bc09f2c2901866fd929502b202046f18df9038a02dc6f680b91bd6135c3758061110102e66fc80b71bda1d7c0408de3038a138494a815900ca02bc08390c71bd21f049b087c70f9603d441c880d1bea1ae435d86e70cce146c6f985c721e65aa205bc4e11bf64a540408de3015e0b346f583172d650186030929500ca004c3f187df20e23a3c12f930b1be608246f28403009600d204fcdfb252a02046f18065015e09d405f8deb054a0a8c6f28de7043602e405b80f51bea01d46fe861126161f1c404809f10ea0c5c6f683e1022d027e13a80bf1bd60a946f282a31bce02bc6fd929500ca086c07a8df500ea37f4308930b0f8e202405b80b9020e02046f18013013e431cb598de9062e37b41f087c5077a37841cd81bb0339027e6f88275017e37ac1528de50546379c0578dfb252a019410d80f51bea01d46fe861126161f2c411801309c637cc6fc927d013e151471b421b817e37ac1518de7020e37ec94a80811bc6019400980af04365acc26683bb01861074187830d1bea37f46f68261087e44246f88df31bf211941fc85cb0882207c41c96bf0b7d0eee6fd9295015e02fc6f5821b2d6613341518de704ea02046f18065077637f403a82611bea37c46fc84650c260714af843bb9bf64a5405780bf1bd6086cb5984cd0546379c03082a51bca09d40408de30c224c2c83883bb2d2a20721ddcdfb1bce184434f808f125a37cc274862a843702fc6f582a31bce09d46fd80811bc60bf418c8317062637f46f68de90c22070cb4d9360817f02fc6fa810920e637ec1dd8dfd0dd64a5403280bf1bea0424057821b09ca039c17e84d7064e09d40408de31bca10f46f38d71064209a41f58de905e60f94223808d05aa419448390630d5e2cc221ecdfb0dd60bf426b80811bc61844105825f1fd241c416a87e31bd2220418e8dec87774a5403280bf1bea0424057821b09ca039c193832307760aa210dc0bf1bea042426b8275252a02046f18065015e37c410d843d1bfa139c0738323063e0c946f38de91bda023410781c3105e4c4a21ecdf1017e37d413a8dfb0dd60eec86d84428777)))) (q (q (ReplayFast.packedGroup 6 0x37c42748df3011e1e6c4068843050201b46fa84ed1bfa1bb483182d31bf2039405d8de91a6649cc35b8df70cca153c2a89638817f004403b8de70602135c0068d4100ba027c6f884e91be637e493b87df00da37d42768dfd0dda4c5205dc06d1bea00a404f8df1002201dc6f38301001a350414084d700ba02bc046820f26c220a440e860d0fa621043c280b71bde0fec903915508a637cc6fe80e50cce1bb41e082bb0d6e0f741dc91171bd902de01f8473107501b6014809f1be201ac00880771bce0c040068d410502135c02e80af09ca01b46fd929501ce0c7c6f4808d016e20749b087850c1a46340de40b780da027c6f8806b09ca02bc94a80e7064a02da036c06d1bf502e6014801100ee379c180800d1a820a0426b903480db01b46f9808f1bfa027c6f884e50052004403b8de7060200346a0828109ae02bc3088859206a02de6f681d11bf101b604f8df1240e183403b809f1be200446fe806d1bda00a46f38301001a350414084d71cde1514b638ddf0aa637dc6fc81d11bf612048b1406d813e37c420184e5005201ac0068d41002201dc6f3828109ae02bc91c8de91f6e481c306806d0f824d6c6f7903b007e1e0413184771bee154c05ac8151bbd00a66fc801100ee379c18084d7001a350414081290052071c6f6809f1be201ac05784d309c213646fa8dfd1be60c9482840298252377c266809f1be201ac008800d1a8202bcb4d8dfd1bf2134c26c8df51be6414490380290d9243a46f1409f802602bc04f80c50169027e03b8de722e200346a0801105020c0426b809f1bf502d605a9139105e004403b8de7060200346a0828109ae45c406440b5802201dc6f3800d017501de00880b5064637f405f8df500ee5a346f84077816a0c8c6fe8011017e37d437683211bda0c6c6f482fd09ae0c9c0068d411bf61c1c14d847f15c201dc1348de5240e02e203bc08d00ba00f414682d5041a01dc3c087890f9a1f9c916908d016e0cbc1db86a5108902fe05a831b1bd20c8c6fe801109ae00346a08dfb05361bac05f8de520ca02dc33286670fc637cc3c28c51231a37ba05fc011016a0c8c6fe8dfb0dd600346a0829b064237b418d8de900d2004c10880b901ea42cc6f78479017e2b84aad920715ba183c6f840f5801a350414d83211bda0c8c6fe84d704d2481c6f8812708da1f9cb4540bf801a350426b8c511bde46343c487e7263102e61088011001a350414d80b5063637a41918dfd05fa039406b8069002637cc3338121231a37bc02c803507f610046f8868708da183c56f8269192101b6036955b18a102d60348011001a350405780b51bea41446f980bf1be20a5c05c40bf816a37d403480af09ca4a5407340b9801a3504b5c80b51bea01a46fd83f90022135c0068d41015e4a5407384e71bfa183c375968b02461f9c41f882312d219843c59698816b01a40088327015e37ec94a80e7016a0c246f8885b073a09ca05ac00d1a8237ec23f80110dde0a6c27884d7064e004c05780b91be2188c274844f1bfa1c1c6fc8df315c2099c0af80b504f502e630684cd001a350423f80110dde0a6c26b80af10b637f427586d11bf237cc85a882120be1f9c418930d111a171c6f1820507ba589c19b8de905a63fd205bc2ff022d00466f580111bf502d60e78dde81033e9c28c406d89621462031c46710750186b608de2809701ac073802d08a500460068d41015e4a54025860d00c601846f3806900222bc46f2806d1be2183c6fe8075016d01b618a800d1a8209940ad406180964a5405786110c2637f46f88319220d012e025806b001a35046f8846d123d012e0068d41053a012c6fe9295001a02bc0308de70102431c0738de901f60c5c04687c11bda41c4b4d92751bf10186036804b1bfa4a540068d41002602bc85e80b51be240646f28061017102d62668315252a004c05788750896113c6fa8df9016a00dc15b8fd8816b00346a08315252a02bc43a8df508fe1ba407a883b0f121e2c41f88350cc214143a685c70b92201a036d295001a350405780b51bce004418a8af11bca01b405c8df110ea09946fa406d801a3504057964700d902e60068d41007a3ad46f984e3016f196c6fa40b5809637f494a800d1a8202bc1878081218e039c6f480fb0f8240ec3c080b51be2137c04f40b5801a35043cf800d1a82049403b4081861e4a540068d41015e03942668081013e37c443a84e91bea37e46f986e908fe133c1df81cb03a2083c6f08ded1bd20ea4932820b1bc9027e2368770810300346a08013015e01860ae806c80974a540068d41015e01d418c8df501ce03d423f84cd09da13ac6f88df31bf242d4047882120be208c816878b00c2018c75a803d1bca2bc46f392750f82012c6f68de90daa49941d483a526c5018e0068d4105120a546f38af11bc90186057929500ea37d40068d4109d637cc2768df1216a208c3c5905f011e37e4266847f01ea0c6436c804b1bce0184117807680c300346a0803d2d59012e0068d41002602bc144927500f637b4b6083d907d2378a006c0b50c1a003402580b91bd5012e05a860d009637c404f8dfb00c202dc6fa4061801a02d4306804b1be201846fe8dfb252a019405784d108ca1bbc0ac832301ce13ac1d98df310620fe4b39400d9bf6041c6f58299016a01846fe80bf1bce188430d8dfb020e) (ReplayFast.packedGroup 6 0xc400f8144801b00347138e1b05aa388a064c0c91c8a05e46b640c982d205c46ad40c793ea11cc6e140c58d2a1a6c28c40c39ade361205fc5230e6647c42a085650177103cb3440b98a4258ba05bc6a10c7a1bc205ac6990c1102be38f871d028215041bf80a1881e569a04fc2b51e55023e2cf853c811b28dc5a7408b868a0fca03dc64d0bfd01de34782c30d0901ce0a1940323cd01be249914e80db09240a1837e80c702ac068810311360b2a030ca8f0b66335201bc68d0d360eba014c69b2a39005635085e10cc5004e34c824126a100467238175030605ea007c32524d500360068f1b05b23bd2006c2db05ae3bba005c1db2ae9002618c86fd06bd001e34d84ca800b496492d93a7193d000e346918a8003003c6f381291bbe00346a080051bc605ac000800b01d2004c0038deb05fe0c0c0018de91bda37c46fd821908da5834008878122063782003c00f1bce00040948ddf0016001c6f487d12d59001e0038ded001e379c00481291bbe00346a080051bc605ac00580e9002608640088de1215e00dc01e8de5053e0b8c12840078016043c6fa800f1bce00240948ddf001a35040028de302d6000406380c301d20c440038dfd00e61e040a7934a802349c4050921e801f00140008013061a0c1c6f68de9001e37840dd9270801f04a46ef80010016033420e8df5001200346a080051bc605ac074903f1fba1e1c07c807a801300341178d40800b0004005810b1bd60c041818de71bda00a4000800b021637ac17f8de9060a37f41808de7018e04a46ef800d1a82000c6f880050f024f5cb5d40058016490c0068d41021637ac0018df108ce04a46ef80e90029000e00082ff1bd20c146fe83011f4a379a000c00b0002001400196c5248500160048deb001a350414080051bcd000e000800d002237cc6f1882f1be204a46ef8d41001e379c00187810f3a40ec73792070a8a1834b5a8872802313646fc40039bc6003c6f381291bbe00346a0816b0012002c0888deb000220bc6f880e900e601840018def1f864e643068545262e3f74439400f800220bc6f8800f1bca08443c79148801f04a46ef800d1a8205ac0048deb001603a406880af2c061e043c487cd0fce00446f492f5001e37b2008c7890fce1e0440980091bd600044178df1001603a47cc8fa50c1a37f46fd86eb12d20ccc44083dd05a637b4a6b8ff50eba19943594005801237ac000800d1a8200147bb40098002002c08796c51be90016108800b01a200346a0827504da00140088dea800b002c06880af021e08746fa8dfd09a2188c6f84001801200046f38005005309d40068d4120360a42002c1291bbe00346a081712d260012007c20d2201001600480011bce00140078deb001603a40068d4100ba408401b803f007a023c6f740059a6602340458de91bc208641d4921f232e4f92000c00d1a8204a46ef8171001204a46ef800b01d200346a0802907ba00043c0878700c61ed46f181c1057241b2000c435001603a40068d4100e65a4c000800480c740ec3ce81291bbe002c0068d41002607dc8b0903f025500a600481291bbe018c40a8005805237ac21a81291bbe002c07480d3001a350402e8845103a40849b5878120e200142a2807b04be10ec306898480c702340459220805304a46ef800b01d200346a0810b1bc60704851400f8252377c005810b1bc607040878df501d2034c0068d4100ba21148108781000600fc03d90491bde119c2a2912b1be100260948ddf001603a40068d411bda07340078deb0216378c0b580091bce18bc1448dfa801304a46ef800d1a82002c0078deb0216378c0b58ded01d240646f2803d005222640398009039100a60068d4120320a42007c00d1a82003c008c28d050201b46f282111bcd003e00580e9001a350402e81291bbe37b40e68029103a41c482588450f5e1e0406980611bde01dc6f3862f206a121c12e80110c1a01bc007806325e237c42a2911880ef04a46ef8ded039a00346a0805d001603a401488450f0201846f78077006e00f4047cde50422002c06880cd019600346a0801304e6183401a8e2507f637cc6f8889d1bf501de0948ddf1bda07340068d4100ba002c074802920ad01860068d41007e0182014cded0252377c00580cd001a3504009808d011e00040048de91be600a46f28213216637bc03680610f021e740b8917680db002c068800d1a8209d4140826b1bcd018600580e9001a350400980af016e01cc9218060805337b40068d410252377c0b8800d1a8200240948ddf039a002c07481552066580a008c1291bbe073400580e9001a350402e8013015e37d4921810f1bc637ac82c83e323123784b58906c8017004c057800b1bf2073c6ef815f001602d40368df50052027c6f880771bce00440068d410aa637dc6fc847d0b9205cc41881d8801701b46fa8029002201dc6f38301001a350414084d7017237bc01f8473016e1e543c0800b2076097205cc09f1be20fec05d8de9012a01b46fa809f1be201ac00880af0172114c91c80e708a237b418f886e8173027c6f884e91be6023c05f84550c1a02e205fc00d1a82017400884d700ee379c180809f1be213a46f982811bf249dc3ef806d1bea13b46fe86ed066a0f7407280af017e37b4062875d07b103162a2801100ee379c18084d7001a350402e8029013e)) (q (ReplayFast.packedGroup 6 0x1fae48f87530e821d0c495806b00ce019431b892508763a946e38171116106a60d48d428fd3019c0328e7b1ad21f9e0b68d7e8fcb1a548e847e38d421bc23f0c17b0e424722163c7250a620b1c1d847df80ae529a3e9c73712491f46157862d06a6001231cc7d10c7234543288c948c73191431c8c8e8fa32b8c5818637160d13b62768dd32b963dca3e7c33d1ebd1f2e77d82851b451f2617690128f8f1c8c38f87250c5a530ca9c47c38e4a14f23dfc67f0d0a0c7cb0447b9863a145a3dbc1270f1913b685c84ed1b8d19a635086690de11bbe7af8f530cce3c82374c6e90dde3cea3dad3e505e91ebe4b78d19287a349a3d6c10507e51eae3ee82dc8f1b1e34a1a93ad191a1964580478d8f56327c3c68b0a8f574eac9d6864b15c51ea604d80008f4b10cc21787a38d2e4d423d0c76707b51e7e22f91f68f37020c92f83f28f333db47bc845b1f090a86150907887af03548f683d68a071cdc28147978e4e14c6298852f00691e565118a3f0722294a12fcdff04be38042558ea68f271a8c7ae47919dce3b7c30a8ec68f17179430d83308f131dac2e983bd0ba101de03b84eb23551e162d685b514911e0e7cc82a68f03167c5504777970e53546304775aa4a376a3b9d6291aee07046b0477182e205a46aa474f9c7e05e46b346fd847a0e0237dd0b703751b9e6838d088d9f13acae743a783b60e9c6c84669894219a2364d42b233e51b2110c22123711b0e7b78f270cce3d9a0e2c1c5039e3a120cbc19724211b062da85b114d11aee294855c8d7351ac2d991fe8d6f17c424d86868d6b3aa478a46738e4219cc2d446b39f0e1bac79a4573821e146a1b7c5451f2e321c2b989e0867b0dbc19e46af87da568c1f946ab8a1a1c2426381010cf11a9639285250a4e53a48d9467d9f2e281463e858719ed19ee38f87230c5119e62639389098519ae31b85dd1ca11996275849c8cc7124c001466190c6596232fc38512ed196e367918a8c5f075c8a8462183ae086a30dc6d32315172e51e85cb147d03ae075928c8c13393c0ff85d28bef17dc51c8131025e2e022fbc9ff130204d44d545cd8b1e152494d45cb877229522e4ca5b0b6616ac52e45c58a1a1c222dfc5290b7e168a2e1c76b03b6086a2e0d3310a8116fe29492112302156a2dcc52924221d1c3b5944b03b636422c0d2d50aab4604908454faace30422a5c5610aba100c2748fe08a9350e490845478a52426c9088747237246042b192d50d9e514a296c3b9210d145e38f87190e4a077a282c7230e3e1c9410f93e52c1e18a2281c73317f514063298826877b04341de43e3a1e20f8a19ac633066905be31e816e89ff1cec52f44ed88ca422a26fc72d1ab9136e2478c5289af1a448f04447805e111a0e6c715039905fe087817e822f1d2408b43618c46151a004c10f00110a8e151836089a717aca0044cf869a57aa0d8c7492bbd02b60d880ac89971a2c8a6449f8e8e456a243c5212c4111ae34a955488b31a24a97444780365502222c36929cd110e00d9104888331c463d443faa12542a21ec5e7152510d63269448883b0fec202854087f3015480643f7828a052402b9202818f031c4fa846b08c611746dd40c7818e0fdc23b846f1b810fde7b0847d1b6d031e0638f62839b1c6c39181cc87cf148ca2743e589e21bda1f1cfa7075d0f86a3786de87bf1c7464c43c186a252221dfc69b2025054e34d911a82a3054c0a88772877b139c007430d861a14ea1ddd2f9076f074c9cf40c7818e3dc21d9c699068a51921d4c2ff1f320eaa1cec5fb253a0c221b7c36f1a461ab4693436f8d461aa4690433d9a4a34ac3508d2880bb022402e80eb269905fe273817e866f124c2d18531028e015c02792ca866b1774a0e88a126e10cce35193fb25ad0cc6342867f063e1b8a197c5750b010c6e02b90608623148c94d858f22ea0ff4628855b21ea175a186c5d1290e174a184c36706ed0c160ca909286070a9c17fc32104e50b9e0ed83d885c3531c1bd42d98b2a1d5a0c5c68b03150b3611588490fd6503c2fd41c780de1c848ea41bd838e06f215dc3950c9e26f215cd46118e6105465642b7986616ac61c429b99e216ac6874299832a0f6a14ac4d1230d0a4e0b581c121210a4637d875a851f148c8e440638bca01bc34b818b2596084c02882e700c50a0e55b915085031d1413dc6d90ecd09e6035953684ef36ec2528db884bf37fc74b425184a2097c575426d93660e3c5d14265a2ce1142131c01d005e051a130c0d127dd097e56a825108262b6a12ec13d026e256a12dc057226909469d48ad4845f1a8ca6d421d8e8a1daa10dd1110ed508660db804f0369083e15a946c8417047ca1842098aea10ec479900e83b319ac8ca839e83a31a5480940ffa376092c05a40ad81fe013c05641cda2ce11520e5cb9317510726344868f06bd070e0e186330c7a2b6a0e3c2871b11070e56e864915fd05be31b86451601001600293b102de19343208d1282df4ec40b78d1a837b362414282791b1905ee346934682e71c4c7d3416f8bea4ec4a3f407b80f619345b9415b80660b24167831f2721056634a8d3482ab00bc00d8254829f0b842fd412ba376181a094c3412c89049e34a895c824b1b0c36041238c0e1c8c1bf4121884e150208bc5ed25c503ee1c989ba81f31a6c17d40f586560f9c40786f281d3) (q (ReplayFast.packedGroup 6 0x52c962481b89f23da240cc3850706261a40bcc750d264744405cb65071a2752403cb470fdf0e344d947eb8e261d9a3f4cfa70e26408c07c92c104261fa4168960f063a1da23f4cfa70e261afc3b3465b8d1a196a367c6cf252d1f4e3f7886129b51ec62ef92848f570e1c5b247898d3602a417c477f8efa213437947798726277a37dcbc70c8e2f22367c7ab10a11abe11e834507020ac482a83f28d4f005c3a292dd05021dac34f8325285e46da33ec2c5188919de00b959306a21aba031c42500c519d68e4962d0e4201be249806f2c0e169a20dcc750836323a2f9c0170a6256ec01a45718e421c6c2d186770ecd157e0a5860889fb4f2c9ff8675279113ce1c38b6688331cfc2ca836e8823005c2f9436f802e4a543c4876686b314bc367876684ef005c9264257802e08cca7485f10f2d089e1b7867c82ef1a2449c415199321c4c38e83c7043a1db49e185a30eb623bc3499192829716743a392112aba4b5206dc41f0a750336109825680d7005c09e952c80d350a4329877880cf2e8c032cbc9072626ca02dcd7f02ee05b46ab87b11ad1009e13b8d48802f016c00b8a85002e01a403282ad263900961d3939e802f005c492806b00b61d0c03395bc804718cc95e401780b61d5c0138359004a005c2a2805b01b603342ca89271ba2216401191e5028208040a8943b2b91008e00b80250046553c8e8932b2371008e06d8023107d009e1ac8025002e151402d80db0046089c2ca89271ba257349f083c7202646e49cf932b2a9e0672012c01700b6157c1134017844a0d6402d8023002e052c2088027117210641f7932f076a051c9929007004a25444a593eb2546253482d89488833250c27983588823151402d85991fa21062013c6a700b6052c11283590046005c38f871b0e7e1d041be8147223607ec8e59357004a20641da94b51266009c405414b8a8a104402d806b00ce019401180170ae2052c27e86fb11821a9c3a0931d102e1dfc3e98011264639923e9c05b0e52173c41a88328eff016c3a0806b265e233c99188d50c7a39a237dc05b06b2005c88d81fb155255ec471921c8d4f1d4c02d44fd802e008c0a585450ae20d6445c8943265e13ce0fd886c8833016c48a8dd08823159411342938bc23bfa113c75700b506a601e8292807700ec14941859ae605f474240dfacde35aa02dc35900b603340c2872d01be07ec3ad95c30282553c37d838081bf22c442180df06b220841a98573030a24d402d806700ca247c1c6890b1bae0504064415180ce0194061932f0a7205420c2c84306b220841a980df00d6019c03281850ae616840d480111b961d6c9ab80c7123d06a60c285a1126a160c42180df06b220841a9857300d6019445c88c7018e34fc41a41859162016c1ac81fb108620841a98023002e4cbc6e5814b0eb64d5c3f480df019a247c4918151082e1464990892882a31fa403580651cfe206c22d84732cdd016e458882106b2570c02d884306a6037c03380650046005c0a88147030a030c2c785731076247a0c2c05b0046005cae18151028e036c06682010b1e491a0a8c82d06f9016e0c28067002e008c02d814502a201942ce8010830b148c02d801700460514396875b0a824cac2d14151926a016cae088ac80b724d4421882106b2016c1c0806900d60df49db822523ba0d4c40388b1126624a44958fab10b503760b8816d1b0d016e49a805b114e21040a8884306b220841a988d5064e0374447877d0de61a7c0a8884306b220841a988d5064e16d445f884511a632dc35088df25ba233a0a8c84306b220841a988d500d2019432382ad048a232202dc9350fa6008c00b814710420d640668843068a02ac1a9832711ca2494499857900b6019c032818502fa06a202dd1d1124a15e4421835910420d4c4998345120622943e9832700b6247c32994291112223c424877d0dee1bcc27b84fd09e624844229321125e1fac494883d0d4e104420c822702a10616096891f285221c4448877f030921c603580670ca650a4447877d0dee13c4233881b0a723a82437c4b30b45208641088f890bb092c34c9530900f09141ac835310de2174403886f8c6a191c4b3486d8b66239a42ec35906a609144b2485bab72249242cd3292025211634691d09017232440588ce90872084a3b88f8903701ac033806526ea53dc40d8e9e908321042c585751189210645c8579128d20f641e891e907f06749cf483d8fa624a403d94b1082a24bc34689208f871f0c1be483b9162375c73f483984020fca41ad3570eb520ce03580652676398c72d84611ab52036406837e9063050440691b2903b05043e191b281bb1f4c3a8402586b203740668017004a20748e8482fa4320fba40ec3f305da20741ae482d80d6019c9b74829807a5812413c69323a1208e39d94dc904324d41ca88b0903f051c1bf481da3b60952013d0072546009c495481b88e635aa40cd1c106b1205e4898358902b05042a048138d5a4fda407c6a12945203639285409017416c46f48098282150a403c63b12c503e605480f886b324641ac8935072622c2402c51f0e7a177420b902e804f10ec48f892900d6019c0328027002e10cc49184171b6e05c474a455f8b2a157c2b847eb92524b5c497435992321fac03480651252201447c8383037a4974485824b06b1201695188f71215) (ReplayFast.packedGroup 6 0x1c743a387452bd2167c113944f000a3e14757911d10fe3e0417888299c7212945dc42f1815a41ec1788ee51bb220a477c4665829624d449d872d0eb61a3c49585232522250c8ba909b09e619924a1c14b0a4624ec495859f125124fe6ec81711d5d0dce2b1924524824ccc46f802b06e524d60a5872d0eb61a3c495893523e124ee0a5872d0eb61a3c49589398282576c49ac59f22ea426c27593d29257109c0a581fb0baa46e42718519021e2aa2491c225001919de1408676921f59448dc44279746052c3968427121e0f8c49a892b124524d62139463029524be550928e921f243c4974933883e00d2498c4890ae524be213814b28c62d72213c4271745064e8de91d509261a340c984110f7d143e4ec85ad13a50f865bf850f07c246e2213c427125b2d1c495c385136524a6396853d0a7604fc85d8430921f10640a54427884e052c0a0890e924f16b45dc490f8e7e4f843b2821a884f052c213893b129e254c48744c789e2131a32dc4930cb5249655091b892472d9c2d68b62884f109c5ae492183ba158a3b7c2ad227a0aa2279c13f02721cb485d966d22ce513c2b188f909e640dc07080e303ba1b7c3b7404d855a0aa4026913c884f109c0a581412a9e0df41c080590e4a1c7c13c853d123f242c2b1859e9233488c9f14915819e2b9a489c05904a5242eaae93e2920f0504a414427884e2d7247ac2a92d660ab2477d0f92cb5216e47f81f321aa039a3f4c0d501c2038c0ed81d710b223fc25f81b68ecb076ca2f4427884e052c0a092130ed5109e0a5895302820df4392871f084e1d943b34427828215044a994f1084e229c1be47658eca0c9442d47ab826a23d2360c26306fd157e327863515b90a0e24f828287bf0f7c47785a286b31d1c64c414b82960544992835889fb0404058435989fa311463a87ab06b21cbc89b948f02960d6427e89450fd2256496f855e858f1b046314017802e0b1a3cbc0170f2d14c600b853087f3005c1fc46a5802e1a921dec0170779240e00b8ca48257005c09540ff802e03fa105c017041523fe00b91b691fb005c4ad48f9802e2aba12ec01704b923de00b9002824b005c0924283802e0a0a479c01720a1239e00b90b2801f005c00748e5802e3132471c0172375237e00b959291b7005c55248d5802e590a0d3c017034d234e00b8cca919f005c49848c9802e2ada463c0172b49231600b940683f3005c0fc48c1802e55da45fc0171c4922e600b8f18916f005ca9948b1802e4502456c0172a3d229e00b952a914b005ca9144b9802e12e244ec01724a1225600b92d89123005ca744881802e28ca15ec017057921fe00b944490f7005c9684873802e431a426c0171129210600b8e7483e7005c0f94833802e4002410c0171f65206e00b8fb481cf005c0734035802e00d240bc0171f391fae00b8f9e89fb13f43f5872906b2052c40b887289fb16cc27e47df9cb2397c2a68e4089fb1f7c0a583590fd613f43948817a6ba48240c847eb8fbe2d723f4c0172ba2256465347df86b2052c39791371132197e397935d110a06421acc359177513f632f8a2c826b04d409889a286b30d6443844f38be252da1acc359029613f439484f3279651bca2a4713814e0be21acc35910e60d645e485b310810d661ac925702950d661ac887f06b221ec1ac948f1066159c0a580370b56321c64281950e6e191ca6887130322320c0549669036e103ca3e94048e2722048ea87df0a5e10ca35fcc9f18da106c40d8c8686b321c400b814b06b213cc38c87131de63fec4eb84b927e513ce7d390f103210d660a595d1032a471c9e58359278d0b162d294150b4d052e99284f30296205c16244f382960b14410887f002e13cc0a582c50d263ec43ad958b0e26456c35f917505064b7c24792070a2207dc05190111c160c6c0dd46bf858a052c349875b0d7e1fa48e88821171a159c2cb88330b56320c59a8b67056a08ac69d95611a7113ce0a582c509e621fc96f92c50b021672279c2c502961a4c8e887eb109a16ac2798c468fd722449fa42c5829620ec63186c1058a225ca4746bf8d7e1fac9044897802e4a5481588970eb61bfc289850b156e420a2c0c7470b0122662d985b114cd224600b92950a521d1c4484897802e4a5438b8713112354fc653488d8a524544a9f90a8910b1cbc90448818d1a124c9a4889a905b4a54416487f8b6616ac535487b8b5631da439c5b314ad21c62d98a4082974c940a5486d84560e72430c533059901d600b902b00ea2aa242dc21b10b3005c0719601236d052e0a58bc8909b16ac643414b82962f1a3bcc7791895052e0a586a6907f0fc419394228d4f2eec2d58bbe8297005c5e08647107e4a5435388eb106a052c283884d2b262adc43c887b0e3a1cc43a3876d10c6222c8e485a30d3e1d4424294af13e5052e0a585d0909b005c47584f10a0e1bc455b92a88d4f19f435385650ad60dbc3a38bbc8d4f20fc5e086470b662134353836f0ba2174c38e85a50b4645cc2588e710a663db2426c7310e6e086c5208bbd108714a4a9f46a78b66191c3a8888f0efa1a9a420c39312ed1a9e94a864714821a9c0a5483f90762eea162c2c5188920f638e9446858b0b1463a483b8b622ee241ac0170e8a0a04ac948338b5631fa416c0170e7e143c9f088eb0796564c25c946f0b4e40ac8b74821a5be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x164a484969a1da47024b3c64d2735259624291b892c704ec01a49618b3a593a24cc5a32b3240ac24a849928b1257e2d58cd892732e8c1c88abe921f24e4487495da84255c24a4d1e506d20dec11982432b3a1cbc105894911f209742f5813b1299252eacc89589293082c5af490f921e201a49dc7332c9e2aa42b283270ea20f96447877d07ca40aa487cbc7126a3f6c1128bc112761ccc4878bc50bbe4a5ca6e8847076a217c8d282b32c39243e4a48a41108a243a4a4c93500ce47940a08bbb0ce225242d58bbf0e5e43c44a5495b8a5623e24acd1ed06d20dec7f78199118a25560fe895186a20fca4a7c8871f422224431822f2972483a4a6c36906f6090c7f791e51133046c0a342c791320b1a4a5c1fb15520d440ca92cc929324d4403959d0ce1251663485b514dd234e45888d2926b01945e4480b926a29c235ec35323be1c1c34990968d4f1af48ef40658d4e0194520880b0b6a28d45dc490f8b6a2ee2405c5b31775171634985c4861b148418647d18b1e4572186d29b0b1e0c32353c06500ce1a9c3969209178a00f4438880b17822f2c3999295100e19c40a0954f2382342c1c0837d0eca103c0fb83db20e6090c38f87232cd20c8413c87d08d4f00f403280670d4e21c60fd8aa9239646b490c81db20564be40db821923f1202e5df85898b1226ca37dc48522e9152e2d0955d0a9519f605481b680cb2f240328806815f47bc1884065815e2e3433e803d17821bec4d9880b00ca16242e68bbe90172f1c5e58a41259e22242da91d110c62ee434d868d162e2f140c9c2b5045d02fe0c3939e815f19f45e0895302821cb401e8bcb0df6202c967806711122124057890f076a21c48e58bbf0b5a148c05f8bb903262f12438c67d028221c2487cbc71796243c5df85ad1289243e0a09581121e40aa405c141101626ca4a3ccb705aa08ba438c6fd0ce1202e2b291d900c919f65e4867d101621c433e880b178219f449d803d178e1bec4a385650afa593c5ae49478b6216ac5df8945076a472c4954945a7fa509c80b869f128924ee01e8bca8cfb2f2433e877990e22eea33ec9390cfa24ec033467d807a19f45e38bcb17761cbc2d885ab177e2ee40fd8fff21e22f1233ec03d12561de45e593fd202e509c34f89450b6219f24a2cbc51786198c5dc49438d461dfa49dc5652c9e15f249cc6fb178124d62d98c74925f1b4436980e692572e8ca9d8bca843f087c167403da64a00f2493c92d1745225e0ed939e90332e8c40c8b468d970d5c804403d807a2f221f0c5b518d9052e51a83e0807b00f4365814b177e28d449346cb912e201c0a586cb00cd225e01e889700cd23d602c88168c87167c8f844278c86322220cc72d110a1d6c349893880cb2f242bc8bbc807b052c032803d0832109a032c065007a23d40a5492986a20cfc07348f58d962d1c43fc7ef17911b2e2138a410b6a47443968bb902a2148c2d291b90d960bc233bc7450ced19c64d98395157d143eb088768896f211c42f94da80cb143c01e84b700ca295c2d784f3188d01962878fd100c913ce4ac8608896f12dc01e8a570a1e052c33884f29053148447c44b78a1e3f440a5850f007a20a45388671096d20a61c98977094219c629191f1287216921fbd1f11c0e0fda332c537027623f4393450f8296019c2ca803d084d13ce2d78c46896f16bc64344a18b5e2762213ca410b5e2efa1f0c3e10b6a16bc63243e194d616b453343738a8220342938525049208dc01a435982e205a46af40858eda075c1e8403d884e00f40a5808528761cb40fd83e3125d0216213803d2c7e00f4213943b084e00f40fd83590b3d00f60a5803d010a576480383e084bf45cc9cf411187d21daa042c14b084e00f408892870e5a1d6c04283f2837f1044343408596fe02148dc834b0ce21a72088c03d1fa2109c0fd8515007a1cfc0a5875502224f6c82a80ad03ee14e4948850f11be51bc5dc802784be05c40138d4d094212ac6a54111807a109c0a58523022105ae1c48b4682231cb43ad8541022206ec029945a822351340fb80858e7e237ca3791b8807b052c291814b084e00f40df86650e5a1d6c1b980850e8e1d14af4859f044e513c00294c11ef212ec75793872a7a3e2a042c16b0296109c1b981b7007a06fc0a092870272199409f872d0eb63e9c88984b722ea063c977876b09e612cc46f83c9006a405408888f5010904460888351037a2ad4571838d130d12de0a5872d084e00f4332875b289e12dc8dc43738296109c01e81bf22e648441b94767a52a23221b9c14b0e5a109c01e81bf22e619943ad944f096e16a20b5c14b084e00f40df86650e5a1d6c7d38091203e028c25f907b06e61c742908537044e1d9c46f95e90db2001477293871bb23abc0b589d886e71cb43ad84c10146050409c944f0a761d1c3b58373079640da332c72d0eb607ec178c5d5096646e213dc6df0ed906fe396875b037e148c2a0808f096e45d20f4c74704f506feac084bf205500f60a5872d0eb60bc434e86650296148c495814b084e0bc4396875b0d3a24d4113859f027e050428a83dd289e447443f95e12bd224a43a280051f0a3abc7c08ef91052067c0d780ad20f63b147728dd9037e05ac01e81e8926b47c42cf872d0eb619968ba867121350bc64958515084e052c396875b07ba067c49a813f0cca) (ReplayFast.packedGroup 6 0x322656583951385321647e89de99070584af485270a790bd6397823d068a5674adb850505e92a2627392dc8583229c13b42238582088a53fc74506dd20de5448ca9106d20ee53f883a98ff2f4c2da8a4a953f139c3d04a8d953e2a342d78cd2953f16ac2d98a9e98f745448d8909a98f3139c3704c778e4a1c7c981867a833306642d347b58f6a0aaa5cccb9918311f1e38c87c698e71d1c6394c7584e20aba639d1530ab92a1e24f8a86834b50ecb1d8fed2181068672581a1034a3aca638c3ed07de07c44194a878506033c0fb8894949329245434a338e6a28ca5bec72128e2238a543cb7d150d2a266548a8898df258c8f24c6b9fca5522633c35305620abc36e832107d9207e0198031003e095440f4c65874e076c631c14d06f931865ee85b117d9317e1c98ba70b622e9262bd4a119ae2f42629cb71048608cc55b4c5184ce4c42427c8430a52522c4274c4d8a561562625c20b0ab12e5e392855896e30dec1c0813d114d2da606880cf01a607dc1ed88f6956f229c035837c95230e1c5d4463b8c7616bc55b4a8396d22a442d88a8296d316cc2da8cb096bb2cd41c98b37936e16cc4b84b35947e16cc5d3434f966a0d3c5f04a498b662dc24f4c393147d0b9e1b48fdb13d20b9c7f749e986d23f6c8d183aa900f0dec1be815518bd1b061b586c08fd752743f5463b948616b45244605966e2f342da8a4488330ad45cb414b8296106431d84190296194c3208c1488331064403860513d219c2403c9e90296201a530d661047a0d2486b49e988322e244f44a338e6e2fca4f4c6410c9a052c6044807978218d45e144198832052c40389e914c22dac31a8b690e9a4a545198b5c8c772f0c31d8bc696172f942d98a4c900f1fbc20cc64102962d4c320814b071a26fa0a5c807029610643a680672c622c2a4b2c74505021c9c22887c68cab08ec40b414b8caa10643a6814b121e25944034c49828255a440e853d0a4e20824b2cb930ce10aee4b291ce829719540a5897508564a54a4c880704761a44ac38b7a829710643d284190e9a01940a58807057625661b483532382342c4ac8af103ea22743638706900f1064403414b88321d3403283af02961952623d2e9176531165ec8aaf8b6a294246ac3a70ed519662f18a6e8833106432988d50caa19645578acb17274a5452eca5d23ba2d9e1ea8b0788460dac4b14aaf8ca610644b3cb6716ad23565578419883223540099631172651ea414c72d1051235620c8967160e23524b3cb9312cd30e69be93531b6e11c46e04b93933a10625c6d50915792e2634891d096f7229c5b9c96306f910668ed841896072acc1c6898295b314842d14ab78b6a2f4249ccbdd0b6a295220cc4190c9a2b52362ca4b0b5e2ff220cc6c508324fac15d44198d8a195449c874d075e106446a83532382342c0f88af891ab193458146c592724a5436282bb06a647040fa81fd15e2039c363850b0e0d1b1632a929505760d4c8e08d0b03ae3f9435e800f15e22354362810507b60abc1b485230eb124e63268cb48cab19545dd8655156e194c5f4483b995a16d4546465596f619543d2c74d00cd19565bd883b12722dcc32a8b890f4a091456c82450e9a4a5445b91cb2c9e406c0d8859c8f4b2e245bd89390e9a526c9a886970f4a523a5c4cb7b16e6195441d89391712091455f4b8996f624e49a88697058d2dce55b8b72831f063c10d47a58f4a0ff4b2791750b392e1eac783da8f4709143d147a58f4a56b4029958096db0524000483b96da24e42f18b7b0e5620ec5c0c6010eb520ee62b883a96f72adc3298b7392721cac2d890f717b12db649c93510d2e20ec49c8ab70ca64d4434b8b670b622de25b3c38d13852d8e2d98a5094ff16cc2d88a7e96bf1c049cc862a966b16cc9f64ab7a3b624e649c803d155e4b7c49cc74d1272243c557c64d156d24e65578939133a2c0c5d68387160e2d4249ccaaf166a24e49794b35933a2abe5578ad5166a0aec68591c106a6075c57883db088a253259accb5155f19343a6806503222abc3268827058d223692b888c966341ec1584b0b8e9a26744874b078e5e08f4ace96610a0a0dea49cc74d0c9a243c032899d2b3a24e2581cac70cb22f02580d29512912be61ed8af181a209a4a4f4ad5975a0e4c4de4ab78ca63032558ccdd0b5633ea557c64d100d2a965f185b3149527de2c5857f13ed0aee15d8abf0c9a2b1a550c0d306bd2a6e18c82ae9527108462b4a8f823a051a53dc05100aa06ea4f4ca7b0cb227a253dd485156929be2128c5694c3298431d945094bb091452e4a6b856a5904972866c94cf034c0554a61971219045b64a5f868a2aa2123cc850b5631ca11ac247046a00d252ed2950c0e048c52dc5e70bd2258a52bc0cf06b928f64c3802715a528e60fa85d494670d4caf68d0b146647ea4f4c6411571079e0f381e103ca28224ced1ad024f4a54ada8127077a4f9a288c7090a221424073497b92f627a404d899c93d716c44f548378b6229ea2fec8370bf928de0c3921092bf00cc00f82548abf257c67c44358a42158a213c4350abe10d42138ada94670ef41f949f5a3d657f49cf49f3902e1c9a4efc72d0a461c9a3acc707017a1d6438449db8e4217b44b1853c931715d42c5898a92c7050c4b149d98d2648c24d5c13b11f9268eb0f853c930b1c1c86d82aa92df)) (q (ReplayFast.packedGroup 6 0x8748f68369104e0eec2ba94630366019a2bac5652bb61e942c5857512f216d44f243bb8e5e148494d8487027623e210ec08f01f61cbc0a5874d0b9a4b7c281806517c21d4444488490ffa08740a089070a82103c89b94a9030e2b54b3485f9183e2e6c5d8870f165d08765f081b313b24a642e286c70776240a0d9cc7f043a16d40d98ba4843b291c5278a43082a59aa0d9c5b5072626d2047c08f03660ebc5ae41b3811e03ec0a5874d069e276c2b3859b25be140c1e987511eb622244d7854f109206cc0328c4f210906ce1c98ba6811f03ec04783af03650816173834115e106ce51a863a811f06cc07d814b0e9a4b7c1e98f97011e080c291859f1eb63b9429e89af02da57a475741b381f6087406580d5040a06ca10ec0fb0e9a08742908749124205040f4841d123d2486290874910e62a8c26d8cd313be20462f78b72843b14843a491d90a76268c09d81410ab2080c0d989d681430284aa740fb81f61d34408821d188e2fa42d585b318062584528421d902203ec10e874d0e92252c94a8949129e2fa42d98a5123962aa46299219089a14ac490494fa52a1d245468c53006611342d08c4a90234a5429380fb102204ec0a08c4509b6048413b48118a4e0df41c0836d23a22044448494b81f6311a10ec0fb043a4a5433b893b252a1cbc4d5836b06da0aac2e4cc4d0eb5087607d821d0b9224ec3a689478b3a29fa49dcc030b562fa22e4c7450b923362449c13b19092046a78869c8faf23f44f946f3980619962d78a50811f0504483808e87af47b41b491e5027620a216ac0d707ad0b0684f852911f103ee332874d121e03ec397814b05820b548f686f3128e1f5c49d875b129a1a74293894a8faf052c28187511126204444487d7129e2ec44e08b250322533c0f08a4e929f223c3be86a3129e2eb4a518b20928f289c8f6872f2a0e149c499c75b12961a72379c36923da052c3a68565088215d42c58a071402280c2ef86a3256e2794293837b06fa14ec4d18233027624ca16ac74d121e09d40a58be105aa167437989471276335cad7494782962f844a346f38a06541cb2786f317da599c60842d582962f8413a8cb1154a4a54293893b19ae293c2da8bd709b6048416a837c99af571c9fe4cb18a06052c5f092950a4e307c6089669296210541128bdd19620dea626c4db0d390b0607d874d121e19947cb859f05810b5609d82768583052c28187511112218c42482c1189a42146378cb7045e313ca5882d5163531360a585030ea222244248c4d1966313c5f64cb3a9c23432626cce10b5633fa160d2950a4e14ec4d1853d027646e41fe82c0954b052c4a3d59f065b4b3c44488630e664ff43518cb70a9e3a04a6d832d29620cac15a922e8ccb19943a6890f01f60c445808946944f2fb42d9819114a9251e0a58a27189a32cc967893b1112212443195af194a2a944a392969967052c5f68c1f18222e8459582b50df63faa64cc2b50df6466a626c14b2a0e4b3c444884915aa567c62794a4944f15fc2c589b68623163c29083110a75275e397827911f119963a4874d0cca16844eb92951899276e3a685a10e92335a4ebc34f0ccb19944a9954f18a61dae1fe91748ccb4a44332836b06da2b64155848f0c7519963a4837b0cca137c11989da83d30dc462940fb83d203ec3a292950e9a19dc2cf91d10d3a275c3b584db18a51dae3b58c99007a319426d94d111be11441a883f3021a04140638433048638824ebc9ab0a4e036c09040fb83d2275c07d874d11031d1453f859d0b930da48f6807313be517447e40fb875e03ec39b8cfb196503ee0a58f97075e00f43a8888f0efa22042e480fb0b5e16ac27d8f9b144d22063a6859f06d247b4397852300e647c4901813b110133ee2d78a4699f31c94a78812099bb254c629841f2a9d275e0f487450e9a275c66c859d06dd33663a285c38a46170c2d24be18aea162c4dc49d7807a1d342cf89d7210a052c6378be10b5652925f0ccb32c462f82637cbe30b562ff24ebc72f2522148c8f892032372268c09d888107fa229a0f4c21d0e8a1dac0f48c990ece0d441f981f70a97319490842ab92c622441c0421d8e8a31bc66c854b04b60a041b4821d23da1d144eb80e722a2426c397875b0d3a12e42ea8841109a041426292fb0a5248440cd80bd11220aaa12dc3690e5e44d412d824323cd152e3a685292422152c8ba4cd998de1cbc66c915121522d743f4875a99b31d143a685a1069e335e1b88c4d98a611346264ccb889a2e5a637c72f0a42332c8f6836909be50342f68c6e99ab28942d78b1e99a7048431d4ccb8a421cbc665895302821504629841f2991332e94a85210e8a1cbc90891750aaa31942b1917b089a514c09091689963136c090c36b12c604844534cad980216bc5274ca98b0a162c4dd4aad9e56442c78946f399de16cc55643cf8d4621e444f95d50de508761e7821c994f1a8ca514ca5963616cc51246218c421daa4d5c7450a4e1cbc1bd837d0e4e090c4d545278e4a149c64ac52504ed1996397837b06fa090c3324873872625c42d789ba84830904374c34505611ace37486b284cf21cc1d5422384ce088a17ac69b05e913fe35184fe98972e5c1bd837d0486312a648c23b0d810b1614082c4991b0d7c63a4655828220c42a0824f0ca929ee34e91d086c729ec175c2eb06c5) (q (ReplayFast.packedGroup 6 0xcb4122821b2a2a2224447888710c61df47d09257094620c43e0882d041e0cac3d5482d96563a049fe432d8fc603ec0328b83008a09d40a5832d111a5452196d2570946052c444888f110e2124431877d1f4220b494b8225043620c43e0832d1656083c60c483191062e72251cb1517662ebc2518b8a81f71f8c0328b8301f64954022827502960b4c11e821b2a2a223c443877d1f4220c4ace88590b62029c4324883982a308c1dc926e90cb2f645c78bd529fa2f7242ccbe917ca2e44a7e8bec9063245c48d8bb30e262eda3f1d1db00ca2e0c07d87e50fc64954022814b294a16c4418886511164b6c4138bd490631cbc89b8b1917a632645c747e3a4ae019207dc0fb0cde52941c985ab137519be5d585ab174d08b61c989be81f7052c5c180450cde103c03289530282023c07d822d15aa51e4b3447c19626329c5d047ab996e3062389c6a3196e4ff45bb90250de11c4665585ad19a11b2637d944284371d1c63d80e31fb6086a223c4fb0fc508b63a38447108645d40ae822c89470ad43644419a586128c3f14065ab3e052c3898b83008a28cc3a8888f10ae1df4032841923b620c43d58c4707260a4c4df44198e262e0c022841914c21c44a52406582962e0c0228a330ea2223c42b8889109210643a6859d0f82298403294a5189e16c45e992c518dd019603287788f8328cc32a87c12cce52923d5cbc3162e203c5e340658322019209ac1350f5628b2418cbf717e6203c58e482d981a2c844078c088e23311c1c995b7137226fc1b2851f0e211f360d585a48f771a447e347139a2e10640a587511112212468b814b170601145d38ba9175e147c2f0888306ca0dec1128245242e2eb2337c6a5102910663a6806717061f343898a3302961d444478857104a222443188490e5a1d343528141011e150429e840f0b3e20b492487bb25ae2fc43e08f9103a22c8451a8bd3094619bc9df84188f77223c42b88891092302c3dd866b226e2f5a416cc0925ae304a3ebc0e110b1023e122808e8f9b1c4c519814b0ea2223c42b874d00ce03fc48e87cd175e2ec45d485e1052616d42d78209188e2e945d5869f0d26143429185a52b32175438281d312051f3607f8b83072626e44e089bf0b6a0a4c4da8827188d03fe4f48970816b474c4768a5b26f501b696480ff016a1c8c03647c1981a3024605829317e11eee6098c1b02ca2fd42ee89ed183d048639281208d971a4c36546558e9a243a032c74d00c918e60a8882c884f109c31c45058e32141214ac0f105290af63d282bc811f023c32a41b38e3e06ca32ac9530ca91ee64a98c488d4b254c35247b58e8e4912223c031088d1e962f38a92874b0e943dc40ef8a4a53c2044c08901dd0826320820883df03c40f7473da3da231207fd2b501fd0a4e39e82928eb322dc5b84713808a2e0a36cc5e3048a52d48ee862f80ae44fa2e6d5e92b5605822bac36907aa1cbc49942f58dfa050cace834505ea4f942e6408f92a62292022c08f047a3f6c02243478b42399a17ccf4d1b6611847a240a78d3608f437e95b706d60d8489f80a705f60d1c17c43618f1203e41a3c33905a10bd6adb823d054e41ec7e992b301a2145a151d17528a6213a116d453086908368dc849d01c605349cf4045811e08f439780450dfa0dec1a282f50a0a4acc05683f283671c9446a85a4808b06cc047823d0e5e011434d88e90dfa56dc282820d0f12007c89f420d8d361cbc2828713114d0116047823d0546004c3a6806503660b4c397837504ea18340a5842d2b6e1c9438f85050b9a0d1c19c820d045a18bc5cb844f28a601142c5857f22a2230c639422d8296023c00981b30e9a019411e82a30dfa0834adb836b0e4610b42ba8b5d027a2302106c42d0e9a11042ce8f6d18be08161028181882e10544f140459eda3be47958f81008a083411687bb0f9a40ec0c087c11f1a0d84789462f8e9a16848a890a90c5e1abeb0085d48aeb06c4226811704d225720d9c08f0d5e023c3978fa703650a8e34a83490f6a41ec17d41b3811e08f4151883100261d3403295b70e4a14ec2b281b30b1e18ea151c08f047a004c88e82a32cc20d249f2957d13090a8e0478013223a59c42ba874d00ca08f4964872f0dfa56dc02682ab0a721c7c391850507f61734a3395390546139c4334575811e004c3a68065047a1cbc0a592df0aea1bf4adb81430a0a1dbc2e6834705460a0428c84ed06c24b72363c7450fad15d604780130e8a1d34032872f0aea141400987450aea4474b3892df047a4b2437e804d055614e41fd95390db217341a382a30a32219a2e6c23d16624aca2bac72f00da533208ec6d911bd023e04782450bc652d439791dd07aa575c08e80570e4a0dac222c8bf0b4503ee35294f118a5023e07d808f06a6470468581d725be08741b48445129a148c4ac83bb840204140868759055d0876685835315f108165f185b117a5023e07d808f25be0812047c21d01f6023c1dd92df0aea14344ec92992b121b1c47f8b5c8aeb0f4c281814b0e9a16742208065085a1d447b68f5b1112153c42485750b37105c5e643bba5be0eec4ec92990b8a1b1c48192f903a648421ddc74d00ca052c21683bb18c21ccc56a92cf111221242ba8bcd2c462f5a2bac14b0b62105496b8be687770f4c4fb857f0b1626bc4f184151e89087607d808f0e9a) (ReplayFast.packedGroup 6 0x164216843300663e9c12a4b419bb23db4aa184731f0a23b472b4977809e1d34220814b0b3a25dc32a862f16552cc6018801f028d2cbe89f8380965737647b6954308e63e1428a84db1f6d2c562398fb71f0925de112804f0e9a11042ce814b0b9a24fc3a684410a0652c44de44a1894225da501c0d114052c4646a87bd203a146a501c0e1040127fe18b960123061e824b2c5151c9a0e4a300c60123a1086e27682c6809f280c10d837b1fb60e04391913f0b3a110400f80570092013c30389fe823b1c7c33d93b7023a112c370421b94061cbc2ce84410b9a2c4442e8245049e086c4ae9561162a030c008893f028e00c408f806126423fc44b284552a8629fe31f8c9e92cb07f42f1896516560fb480d88d514fe5202595d27f06ba2c86072831929012c564f08a1f132e267c4e48657013d2c465888b13a1da4a2a588ca03123e1734220859d0186004402a8147006210cc49f878d047a253480f89ff926a550c7378fb713fd2b5e2f6862b28421032316cad70c592c3e6ec80eb1c712c2e1719004961309541ae8033042e034c53c94810e8a564257bc4e50ae527fe26286b8923f247c4ff407f8702012482a95fb00fd2b5e8b38fd904c92b560a3811b0b49280e3a9871f06f60df402a8147023628c23e5c7cb14052a9655288e6940727dc1438a02954b0ff411d84328f970a7414287cb1e2e199c7844a97850a3c5a549c9e3151b173c1f94a89a2e6169253fc325170d296e1248e07028d295e17691d0947f4b1c94b4823807a2b845728ad710462b6a487cc97121d280eb3a8d968feb0abc17f83ec8f670e04024913e83db0e643fa87f70f661e1c07581ed1c2e11b470841ed81e207b2276cc3909d91fce39285a48fcf05c43b994f68f3b1f9ca7b477388e6118474f46618ee60e643f9879d0cc2280c07681ec86070c0c1f64a2d9f461692513c17902e2390a503c05700b20e02502c0eb140a11cc23f8e2e940b38cc23c8e2c9407350c81f8d448abf18f4324855e93ef37346d186671bb927ce87c83f28cc3358c81f8d76879f327c01e8c8f0d3a328c262873b0d4619841e749eda6ce4d7a4f2c9970aee2bda3f5c7210e3a1faa4f1c10f22d9276e34e9409098927667c78f2d0cce3e0a4ebd0731fa6050c1c049b1a03e254405549a38a7202e620f80b88adf268c2c3856f1409268e506857719ed261628a8e4d12f3149c29d853d083e04ec4b0c12104ed257683a907907011bb634b90128d671acc7c68f390dda3e124acc0e501a63f94957494fa03242241bd92f707012236397888c92971a7424785a2911b47b41b491e5102222324a4c7230819204639185ed102124ce61e8b409243058caf280e1019e038c0fa83f10bae02041ae491f8b66260248ecbc30c662f0248dc2e923a1245e11486ce922730b415a8b38921f324c6504907940a33dc0f18a9691f30ad459d48ed951223a23bdc6a10ef523a62b9942507e523560729066840f0dec1be8055040d231668485ab19d51ebe64d8d270f5e195c31e88c516121b6469048c58cae2e4c58448c380ae0c6c0188146916f3f94a1248a5a3ea14e4036488d8a6e1c9a445d1f5049618be317838091074ebc64e486587e60fbc90c831714ad04fe215813f23d52166476842516f912b6aff84ac84131cdc10448318d461ab460a476986461da2416cb1b0b562c7a407d1c516951c4638885b10b5632e23f1c52925551b2609686c88f8345e463140af815e1f423d5d5510ac11dfe58785ab16211cd62d68c268d93103c8f546ab8e8a06cc39345e18d46380a104c5e1041115fe1b291fc80db4ad4125806d23d255a421588a687271e9441082bc817304841be4065ab3e01941c980b9136e15fc4d940b9872601942b286ab0e6a02e44da86c90df716d44b846ab872626c403285650e9a26f439a86ab170610fc02289bf10e61f44956840f138e1bec90047358726546c03246c98aca1aaeaed8b82872701942c583931745128e211842b094519a667c837c81f70c4407d40a181424682032c0650cd254244d8466980ca542403283951579128e453837a890f178c26f443da2d2158a1aac44d065b16842ac4311aa9e254c2118758845b021c83d907529a5086e64883691fb64794849824f113104e609f813911c503fe80d95f9234903f69a288bf005103ee8d081411226553a032d59f00ca052c07d821b01fe03f41968b83008a091421e822d111e0c443be8355194910f60cb80b516690d5658594a5101e2d8a196c0fd01fe086c07d806502962e0c022832d045a222444788490efa19a45858ca5101e4bb4528432d80ca03ec196821a81fb019407d821b01fe128c07e8b83048a5684390871b0c0a163c94d84870ab204ec21e4197947e16d45d240fd8d22266c286929901fa1aac2e289d90f4a28a41aa84eb006a065c07344a3843603ec032814b17060114196822d1112212433488270c090cb61868b3481ff0cb45c1804500ca128c10d80fb0e6a2c2c07f85b30d922fa239ad2b50fa2121c21188a72b6d128e1968b83008a086c07d80650296128c116888910922d74334c7d1081e4b5c0578c7e89472eb45d78bb30bbe1cd4a1586a12cd22224447877f10c61df434d866917490cb65c180fb03a24bac302421b81f621cc10d422da5b608b210dcbab0b5e28fa07dc06502962e0c02287e301f6)))) (q (q (ReplayFast.packedGroup 6 0x2782001c59d01860a7c2f58441208e08cc12182450e5e0dd44338e6f000610b413f80eb23ca2a3c0a3871d023616a2075c50b2aca2cac07584711b9d000e2f582450006453c262861f04b649920bfc5150f7a05fc479800280b7027c12182450082401c3a98757295a1c7c422837d085a051c018845500b6173c10d41ed8f0e36543078d9e81bf03740be81711cfa184c73b405b813e52b43a9871f06fa090c0a3811b00820fbc1a88353067e401c992884500621c041e28455048a10b42e3874d208e173413a83dd06ea0b1c0f6829501ba016c22f80de852b39ec23c80dc83db07b41cc90430cc107b62a6829508da07b47418eba8a9b11e42a6470191aa0f6c28c8a388ba3062c45f90ee8af710b445f914e8ad3401c3fa41bf8a32139c47980d9037d15362308edf1d7e44bc71844cf8a32580443a84e70c550f869338686852f14540bf9390813f257404f428d9f263324678857b1a1d027e020872f2412027c36082970882167402090310f1a0a347ed862f132624d47b68989082e263a14bc09f1509049e32a83e114e1027e020809f0d16474204fc127088216743c68dd91326027c14b82851e72406478943f58d021a0c04b841084d713b449a412780821d4c38f837d00aa051c4228ff112fa132c0aa409f92d616cc4c440418082027c093826b23820ef682a838084d72574093c09f0082255c04f8fdb0082476c020809f0d822a141fa826b0a9a362c220859d126a15a404f8a85126a1534020809f0d822a141fa84cf04d64a54220859d0c5e0fb41de81268a9b010404f86c1150a0fd4267826b0a9a1a44a98426b88821674844826f04d652640708a03126a171421695431cde5652267c4cf2c1e56d21fac09f1fb6010404f8a85088216741fa45698e121a4c21682510a15153604f8a8500820d5c36082cf0882167449a84d50ad2219c2a6842d07f653043498a7516bd15364338e6f0a16094434984c50e025b34055450b9eda3da423f8dbc824f550c27284570cf6049a26ad56f0ca2052c61d8d19167e285415a80711b410fd6360846b059e0fd454283dd06ea17340de80c3155a052c4cb43f5a11258541f8430b80ae10ca0d1c4cf27ce0e941bd409f8082027c4b49078824f3edc272845712ea207a04fc09f024e0c2c3ab80410346342c1a98245129a0abc19083f50e0e5a04433893487eb075c08682010a161d9c1ed41a3813e049c18587570082068c1fa8691100e0da41b58255126a007c14e886687eb068c04f812706161d5c220804114521c2438091a307d246941fa84d510ce2f244d9814b1325135653a926707f625d21fac80706d6095449a801f14ea219a0d1c12706161d5c22080410e5e474434886930df21bfc403842d07da1c9438f83692c7a24d433d81a2861701042ce8753200e1c7c6338a99100d049e04f812700810a7622885d11fc907e60fe81f88347395caa1409f853a01042e691ad1aa60fcc1f791e506fa411c1d283a70e3e1d4c2ce8441034626044bf897312da052c04f429d808247048d6837923b6201a14aced91d7a38bc8978dbe81db03b41428f0d1e0e3c547638e870a9a0a52044c29d050e35ec6ca8d931b3e351c6b28d8f1b320fd426a860f0616070404440ed9b3a368c6c38d4f1ae61dd418380ed20991e1e3088dc88ad31cbc8a344a786f60dac181427f84fe366a1cbc0551fae1c9c1fc85e704a909fe78184731e1503ae142910b072e1fdc3c380eb1c3a11cc70f41858792239203fc07f04fe0a146d3407f9b360a5c77e4041808206142b4807f0b9a1e6c2ce87af094e1eca3cdc753295a1c7c4aa907306f501fe0c2807f0f3606123f9cced0826331a0c2c0410ad206142ce89fa830b1fcc3a9871d0e3e0dec1be824315a9037606e8184851b376477c956f051a422479c47f3808215a43f9875713f71ebc4c9897f0b6627ea3d7c14b0f5d264e2e6893e90ab287450d89dd13f6284442a95d292372c441f547f38b3a2a142ce87f30ea61c7438f880706fa093c56a47f38fe61cbc8a283ec8fe7167412487f306d258fc8f283c50786051c08d891b272d1fce6328a5b0fe60df24bbc993004e2bb203cd3d10865013e80c901b07d90106397804f0e9a052c2ce8441008201e42e684a712430dec1c0871f0e46012454744a784ea0f741ba82a1046608f48768ee51d5e2534167816d155901e64ae8041809e1d34220859d02960f741ba804104ea01142e6893f00f2281c3178245085a136c21940798e9a11042ce8dd91eda00fc25387f900f1129e7b68dd92a8611cc72b8f8480830104253862e885f10bc28a816787f6219a020c16700824a8430344a782ce1804020c1670496093c027874d0882052c2ce83dd0e5e25dc49085c7264202cc71c86711eda3764aa184731cde3e147c08fb709ca129c0188519028e04347388ee51aa201024bbc04f02ce1d34220814b0b3a19c47b68dd92a8611cc7c285150f4a3eda0b3c977009e1d342ce8167085a2d068e884bb0ba1059e027874d088216740a581670caa37647b6954308e63e147db8031003e4c7a0b3c16700b210b421992eb27a1059e027874d0b3a052c2208f6d12ee376439786551242550c2398eaf1f0a3edc0198031003e051c12a8e7125d6059c1024977809e1d34220814b0b3a25dc01e8b410c5e1d34220859d16552d0601e872f1682) (ReplayFast.packedGroup 6 0x229c4d191d108461a72192c003240601ec05680032a9a04740a18595064a0e641228233074a00143fa91d10676276a1d2c003073208cc056954d02864a545bd8245064a14dc1bc807b13560e94157833f15ae39bc4ed91d0874b0a7c13483f307da07d42ba83da87330c9400180ad0b2a0a241b9c67117910a2614484ec867739bc276865519360f3c63e4325800602b4aa6807b0286173c1f983ef021e0c5c1ae824504664a545bd8c4d23a10c7e50f864914290a2673791b880871b6c276829500720a247bf8f6f1c763774268804309562a5c9844289829629fa01ccdd51f1238d47878289029618fc01c411da08e41f2056c003015a0dec1c0836b252a050c5bd811d07fa46e214ec02715810476056837b0e4a000c08e853a824f360c093879c823b02b408e420193b641f2093c16d01db4dcc6b540ad800602b4076859f146a0a74122824304664704685835314063f940eb90970402032c2938b7b024e0fec3838867007a14f4372837907750a7605691db015a000c51a807b12be4f64093c0ed07ce000a076c0ad200e319c3ab80ad200e01ec001872f0ea64c9438f871b0b9a4ee49ef837d028614e4059933f0eb6257c12a93a10056049c07683f307da31ac38340eda00e11549ef83570522083446984cd1fca02262768089130e2b7406fc0dd01be07b2044c4ed0112037445d80ec82bf057c3e58a3c82bf31a401389dc824f1bfc1f98fe5212d02b60018127015a0c7c020815f048a261400292031bb20a74a60935482bf02b4001831f024e01ec1ee837524060164a6083250082109c0aa829d274243746ec8f1310ce0a143de815f02fd0c7e3ab80ad80f6000c39780ad048a090c11992950b922dea17ac31f13b5093e72b84b30819089e6269012815b1cbc0568b81015a093c11d8127000601ec2cf895908ae23a43a9932509da1c7438d8731044e121420682f4844f0a545e18bcb177a2f145df85b7205102b6001859f00f625644748127044a02b43a993250e3e0df40a18255006611540d1c4ed17862f2c5e08023178d049e0938003008a5a9487d929512f22a02093c0032d4a43ec020807b0346049c02c8227064b08ec21182f5a5222dea113d0fb07ba0dd43c690dd274249742e6817e8083010411341a380f6000c0868811024e01640d1825b8476094e2118b7a8347095486e803316422c22093c0032d4a480a086c0cb01ae0d72056c0590a72094a03dc00307ba1cbc1ba82f500f64b241bd8fdb0702068c2e6871f06d602b413781270eb64bac9028a85037a109c49a82f7021a0b940bf853907ba0bbc172825b2c220fbc7d185cf09da39bc4bb86c30dde27dc2398f0d1d861f14794425b87d227fc2ea412786f60dac1c081431fb64a545bd811d05c2217490189352982107c28a8866823b2a142cf40ad800601ec1c0837b06d6068c7ed82f525d6141408e83f3015a0bca08ec7230e3e0cec1a5908914f200b408e410d87e60fb405683a505e501ee00181d10006043412d824b044a0bd41ee872f06ea0b64213875b25d60ba417683ed076a21f492e812705ee01ec641817e80f749741f980030b9e01ec00182d9084e0fb41da925d024e031c18fce6f09d90bde4c589e482ff24fc556407b881e0b6421385650a72479449a8acd191228cca14888f00f6209457a8aff2a262baa086c25b049208dc125822500060bd408680c7012e39bc5bd83fd2406167c0bf93250d360bb49dc851524ba13b456d8ae515ba008c570410d869a1a548d693e703ae280c7f282011082043417b870521fa54a214ec03d044e1b6c7c68295921e220a12dc003018e39bc0e88249046e025c5bd80310e5e0ff41b983790d8e205c40882f50eb60bb41f6804f199e0c9456b41cd9fca0fca0bfd11b0b3d049e4118ade81d713d427d89ee818f46e400140419f2e15ba001c72f00062484589800380821cbc9048002813f27542d889d28007000c04f82b10082027c1228243046608f406680c7108a0b1a066c42d08660ff43469391006217c4342831f02fd031e020809f0006049c121823d019a03ac12d80c6819b39bc22a845724ce073401880e50d0e051c06683ec84b7027c11980030ad21672075c1270006395c07583f30b9e096c220954284b7027c075804100060fcc42289550a32173c41e900a824f000c04f82b1013e401c02086d9048608cc11e825b024e1954405425b8bd610b421983fd0d1a453c018861b02ff0b240a391e4824f049c04f823d0466090c80384410b3a1b6402085eb0006173439780c71cde05fc157862504b62a3c008425b818e188c28586b313f905fe2f5868d229e131430d82c913624792093c09f00821b6480384410b3a03ac4228955085a14642729543024d03ae00188b707e5000e04f8041068a0cfc00186c10c5e0dec7ed838103161c8cab2913f003e016c0758273055903ae803859d0882550c49a405b9cde29d43434003813e0d4c13a83dd06ea0914823805b0b3a1104001800513261fe4587400380b6167404f9295053e411c1198243048a0cfc1a2835106a6173402083dd00060fa4075884503ea133c073892f0c56112c14e40eb888216741ba820102fe3f940e993b3126a219c228803107f6051c13f801101d5000e04f804100b6167419f834506a20d4c2e683dd0ba609142ce80c3043605fc001421b8caa)) (q (ReplayFast.packedGroup 6 0x7ec1c083632b0101d6001813d00b2031c8e58aa9062e07ec03a82eb036e076c992829880eb472c554929303f63f6c88d921d036e076c90c807516fd031e0018059008a1664035c0c72a9d016602280030e5e167c0fd9293155216740a0954f0376281c3ad89a3243901163ab8053000601ac022964f00b21084706875880b3173402c812300210166035832500b2000c02280b908660fec02982f70435048e192806b0006011405c85cd00b210cc1fe83ff0246030a05cc953028202e2192c003008a014cb278381026e0c9470682bc864b01ac5038003103a3f6c0228433126a0fec17bc86709764742022c00300d609fc300806b000609fc3dc949300a640c4b278a07085e2f243388045009a0bd613e82b084ff10b4b38911d0282207447a853c824706ac2d4406b84fe000c404844100a6593c94a875900d600c4122896504be0dca035c607024617a42f3806a84cb1954132427f8006593c13f80031012110439783e305ea097c49a42f580a609fc001880908821cbc1f189352a860a1e27288e884ff000cb27800310121104029851504be523a132c5150d7d097e285825f08e211cc6ec425f9b9e11e47c2425b993e31b427c8c8680a7096c12f80531532096c12f8053018e4f7c2164053800616742cf805312a6268a029d1db27d61cbc029935d29c9014e8ed81412b02014c0fd911d0e5e48248f3846b04c9097e12d800323b609fc0a0881d04be14f213fd1db04b6209c216425b84b61cbc001954f0b3207eca7c4265aa96175212dc2f705ea000c3ab954f08824744349899d0e5e4824b2783af23b64a5449a826504b647041a98d0b18ce07c496f8af884b7142c027895f04a209fc143825a84cb1a4c4ce9209075e451c27286f904ca0c9435e83f285ef000cb2787572a9e11048e886932a86523a17ac0030eae553c22091d10d26267439792092c9e0ebc8ed837b05ea0dacaa1833b0a16255c2208251037a0bdc84487068677451c15883258d26395c89086f901a231da17bcfaf2cfa1352132ce5709ca4484132874516d10bd60c88934853b10142d1425f8a4a016451a843084b73db4aa18b151bb1087646495b28257048c0a1812a837f173c27641b39d5611cc74e407b958e105456040259b5a116c6d74003800600944eb895d06a21eb202dcee502da3aba012c72f004a482402d8025000606cc10e807b140e096c964837b1fb60e0481882b1252a0dac13c88a7126a559429c833f06a2107c0df886684b7016c001807b0466097c12d4289927e060c0ba8d7284bf281c04b83fd16f5096e02d8003252a149c2d141bfac0206fa03dc05b043a06cc0128003099601ec1bd8fdb07020ac415692950e4a0dac49a8143067e0d445bd827304b639bc24b84910a3213b203dc05b046601ec3fa805b00f60abc1198243004a08740018af1252a149c5bd849b04b717ac397840d01821894b4083692c121a1a03dc02500f6000c02d82330486025c24d8b7a80f7016c1a8833f053e411c1198243043a06cc01280030e5e096c94a852716f617c4206825f00f655941b481512a1d097e2f8840d099e112c073853b1472167a12dc68d0991087611e86e88367016c0128003150a1d4c063824304664ac4aa6813b0be503ae45f91b8815b03ac50584f713cd01ee73783e080b7009439792090006016c1c0814306f60dac391871f0e4a17347ed92c9004a0f743978375150a40c43c6893500f622fc29c91c3252a1efc13c868d10ce0a244f181bd07da0bdc7fb817e80f7016c1bd8725000614ec02d807b252a3f6c0128a85206224d41bd836b0e461c7c392859f108a2a4c14484ed1cde02b493384572ab21a1a056c4d30c5221940fa81fd125d016e012872f24120094001805b00b201ec94a825b0159031e3a987570e3e14e41be405b8006009439784cb018e470c94a815512be0f9c422954d0286258c9d0841100b606cc9018a930a6e13b47eb803d0e9506ce3f5853b1526068e2768372818f00942658003044a0b643a990072bb24c9428a871f0e360df40a1897d2742257c02d81a2815b2114a72407ba3860096001807b043a0dec1c0929506d6050c8e88b7b004a107c583869d12ae08747ed8381000601ec94a837b004a2c1c29c82e1126a050c1b58b7b07f60b3c38f87250b9a0f741ba8289037a1f1c17b842702fd0096056821d252a000c1c0814306f60dac5bd81b312aa0bd4153833f004a031c51c849501cd06ce001821d07023f6c0d9825f07e506ce17a8003015a08741bd87250a7616541c0814300f63f6c2e6872f064a06cc89b91db016624d40de84ed1cde0a720d9c21d06f606cc03d821d1fb62194001825f07010c968a385cf021e21941ae83c907dd0bd600180ad043a0dec392853b0b2a47441c081430e461c7c7ed807b004a0a2415883530c0e0bd449a42898e5e253cb1e83ec804b000c056821d06f61c9429d85cf004a0fba10ec003015a0c9494a828906a6149c15780bda38207d41a98d0b04661cbc17f83210cee08741b4889d05fe02f4383428980f64a5419280030512016412d8a3529c90a260019203064a02b4001872f0b2a0a241b940eda9ee1dcc076428986760a2214ec29d13050cee8a38a8c864b000c1928059252a096c03d9295000602b4192805906760e644bc8a7a8733016419d8b4129c90cee29c837d252a) (q (ReplayFast.packedGroup 6 0x1ee226810c80b300e494a866900724a5409d83930072209c02c807b037a4ee41b9878d0276000c29081cd0f7a057413589a31f8909ae45b85210a76159421a874701ba09948238573085e138c8bf4265a4ba0fac1da83bc839b219c4d184ec837b000c2908fdb07020dec05a92c9252a24d40a1871f0e460dac5cb8035134613b4206848911d101ee41380030a421cbc3a4807b1fae06f43e3837d09be050c40882550d364a220ded1e306f2121a03dc7c706f5016601c882700064a544bc89a326f204ec02c807b046622443fa833f06a2411c0de87bd02ba23cc21a871b2ae106f624784c480f74a544bc89a3000614847ed837b016a1c8c1b58121126a10343fa893109d9016601c92950006136c08640398072000c3aa8a76807300e453b40538b4244fc00f845305d6157201cc07b052229dc03d803900b20cfc029851502be09140de837d064a13b42288866837b016401c833f00f6014c0af8233252a090c5bd8031048a000c28a836904ca24d20d2cda31b3a35e43e28db282bf0dec156836b04e501ee02c815f00f5068e23a893482bf000c94a844d021a2c04095c5a10b7d043640884df06da0dac155407b80b2000c58080530a2a01ec08a824500061d240864115885a09aa086c37b015b1c94196407b80b24a5401c80031022137c1b6836b0556007c03d901911b501ee02c92950006204426f8749172e2c040298515070214e4a4d826a80b3016453b406d8b4215f4091405980060164036920715b101b603d92950702014c1be836d067601b203dc0530072000c0a1813b00f6217408688e3015a0de4583812a815b217408685210a2a1cbc1bd882108463fcc99981a280f7014c01c894f0a2a000c3c680ad0e3e0da41b58379252a24d44b181bd05060fec14c807b1ed502b602980390286598c09d8059129e1454001872f06f602b4903811505c60bb411b930522ce0fec22484070e8e15442ab8fc906620bdc0af4115885e257c22940ad80a601b601c872f228a069202cc039129e014c001860d00b20e041be836d0f8e02b4036810d067502b61be91e50a2a1e3449a80ad140e59c413c40ad8a7e154c0d98359015a39b478681151ba5016601c800300a6050c09d83d700b20de494a882880b3050cb31894f0a2a000c1bd836b039a01640de8963086222ac47d80971ca6009a0e6c37b06d6000c0e6844d252a258a0e6c37b0e46000c3a4894f0a4215643188539114a0c640c5842f0a8e1b8201cca77000600e40e6838104660c02132c26509d90c061be836d070247ac132c8e715b1073601c81cd06f20ac20e6c13b02864a54001837b105203ce11987f480730734029851500060f7401c838123ca0df41b5830705a6092c3db824904ca24d45bd80592772497414c8f371e1a374c736830101e64274869430786fa0db41c09295060e0cec4af845303490ceeab48820860f0df43e3830f23d500e6132803906f20dac38f80530006258c02c82830523481c8dc4283827614842ac853902560cea02cc44d0f8d00e609d814300a61454001872f06f600e412587b7046e099441489632772497403a829900b23e1429c95730675099606580d5107100e61bd813b0286000c29080530e5e2a2c94a8829072e4ee438d874724ba00e4229933307f63fcc4af4039a77214540d285f51042561c211868b09da010c570829515a613e436d8038834b539419d405380a64cd4001405380a629da044d0f50b421582029c265034a0d5c001834d252a0a0c1a183530e5e253c18380e31fca0fbc90c805323ca015481b83d7011213a48dc408989fa022414884ee8113015426684eb0ac211448ed93a101110c3e5038278860f06941a18357252a039c18383b707dd0c1e0d2834306ae4a5444b80e684cb06943978426846327640e2826500ba385c1188e0484cb0c3c1838f2e834b000c1f6854b07e6000c1ed85a11fca425c501872f034a47947ed805507ae09921edc00307da0fcc0eb8a0308ee0f6c3f1847ba1ea56ac0ae447787e63f9484b91fb07e63f9484b800308ee2c0463344779fb60da43848695100e5394901416782ce10ca230c46108eb168417b446b910a0eba230c5211029114629c8592885f0394069835c884f451c28a41899abe06246c343e790ce447c17bc2f704be120423a847b1b750f86aa1936726d227b2012c3e1004a11842398f4887c33cfc6d584671e7906ce0d98d72879f426c2738c7a877b26544cb8999284e26421ddc5eb07310e9611d85e30731048e28a842d02450e66a09895b00690d8e99c8d5a8677145427683258caa2f220c4cd79031235ca17bc25f05ee11dc2378dd285ef36fc23e8f6a85d7038c81b4299853213d427d8aee85332bec27b8ae884cb4824a93405980b2265c2c2898c8247097c13240758caa2b8a02cc58b0b0e2bf2022d0ed0779000e001804516260e02001c045000604f482a907512a23f4a029cfdb07b50116001804500b201d4063859903f62aa48e5805323ca048c0da40538006014c022805900ea031c2cc813d05320de48e58aa9062e576417581af26c64c941ed87e922350bae001804500b201d40638599027a0a6455495d923960c5c1bc81fb036e076c97593251a220f6a14cd1cb155207ec7ed911b024606dc88785d48247076c31c9218818f254c4d1954e80eb000c06380751552) (ReplayFast.packedGroup 6 0xc4400185a100960f9c1b9833f048a057a025c74906a9002e94a80070006002c0258a8707da0fcc0fb846b11aa003c38193270e0d012e0059295000e000c397804b06fa0dec09b8141027a013c1d7841100a215f42d083e30245014609e872f0e860fcc39381ab042a082a027c00700960df409e81410016000c99a85a1126a013c1f9942509ca0222027c16705ed012e1b4871f0e4a4a54003800300964cd41968935061e0a1c230404b8e3e4a5400380030282553c05c830f2952557421a400b800e000c0258053009e0d4c005837d027a01e499a805108d624d2028c72f228e1182005c007252a013c025837906a6257c45380510016038c38f872502aa014c001815d266a16842ae400b9066002c638404fa52a012c029800700061cbc027837d027a015412a807904d601fc3a185291fad01fe230837280ab001c1be813d026e000c1ee872f06ea09d4629833f12b64cd419290190afa1684091805524ca096401b8491052e4e442618fc110cd01560028f1302fe3cacaae910d1d8a1f147ad404fa52a014c1b4871f009d014e00380032a9e281c05c876b0861012e94a8007000646841bd8b710e4a1c7c029834306ae0154224844d009631c40f881db02b2474202cccdb082632fa02ac7530659014e003837b0e3e4a547ed91a1009f000c3a9871f0e4a24d42be85a1065a2bdc187825e808743d42b140078e5e010c8ed935d000e01543978043226e01641f6804f000653943e88052809f001c02a83f303fa010c94a8003014a08cc121804f06fa082c05e949e809f000c02a804f07d90156003804300060d4c1a6805503ea0c348ed880722f2484203dc7c12421015602191db00a901d63f3812680ab010c1a6800706a6000c03a83ef00a7201c027c3a72421010e003800323e6016402192eb047a092c027878d00a60fcc92e81f508f60c3421682511d3a36fc0b8898280a7016452b80438006010c1f6805323ca152a029c00700864a5402c800306f20154029807b0476044c12987d080f70c34403405380aa0fcc0fa847b000608cc10587f50e9201fa021d2950086014c00380ad00860df41b691e500060fbc7d1921080a7000c003837d12aa0cfc02c836d1122014c1f483a723e6091480c81b1000a479413a92652536411c11285450baa04348e88845097212cc1e7918303ba354c0c4897110aa06844ec823109b213847098ec080a71c7c39283ef03ea039c23d84490ac5010e02c904720324a54003800306f2015403d842f00a60c5c1f4835d021e01d44039321023217d42c984cb18f6010a029c07b085e001c00183ef021607d439e8052808747cc2e387d1008643ac0a3407b800e000c94a805901e60fa403d80550227051c08d9210821b580428c84e721364862079c33f000e2554122827500aa411c80c800323e60f741f790f503ea039c18681470062044c08d8433276639cc932893501e606fc2b040f38a8a21d42278005034a06cc0b8815720662812056c31707d20d7408785d4814b4a541bd871f0e4a0e041f984a721ea01fe052856280b301640018fdb0a9501ee00180758b1e174a02cc3811fb6000c1f78053a2e64842003c003266a001a01cc82f07e5001e01c882700f6016401c8007252a01fc903828700a60e041be830f098a01440de4053815a014c9dc925d00aa481c03a83fb21fe114c125895880eb131403a824b023901d623a807480a7000c1bd87250e3e014a056c0f3094d01fe003929500f60164001844f089a01fc1c091e506fa0db41878821126a02b423a407f800601ec227800700b200e4086805506f2046487f88e900fd046639783a480ff0de402a80a50e5e046411b820b0b4215f406082f700fe01d208cd0dd04aa497410b807526660bda086c003089e3f6c08c80ad91da509448d40a58e5e0ac402a837904660e6430e82ae800f01ec02c803915ee4a54003838123ca0df4823836d061e131420188210345001e01c805900f62bdc94a8007240e0294056904700aa13141fd90ff08a6092c21740ada40e0dec39285a2814b481c19f834528160434122824321fe13143de8874800f01ec02c803900061cbc3a4844f0ae602b408c904700aa0de4052824b226a001a052c3790e92029440341199fb60dec187860b034502b60018b0100f6113402c812a80f701ec4138038814b0de4397881b072e1c9c08c834680f7016400181cd00f60154052837c80f74a5403d8039037a0df203dc059252a01ec05681cd277200e400181210726092c40d81190b4215f42ac874706e6219c45b826b01860992090c1cd06f20164056878d024109ae217857284032bcc2d58afc839b016400180a506f506f626d88a6815b016494a807b015a0f54002812186f60df402a81470b4215f410380311ef2376449f843326ca086a056c003014b1c7c056407b80060164052837d06f60154131807a814b000c3a480ac80f71d24105832c80b300e4001882700b201ec94a81bd240e0484052837d061e4dda052c003037a481c413872f028604ec1c980a508a64c1411b8958814b107c4af8449039a45fc052808082434a54001838106f602d40a1830f0242112447481cd8986131434d868d040106f622688110242137a03dc0590072000c290872f252a25e44d1855126f204ec03d810d07f20de48b3410d86f60dac3fa833f02bd))))) (q (q (q (ReplayFast.packedGroup 6 0x44dc060c5b513e102060278081048a02d42ea9601013b1f049cf4081827602744488227027602740408890814f1c9c201861f01821a1c93282ae813b050c397837b114e17240a188a7010314dcadd404f8006080c02780cb23da0b5402580218042394c04880931aa626bc70488a8809f020402795b706d202740538a76809f0204adb872506d61bf44b1804f01df069c06d8924814b1c7c665404f81021bf4adb836b12c6050c11e872506d21c7c003924b00060db41018539014a16440b0818902fa56dc11e872506d21c7c003924b0e46013c15840a5ab6e0da41b5823d0006080c2cf8067014a4bac22685150aaa048a040c081013a03bc00180650eae0182077c081017902ae0018207206e0de408682b08103000c04e8065040602ac040836923ca0b9c08580d113ae03bc3ab80c301d503be001836905ce3f6c06889d7068208cc0aa83a9055d03ae4c085af1419020604091f1028604ec00180810eae027407582331122205c06d80f481d7020404e8143000601941bd87250e3e229c3a980db15010206001809d00ca03ac119824316f602041be80ef0e3e1d4c54040b38212012a040c0eb0466090c5bd803102be0204059415f81d60de4119824316f6205c12280ab013a000c101872f02be4f748a381b1031205fc2cf93df297e06f63e085a482ff00c41e980650eaa256c0d2811f133e27245108a15143a286415a817e836300c40b0815d12b6038463a415f81d60de4119824316f600c400180ab013a0194397815f0096020c15087072a5220440d181b10c59057e29c80310006080c0af817d031106964d7812701b9057e29c94df02c21d5454040eb800602ac04e806507020dec29c871f0ea603ac025907b0212057a0bfc739102502b6056817f08ca11c479e417f9d1605b476640eb86f61c7c3a983810a72000c39780eb02fe502c158417f80ca057ea6f8a8081d7451c15840ab813a000c0758fdb23ca0b9c11982450486258c06880e5102e02ac28d815f01b653aa0afc53902be123ca75415f898a53aa0aac1a3111903ae075804b019e1f040af82330486205c2d240f580ca2a02075c15f0466090c5bd80f5006208cc121881701d614ea07ac15f0466090c5bd8031102e03d422291ea81eb000c0af82450466090c07f818916f6205c04e82030e5e14e40bf871b034603d42c8875b0d3a093c091815514ce115a0d1c74127d105fe0af83790466090c5bd872f127a46e207ac20301ea001406e415f80060f4c04e806504061cbc1c0837b2592050c392871f06d60aac10f815f034e06940bf804b020e0344ac881a320f6000c87d8117008238647648b3282ff05fc06141a78e4a2c1c29d41a5a01603d64d7806500ce28744cf8981143e288450689d1063e1a8c0f280f482ff57a481b855901c2033c22680f282bf0dec04e836b25920aac1c0814302be012cac8836b02fe03440d1c2730edd05fe08b96a482bf0dec1b592c905560e04001815f02fe06220d0c0d104e506261e982031256047c250417f87020dec15880030e4a057c29c872302fe013e28a8af7009e15ca0bfc539040605f60918167880646e20afc5552bd1055eaee845482ab13149038122823f047c0be816d1acd047e73c81711af9001e397804b20f6041c0688006813b470c04e40bd8b324cd42d0409d813a02f4121815501120df40a3811f02364752044c369114e056c0444155813a29da095c6490c6e3052093cb990c6e153a091c3d3004a01d44d74121806217c40a3837d23ca1c7c0898403172d04764da81198b5a26ea089c68908b219fa04ec0bd0466090c04e410d81c2033c1af410baaba44341d640ffaaba4e7a07ec9e914a5027604e8b7a817b02f41c0833714ed03ce1af9648817b0dec1c0836b013a258a056ce9102da3b42052c2f50edd027624d91b881131c8c02988a68103136c94a803480ff1aa4680407987da0fbc19f81f501cd01b6524883b106e416c541405592aa2aa41a291cb155207ec3ad921903b606dca0f92cc80a712448a740518be21a1a027c4890819012e8398fd300920e02003c2f305f61a3c0ef4003800e000c041804507e5002e74e845b1d49001e001838120aa0fcc00191650701000e0038003001649548e58aa923e64a4c397875b14e61fa4025804f25d601441a5920505da233c7ed8449021a0452025c00700162aa48e5831700064a4c6298955009600c429580e707aa0574224936c809f1cbc5548a7323960c5c1ae810f2055012e003800b1552472c18b800324aa4a4c6298955006214ac073815d089240ac2b184b911e61c6c21695708017001c001800b0fca012c188824b0d3247d495a881b06f62dc41fd871f22360cb2013c097012222f401389408097000c99a929500160b4c003819f00a200cc018801f0096518c8f28fdb2b3a15f42d0806d0f1a03fc6ec8f13015203f41428e390f7a027481b82888097001c00580510096013c1f9405196e208dc1248ab6809f001c0f8847b03ee002c001872f006600c400f804f258203f40d3808127220394168404f80da050420e837d0e3e10d2025c00b000e1cbc7d3806d0f924682005c00b23b6000c99a9295000e002c3ac801f006200cc001881b0622012c0278051048a0c0a028c5a106e625941c983e6809f4a54003800b0eb200c4001881b072600c44b2801f000e) (ReplayFast.packedGroup 6 0xdf40a080bc8167153c0668b99028e147c2ee85fd0a6901ae05992a300420694035842c834b553ca56417581a2034c37141578006145413f81228167000c0108157016605d20bec3d302fa3ccc71582d71e3d044e2f881128167576c8ed8067085a0f84059810683030c641af417d87a63a047a88f551c56129458c4175800600840ab95db0a2a019c0838867085a012c12290312b2105560aa815d122a06ea0b3c16706462a6a0b3c6e3154231d20abc021000616842cf81410d4a0df4485936c828f072c5fd4123820e019a090ccf319d233ba085c831182500263158009055d041e0858469020e3dac2318f6482171e643cf8f6908ca3d8a083c46f08ba3dca07acdb31eae119c7a6409da5a619ea002c0050f9d0206040809d19bd03be8c2878281ab172c2d980cd97da2e9c1dc8b9081570ac413e82ac814b3d0478f87f30102244c04ec413082e3302040c415082e32ba03ec18b0d1622fc3df407ba52256ec1554035806a26f2036c44302c1013e0f181e118b500d63238c468043013c0108045009604242ec8021009601f401a8b2f047a008402580cf000601f401a80a50f822cbc1508245044a042406994d720f603440838045009e1cbc04e807b23e6401c3a9871f06fa2cc418d80ab00da26bc04040c188b63d12056c46508be3cfa055d2091dd901b622b86e3015624ac03690f1052a3b4c0b68e9280db24ac03640ab815a049c5cc8ee10f2205b4005407b814a01ec2ce40a586d2479444c920c813b110c0ae40358042012c00194d700fa0344065803506d23f6c8f283ab2b6e08cc09d85f3059501d607a831e806b008402580cf0139008601a8757009e00d4010836923ca3f6c12195b70e5e16540a3811b1fde48240108369000647947ed8243009e00d42ca814702364834adb80e1200e01d2040c9c3137e26f482d89c6806b00841b491e51fb6090cadb804f00061cbc01a8081028e046c7f7920d075a075c2eb92090cea5802040c02123ca47b47ed8233006a090c40b896301b60914492403580420da48f28fdb048608ccadb91ed00061cbc01a81470b3a046c7f7920d077648240708075821a31d201ac0030e5e01d401a9137018100d60108fdb048a01d410d91e50a7204ec1b48243046656dc8f6872f006a13b43ad85f3237212cc34e407580420da47ed82332b6e000c397807524120b9c1a082af15e20ea203ac003014a535c8a1800300ce029401091e506d2042c00194d723ca14e41b4872f006a020403a83b10eb6076c1ec80e526b246e2052c02106d23f6c12182332b6e000c05580a500cd02ae8f2813b23da09842f982e6814b00841b483ab23ca042c040d1e50a7204ec8f68fdb0466258c12183692b6e1cbc01a80750eb646e424a85f309664f1428c4035a3ca47b47ed823302ce258a010c00307a600d406580d503fe008201ac00307a61cbc0408035014a56dc11e86fd111618bc17080670156033409080ef1e8226f47d38180824305d4077d5dd08810336b42919700c902aeaae92112bd1029601a80ab06fa1c7c80580ab06fa0e0412188a7048a08cc01a808100061cbc077842d019a44dc03280a50022247a077c00301560e04122806706fa090c453871f046600d404083d30e5e03bc89b8121002226bc35d8441040a3d02090c38115160df41b683d32aba05540b0812100ca5a1470480fd130103be001824500ce0f4c0528011135e57742208f41137a105c4db40a586da000c0ae816101c204340528c74815700d4040800307a62cc407792a3048a0dec31794970e4a1c7ca4d818b0156055c03286db0ab25a1419e84411eb903be0408b31006a0c2c3ab800300ce0204598803501de048c0aa817d1f6e0f820bec72f02f9060e7a88f1f0cce3d720bed5dd1cce158413b941322bd048e01a85d3009d03be001806705ee00d604080352b6e1bf43928a890dfa08f489f801f0c5e56dc392924b0006013c07791f3200e57a422a92eb058e048cb0081bc81df000c39792eb0eb61a3c0be4035806a03bc1be872506da28b2076c3d3004a03b44d7817102d20d8a0aac1d508f503be01a808101de000c13090070e5e181489b8fcf18e9010e229804281df00d48b980812422167201ac15506fa1c7c3a9815506fa0db41c08233048600d4040859d01de0df438f872522ea100c2b141558102055495188c30e5e013c0d285d50eb612cc26d85a31c0e060a0d2c155009e401c8f995e92546000c04087530e3e0dec1218a8b028e00c422a82c707a6069417c811f0312283c4bd8a01087638a20c4c63713d627e20c1c72504ed05fe2ee85f90cd6166a0aac003010216741e981550aaa21140329685023e247a0aac003010205540bec0650d710556040859d0e5e482400182632422046c0ce85f3021a090c15840f58ca6193450940efaaba4842040c0812b6e1bf4392836b12c603bc04095b706da1c94001804f0b2a019c516800303a2165437e858f2bd22294adb836b12c60f4c8e180652d0a047c50e8a151442287c2ef86a320de136c4f8408181021f0c040813b02aa14ec07a8b671249057e0af81759d1a05c46d8415f82ea060c6b341558e4a3252060d20900ca03044c040f5883e2582040c08107020df4aa6823304861c941b68444810304ec29b8a2d009e16542c7808100061cbc904806507a657a4b42811f1302)) (q (ReplayFast.packedGroup 6 0x2494a8c5280130084008837d0282044c00190070e5e00240228405088216748b48120808b000c803802100120194b42801106f656dc1be814102260f54036803587a6019c220859d037a056c9ee815e801317b4010801106fa050408995b706f60f54036900700061cbc0048405014e11042ce8034801317b4010801106fa050409b81132b6e0dec1ea82430466000c8038009054218ac36982c900ce16742bd93dd020d00262f6802100220df40a0813706f6090c11983d52b6e401c001804500123eb4033857b07c10026157800924ca15ec0914045804200441be8141200e044c2ce40118e4a0084093836d02260584803800300b60e04122809d083a019c220859d02b6004401ac2a5008a00d204ec05b0dfa1c940289007022600840019539276e0c8c04e94210b4502761c093b7054203b4a9c405b803e00b41b6811302c20dac3918051200e0084001814106f2016c1fd844b296a019c220859d0ede056c3c7826903e600d404e80c280b700840a0836b200e044c0019539276e0c8c02d80652c1e564463c94212d0a075408a87a3002611042ce835f15ce05f208ad539276e0c8c02d8021200e31e4ac8836b06f2012c0a080032b220ac40c080970229016ea9c93b706460de40108141003e00b41b6811306d61c8c38f87250006014480386d103e6059a01ac3d31d92016c4d7803513a1016e1e9805b0306069c7464183ad0a153c3238bb2806b00d47ad4167a062058403384410b3a056c0618007009604247d6857b020d056e1e989af00ea3d6a093d58b18a504861e980652d0a30746108793184903b61b68161003e00b403387250da21b4c04481f3037647e407683fd0b45044e010872f02260dec1be8243026e0b02089c0210e920306392958b22ea314c201884e817b5a1462f89ae80a3008402891ed06d2314cadb83af01730654297849b0b5102860b68eb0811f0394a1f406b82ea012c0b340518042000c02881e880b309cc154405180a201ac02c808f2b6e59842828a60811f000c0108051017a476c033806b00b20194b42801f005a00cc1e982cf01820ff41fd83ff0802044c0478cfd0142048409386370dde298a050cf5f1e4618dc0938156811f050429e89a306fa52a41b28187008e045c05c80a10c6e023a08bcf5f1e9e11b46da4047808e53b2089c031022e18aca9c862706f6068c150856f02c2057c0c18a1c818300cc167800300ca0f4caa787bb295a019cb428cfd0226030408b8121082e049c31b8f448183159c2cb8f4101823c7a02cc6890be2016433f95b714c2100ca9c41278b563412090cced19ce1ab467a41139e8e3c8c060c41702ad02e668e8d150d5a3462050c0b901420e8442340b9987e310a047ccc50b5a341202cc01f006200cc9c8868902260fd424b82c92aca03446204051806601ac001802100a24e4402c809702b61e94060840f01720ffc047807f07a63d7c7918121039a2eec12386330b563202047cb990a9e023c31b892a818301ac028802100b2049c00183d30f4a00cc9c880972a9e056c090954f00664e4404b815b00060f4c0e582950182105c7a28f1d039b18dc32489331a3d072e00183d30f4a553c7af812b123a091a093c0212a9e01ac02893910f4a01640018127125505fe2ee8617242a17ea093c54f019a105c0938f6f00ff03042d586e71a0e01fc659415799da23e4619412195622ff42d58c2d19c2336c90d8b38818304846729418812f08f41b0408f819a153c5cc934f108e217c2d58c071b5212b462c405980d6045c02887a30042000c9c8806507a6401c033968500b20fecaa785670b2e0a6c67e86491eb50166315953906f60df414f856f0b3e05047998f5d1eb61bac14d405182ae023c20383fb296a0084aa78003012e1014019806b00a203040e683d3059e523c02c817f0abe2ac20bfc5150c9218dc66182b91a0613d479f40599e8a3d7c37780592686506409040c1800624ac09380c080a3055c04784070042025c019806b0cfe014434782c92aca3e64068949e82af023c1fd80212a9e000c1e9844d0a2a055c032900700ce159c2cb81ca8183153c4958b9902fe211c42f80c11979072eb42828d1ea9055e00f8031005a00cc2f940c1895a1c42059c0cd028e26bc2b680b2811f000c1e980210182019403581cb02ae023c9519685067a07420abc0210182055c39781de83971cbca9c83d52b6e53220abc1cb018200cc03580210006553c0ea95b706f60b3c12281570a2a0f4c0f080ad291d07862a780cd1256049c20b86c30e21055e2f6941b02ae189a0efc42d02821bf4a6441d58e4a25220e8c5a10afa3d720e5c06b0816072ca0d92a308120304019872f29920736adb823d0e3e001c05541cb80420ff420580c100d6000c032968507a614540e5833d1e9e3d647a3845b04b5030603585f1093619fc34780511f5a00cc16480d12aca527a056c0c1015a3cf42388f4881833d340608f568397553c31394b502af1d242cb815680d7008400181e9004201ac20281a5812e168a0c5c2450315025e04b840318a501ae0358827034906f67a58f5508ca3d6a0d8cc5300a717c40ad8052834b0694035872f21e21b6c0d88021034a000c1b88c5307fe168a0d8c02100060dc46298033003e17b4298840c834f05b476741a58042025c629848f00d502f63ab87530e3e) (q (ReplayFast.packedGroup 6 0x1c0758a5901f9001e02091ed000e010c119807d12c6123c8dc40438e5e001402080070eb6015c00191e7007a13cc291829105e214e4021804480fb47940204057a97601060208004808b415427640418006001c4138041009e01f2020c00500220104022800300ae2facb2f80b92779015e020800301d9013e4228006808b001c66e8041800a01044138006808301043978fa7000d01062c08011008a01840018011008a021461080ab237257d4101803d0b3e0104040804f1ef1011600180570b3a011202bc085000e000c397809d0466027c26d80970a46258c8dc95990a8212c402b85d4813f032c06b9073191902760608143013a0dea042d1bf000d02062cf80411dc9015e13086df010901161b785d30e3a18240e985a4800f001c1b495b71fb60364119830501b20114003c005014203640018057047a56dc05a87250e3e0dac00380b3054e474417783390a1e0f44930957e80af4c9402b8011197603cc040824500ae03640a0954f233202f404f40f380ae0364008859f2bb632ea040c057002203648d08cba80af1cbc06c875b014200440018057048a1a7407681410102426c24f86cd0df24a5447f4081aac210b422080810b3a3c940ab85b117b5015e00180d900ae0dea04fc155013d02d605a95b68143028406c40ed80ae0df206cc005264a00444e68a528033168c24e80e30031033621d817e8103020420d40c186fe203438f836b01660132027c907009e10ec0f340bd8a42170205cc1ab1462188205ac3490d2a59840bb81290a2d015e392871f00ad02ce13982ff0ed102ae6078633182d029e2d0857d1aa101f663d915101c642a202bc18f0b490046001801123860192008c01100060194b32818b00ae10843ac8003002201940c580570852091405a8b2e80af00441228fdb002209140018065031659942518011048a000c032818b000a524c7f8807d06fe015c2e888bf05921b5c7fe407d8006019400882450316524c7f885e50e5e1c9438f8a0700f90296092868080230044001888500c9020e278889a802300447ed8233000601948f682430105004600180650022028694a948b18a600cc00f85f28023000c002806500221cbc050809780de025a050c003000a019403786048023000c03280110142029462b800306e206c2052c34f0143000c032852323924a4400180650e9a18ec62995db093645d42cf407b8a4600143a285eb13be0dac1b6807a813f167c3a392d4812f15c429195bb0b4a1aac04b814d22e61aba04bd1eb13ea447421880e1021a09cc4b7406f8ae247240378910812330dc2d58c30811316c46154083a8ba17ca008d1ed0022020a00bd5d1032a005c393408390e6000c39790f11545013e4e8804f14c901b634f87e080d717bc1114067aa7e039a02fc3ab1dd20f62028d55d0369012e6d98f4508e63d5a023c5df20dd010e437875a806b00d417c402ba0e6020c0154035806a36ac2368f3c806b11e422f8dac8057144c38440278a9e105c06640258bd6186c931868480432e3c1dc8ba4803305342d240058042001432f872f000a44dc02880210e5e00149048025048a08f400c806d2ac2090c112800307a600ac013875305b21c7438f875b06fa04b401a81a50f9a10b42ea86f927ba047c04f82f9022e06245078a110d5a285a016c47908fe3cfa013c3d300ca5a1401381412a9e0df4a4a88ef06ca061c02d89c9143a28844cf9563143100ae0128245047a0084002801900da1cbc9049561048608cc00183d300ca401cb4280270282553c4a98b7b083a0df4a4a88ef2a720d940c3805b0d3e272450e8a150f62267a00cc72f000a44dc001805123e60094122806700421cbc002920900ca5a1492a823d2ac2090c11983d3033e10b40408f1d00320df484f88430a920a8c460921122ea40dc2a881ab092a3d0c7448f3d1d96240c0e7805f09ba05b481c8f30804b000c1e980210e5e0014904806506f64684392871f26ba44dc8ed8753043e5a140128027885a019c2ce844101490096010837b00331c7c0604005800a0da47ed8233004256dc1828005008a0082004c0a11dcd00160108051000a314ca26812d0056006404888b91ca6254c06c80cb005a000c03283d30012114c0258043254647cc88d8433008e01ac04b80c5004a009a035c0d7019600ac079869d044a448c04485cf02bd010e72986db07a65a1419e804311b9001600480050a5e1cbc3ad92a3003e00cc016806b047a252a023c54f173224ac31b80350afe011a02dc7710e9d011e066854f1732051c402892a80873a4c0b88db4800b007c0198009005a1b6c001806507a65a14002824500d500b60048021005a446c02d8c53012619cc9534035819a153c4958417016500b6010804706fa050409b837b04860914119800300121cbc021874b02c200b46298fd9253e532c05e8034805b04dc3a5837b04861cbc016825680870084023837d026e0dec12182330012016c6298fd90126024495381b70e421c6c021408991b22384468905b1199016e010804706f608cc121837d026e00b42f940478042002439192a718a6007c053823d01120de402d86b7008e49947d682ae814f00840048723254e314c00f809d86d601ae055876f0342012a02dc009000601aa004c02100120da4adb819100420024022d1ed002302e462940098042) (ReplayFast.packedGroup 6 0x1f4b2b4011802201dc60385af14a902e6008834e816b004404680b5002202ac1a7872d1f4e02ac1a7808d00ee02f4147907f017252c42d78cd5045628aa05cc72d0e62004c2c0909b0b7203fc30c8434802301dc00881510179004e39b9469071a26e2008c077017203cc07e83f70aca02ac291959925221cb403b80bd1f4e23ac46f80130e6202ec00840fd966e0e34077ca2b01ab16cc5a540b9815601bc05e40b58b0a162204fc68d1a1647041da83c50786405c34f86cb279a1424479887b0d0501de05a80ef0156027c03b92910a4601e42fa828f146a0f741cd80b91952195205cc5f5000a1ccc656811d296202e43328e3c80f32554acc88b100f101de03b80ee81734b3c447877d1112218c39994b10d4632dc11786f10516584a03bc0ab013e01dc06a85f501721594094852922ea4844247955d0ab502e600280ab024656bc34d93cf12cd01de055875d013e03541a7849303321a3494f875b00ee255438a80b9125e05ea06ac6932382342c1a981d707864a54288409f815603f4032828f01fa1d3404f80fd00ca1d74055874d286e47bc08b856b01aa01b207ec00301fa00c208ec0ab0d364b3c4478cad12861bca07ec5f50156048407e8005023a0efc8ce8967026e0ed49fe95ae81fb001413a83dd024202ac2fa8127026e4b3c444888f110e1df47d0812301fa2c94593890512021c4a07ec863109203f45ab8b5503262d0a091d2cf11121cccad78ca52962048c1158b4a826f159409b80ed2a32195209bc4db0b7d049e09080ab092646e405591ef0bea04a40938ca482530cbc32a4127800a4b3c444812316960e3459b4123909216cc515886126810486090811f00c9048605588270062267408f812101560d4c3498cd5069e148c65685a3090a477c384869f1f5e12d44918a3e82430d4c2e280aa823f46bc055406d80da405a075cf4d0c2a3c02008c52323d6169447588350021004e286801301d501de34d929f0eb61c6438a8076823b3ea48e440f382ca307a009c0130ba903ae2868a3925321a4c36587050cf2122c41940778586469c03b9233116102ae07980ab01d62b0407980eb0e9a16d43ca411795222d3208ac6892549029634480e1063a0292089c0051969043634486a6820f1a243538b6a81fb0b34364934081f7515c89240f381d603be001803081d7001407586fb136903b61c68579169903ae1c68a2b01b716d45a440d986a20cfc94a80e681af00144ae40c78d16031a065c52501b5031e072878a80cf4a4c24c806681834afcb1a91ea8167148c54491ea80d31c8409c8540809f07ec9664007a40a013c0038059a8ea0e3408e4055a9de2d3a003c0b3000e476c03291a923962aa418b81fb25261cac0348055079601642ea89550cee087447980a1a1862a7a034c06900c901560fd805510c901a61d781fb032a06dc10c921d155101660fd85d513c62aa2024d6531589001e003804f00632c0c1ca838b1341004e0fa81f8800f02d4003869928660ecc009834501dd00361da9124800f181405a80070d22526426b83530252266c02c4007800e02cc018800d000e02cc3c280318aca148ca23920318aa46e2006cbd10b0a2ee2003c63b009e001c0068b79071a27ba006caaf000f013c050872b000e00c42f1949b08560124a2085031112223c3be886329364afc05980a100d22f5c49c8cb705760c9c159800d163101a6a4d92bf081e02cc05080690b6a2902034c06909ee1a7c28086f708720c9c3158ff5001a16d45124049a5361d24b0540318e9a001c050804f01660c343a585232a2a223c3be80c70062103c8f580e9041a4e7c555819b028a0124060829509521bc2060c0a12a2a223c3be80b509ee030437b40c7861a2f5c5dc8bd50d4208245e74031aa2a223c3be88251112218ca3c85b50062251420c8a6c806301a427b877b09062a9c21d8a94800f02d400392950ced001e05980b5000e148c0a885a5033a46e4008802f003600c49e9945909d6034c2ea876d1fa60fa418140c1864e0c0a05eca9d16b502e6249817b066205d42738678816b013c5c140b38d1646a2055c391032d0286818814a813f00143ca85b30139013e001804e813b2b0c1c88ba6812f238c3cb40858f561562040c4b7252d01f636b86d501cd01ee5798cdf0c9633c2039c00300ad01060208ac680d7001407d4061818e576a02bc0052a1a013e02783912ad9013e0028b8c8087001413793b92c6501061ca89bc802f53cc5624011829a001e07080e3079609ea002c005264a0044908800500221cbc02083690a52001caae8745087a426a008c007000a1d14020836923da1cbc021801104ba04f47fd94f5032a005c3cb83cd046601ac68882c48023004400380050e8a010c0278061000e2204020404f80820da48f6800700e6224a021d1e500830014020800322a248440ed90a88083001c80380050022010c0208045acbe2faa020d29114ba010c020823d2b6e4b241b591b9009e0aaa020c0430c861cbc29180070e8a011410f929114ba010c09d814323720104453804f89b61e02022c07b000d010e0038005128e001c00287450006170a020c00711fa1d1439786c70e4e08cc6284007800e4c94002400780820da4adb8041000e013c0c8400780820da4adb8007009e01041b491ed00fa2cc41319093033609da003c0030022)))) (q (q (ReplayFast.packedGroup 6 0x46d424293f90cda5a14435800310062d6405f964080c30e6c2d885b317b6294c04b8b5900d601845da40b781522f6c15a8bc9180a13ec05e80b7182e19642d58bea817b21e443b87fd10c63e84b0e84ff0e1e2fe451b83a2817743bc0639262815316b460282b50152473c43587dd100602f411280ba817b0ad41948f9505ba0b7c5668bb5064e026c0028a5316b2003484140a9890a46e405440bb8d46473c4348863105621e45e485e109ee18f437a8c1705b6526c20784ae815316c45f54097812e000c5da4097800a10fa03bc22b04522d640028acc80c301845f581fb205646bc97c84f1183a02d46108bc9184a46fc6078649082e0cca035cb9f00d60f7404b889f00ee545c60e91ef2369025e1b3948b126e1ff4431852d2a22061c15985a50b4e071c38b871d0e421c942428c1d295e29ac6078b29049a1e2411c809680ef2ed403b8b9f2a0a545c38691b480ef495c8da8763076a01da035c69f0d461aa460e8663182d00de01b901f23d613048094037a026018434b80370d1a1a6c3498c0f173e30745948c21056a177c035800316b208ac02580a9037204b41ce83090dd61f4a054c22b06ce177c0c385232c8228ec3ff406b80c21a4c610869b165200dc5cf8bb50656012c0358b588097148c0254061815207ec0308b4481531754acd850d18422f2405490130d2e1a3434d8c0f183a064459486490bbe2e7c05e85cf01764f740dd40bd8a862024096886d16b102ee2868c21179219244e2872d0b9e02ec096814116b208ac1ce85df21e2307205dc7d10a8252f46a940a981522ca404c90130d2e1a343498c0f183a06446108bc9173e192415a94d900c22d62025c72d06ce1bb48788c0f183a08ac2ef82dd14761f62016c04b005a36bc2388daa81732aec56740a79daa11b46bf40a588fe11946d640a38146195c0b786511a25028e0b781c3160901be22b845501a6163202cc05908a901b600384250c1501960368065070601ba050d5f5053a115204fc13f10b229ba04ac73b0ec22284484403d8c7a00f2046c6a921b1020e3258d0e80fb2cf42d58b3a80db01b4568406f80ca0e3c4d4406d93220e1455c4065939e0e245b0405981d21072029c15719ea33c41178cec80a308ac31b80cc807b00f422340498b6e0cd201ec853052500ee42482cd16ea4d02014c08f11fd003e001800f0c9a18d432780290fde0192014c00f0c9a17d432a400f8022003c0148aa9068a00c2014c059001e00c41a280110bea02a496080f9012a084c112823f007a02f4014803b0aca032c456403b8e661d44a58888920fe21242ff840f259500a62fa8011001e00c401e80bd0e660d1407c8225258202542c1803b296200a483f403d868a03e49608213012a1a6cb1d9013233a0fcc0149552807702a40db8345023a4f02007c011006200ec8e58aa912aa0c5c037800f0076203c008803123962aa418b8955071a28bc2d8806f136d00ee046800f191651ca009c71d0931003e008800f146a004c8e5964f051e0ed42b2896720fe4ff405c80bc8027003c1478013017a259c2fa907f19ae19542c58585134d004e0089295006200ec0f88013005e0fb2009c011001e00c41e09295002500ee008800f00620f0494a83ef00270484464400f8022003c0fd92f90022003cb27856515520c9c0798967017a0f94967400f8022004c0f881f7006233342c1803b0d26045c685916b076a061405e9017001e027c34f80a50f41003e00880311a1607dc1d788d5001e477a01dd1af12ce160c83f803b19ae02f201dc011002641fc1d78583199a00c40fb81f1005e0fb41e488c925de534414081ad146602ec050402f822224a438e9598802700442fa802f002600ec01e80fd07de00e4029830b0ec900f60088013007600bc20780bd12ce160c9678889109217e42ed92cf111e1df4036817b076a1a7c41f403ba52a00f2009c02f081e004c05e907f0b063172009c011005e103c1f783f3079600c483f858300a20364b3480ff0982004c08f875a805f00ec008802f0d1a563401e80bd0e66160c3a8888f0efa259c02483eb064e020c37b4049802200bc346958d007a02f41da858300d900f634683ef1ff201f2017c02f00774704024402f805e02f44b385830e664b3c4438fa120fe483c35183b5257500be008929507ba067c3a685f507de0fcc1e48583007a00bc0dd81b5014623241ae827525de488c2cb907b014e26dc20b8dbd1d363b5c01d8e5c805f17d401e858300220fbc1e583f307ba067c3a6803100a2168413a80d901fe41eca6280c3005e26dc08384171b7a3a6c76b81a91ded012602485ab134904862919598823f1ed49c140ff878e0f2c1e481bb036e046cabc80a080a3443402840a189160284262407d879603fc051807d0ecd03fe07f81ba805307dc0f8869b01520d14a1992c1057e039c24695a90052231c9c89410823b420496041178d263fe2083d3d52af503fe0db811b2af24b2a07ec68d1ff223c407e83c501fe034c44a40ff878a23c434688b1024a595a07ed2090e320fb41d68357031a1a347fc88f1024a595c47b40f3802202e68d780b5a52607ec81588eb106a141c10e40ab83f64be203bd4e329e901be291806680cb052c0838ab48023004408f814a802302ac008806500ee01bca834011800602d405580b9146a0f7c008407d8d1a) (ReplayFast.packedGroup 6 0x4e8e58aa9062e4a4c0fd83dd0016067c2e382750782297c9f5892922a61d940ed902b036e013c9ee84bd097e00ec8b58ff90c061d4c3ad8d2d00ea34f469b8d31007e07ba005c0e3003a472c00584e701ca017c00987a080bf002c27193ca805b017c17493a104261a2c165401d8016138c02b90c30ea5002e06980e501064c94030875323961c7c3a0800b00be446c7cc802d1fa6021c00e949f05ca0724165402d81061d4c3a0806123964c94072871f0016017c7cc911b01a600b40e4938f16160ab2016c0830ea61d0403091cb264a039438f800b011e4794ab585d48017020c3a9874100c2472c07191f302c64c9406980e500fe002c1388c7524ba02e455f807d298200b2005c7530e821c6c8e591f3264a01bc7f188ef01ae002c493408f84e231d4a81407f81061ca43ad80830ea6039403091cb01c61ca42ea938d000a1d0438d91f302c60b6499280d3124e023c050800ba39613b403f90731fc6181c005408f81a60394044835f257210da044d3df153210b2041d02b00af015c5a24061a64a40ac0474029a0f6018200fd3250e52007c01483d310e22aa43ad87e9243100a600f87530e3e4c947798029155207ec45881012a4100a6779802901c253ea00fc7530e3e53d48e5801f0ea61d5c16c809723e6115c0449325010626bc03e826d130e272c002892c811319742ea4083a396007c3a9875705b2025c8f98457264a020c064805b028e2e64495843b144e4cf46ac40838ea656fc2ea407d81ea02947a4846d1b5d007e16c907b003e415483a800500c1007e83d87530eae0b6404b871f264a560401383d311de007a013c0830459002e00580ad02d22e642a7863700f9007e83d958123e644c43a9875705b2025c22b871b0e3a4c9488d81bb1faa43b400f86070b464cdc01d800b015a01fc0a3802702d21f7a041d07b229606ec0dc81d3020a3f54876801d07520aa4426826680ff0f4c4d780ac80fb39b4734845b11de398203dc7770c7a2e12039cb4518ce00c202acc2318321a8460f4053944601162d98ac2806f5574a5e85a4805f12fc06291f8804b056488d401598ae00bc03982d3069e02bc03e8089006e24ec195804500aa0014aa2835b00f631bc3258229122e005484280830d1a124c32d802501520f4c1dc8ef0808b00dc49d8089069e315c03982d3015e01f41b38387008a0244637932500fe02a484283b900a502460448387008a01cc1158015200e020a00ac073011200dc49d832b069e315c16980af00fa473431985dd002a21240a7908510f202643468493098e1bda01bcc57011200dcaa293df07220112044c02f0cdd00de002805518ae1a4c1c3803681072f942d58bfe80ff01fc818402f805e315a03fc493017500be8df802e80a70ad4029402f805e003c637402f805e000c02a402f805e01ee39590f718ad00be0178c6e80a71a8c1cf81d910061c2c451920e806f446c022402f805e0d3c88d8cbb00e60b4c006402f810600bc62b807305a60d3c057868d0d26014c1b3807b0bbe0ad401b83b503b21d4c3a0873f00fd00de349868d2b6200da03dc8c50c66401c68085ab19c5014e0488633200e30bc2d58c34806f01cc11580370d3e1e9c3a9874100fd00be041929500e608ac1a782d3197602bc3468693056e52cc03d8089076a027416e87d90faa1fb4425885f0612494c29983ed07de014c0f8802e813b01cc65d8693069e0b4c05782b70d1a52ccae280898bbe0ad41b3822b224a07643ff88010fda212c3ed830924a60b7429986eb19e1020e039822b05a60d3c0418cbb015e1a3415b809d2965020e04195d918ad020e039822b05a60d3c1d780830e22022404ed297056a1b3c42383270ff603ea041c34f00e60b4c1d7822b0106421494b88510fe202748038be4813b16aca7f83770266401c504408380e61a4c1a782d3075e4214039822b242e211c3fd808301220d9c15a86cf2b8a0e7a041c0730456485c423885f041e01f65c885ab172901ce055807300fa003c022407d905a4814637407398ae01f403985ab01562faa03ec0730b5602aca1b8005013901ce05580730d36474453e407b80f608042d5808280e702ac596807d00e60e1c3bf40ab815620b2057d62d075d02ae0a98c5681532fb42d58c06811302a40448c28815316ac39a40a78f4a08d415e40978e821d242ce4081826a2754534812f16c901de07881ea801701dc040800b1d55020622f84651d3101de7528e9f08e23a52033c1b300ce35943088d7480cf11fc23c8e98807700ec43f8076807701ac5e390070ea61c7438d80770102227c4d98389157e00ec16c8bbb0b6629041e091cb15520c5c033403b8e5252b45df85ad17723e9c5378b17123a00ec5e0408180d62f1c3a98743177a401c9928bcb17864fc4a5583b5177e472c16c877880ef01ac0018b4680d7249c002826d157d01860dd81b7023657da025c0a708be11e46c04037856a0b748eb94da801b018461291af001a02d4602400d80e62d648d78191173e0d9c60e8b29056a177c03b85ab17d6148c01b804b14760c9c3ff800d07e101860358beb00c230842d580ab180901868d7806080d746bc51a8c2100c32ca40c88047973e307435182b51792020460780b7008e2f6c030806b17d5020603b86490101011e35180a9008e303a035c2b50d460e6c3ae80af2372)) (q (ReplayFast.packedGroup 6 0x35ca006c0150e5a16bc2d68057003a2f6c6078fa700190026003874d071a015c00e800f0012044c02040098622027c5a44007800226ec45a80070012015c4e2800f137a16b42d789b512e229bc21280688013001c00089bb264a1d544e389b90b6e26cc00489bd0022270c27d851d200e26fa008c0111c1e2702008c009137a001c4d99325138e1d544dc8001137616dc3a98741137e18dc04a4009800e00244da800ba2ae29ba004c0010231001e00a80018012000400389c505b22cda003c74d00ae000c004800112e2001c2da89b4800f002400891bf1969000600091f3000e24dc00091f3004a001c02b802912aa002400e800b1fc64a6c016400b800247cc01280070032015c01489550012004c00d800b011646741a281f5055e0ac410882ff04d208fc3a480e7089e0c34042842d037d006e009800123e60094003801900ae00a44aa801b011646741a281731f5207d415782b104220bfc13480e70972113c186856309da438c0ae401b805647cc00d8c21181e1924977892903ea0fbc0ee80dc803725541f983ed055e0ac40fa83210dba084407384b92bc2113c276401990fe2dba009c007000247cc02b802500522554004872b048243dc005cb29003a02c45ed809b061a17dc5b64007800247cc02b802500522554004801d00220e3465a890d168e162c0038241161a46fc0588b490136002c320814b0ca62d4c08689668017009400080091a9e38e40bc858f16d9001e7e990730036029c00340018016000c013801f0012004c00e800b16b204bc1c48acd005e24dc33b800900622ca40198c2106a604542e28bdb0182026c00080e90a46088400c4033984a24dc2da8bdb0a4646bc03c8046806316d41df8bda805f009c0098009003a00b62d98bea80570d4c2e240278012004c00e838d004e009406a4027804a0e340048011003e004c00e8b510cb2036a00fc009002600740158005004e00441c680ed16a22d4c5a6802d169601b45a3801f12ce50ac44788570b6a0a4c5a4806316a9007e00f8072805b002400985b30039009e01580050012004c00e8b59025e00b40a4844117f2305c5e4859d0876009c732402d8012004c00e802b000a2d640978bf9182e002c5e48059087600b4734863d0c6e3084607835318ce56148fd85131fa500b60098c1717f22f2421d8577001200ac0028059001657a40168539005e319c2768c210b9e18f406e402f8056002c4aa8fe2805b3a840b8816d1b86415476d402b80260094014c0312abe2b32012c0030015007e348802a803b294c1c683951456001451140138016002416c90070ea6000c38d8149002629045268a47148a28ac21d81330712009c5118e690c7a18dc5288a4b06a6319c99f90db23f5004e16c80130b662f7a009d00705b2004c2d98be48027002c803800300120b640a48013003e009400e843b004e39a431e92ec804f53040378e5708ae115493380e501c600cc0b182730192019c0b8835908e2355a012c2d90016000c00f9007002600240a4802516a62d345598645087601c4734806f1abd00961c48044803b2674004800302920d4c63385c520f601bc00e8b19163a2c6c5918413087627cc72c401f826204bc5a5401d86a61714000809b179e2f5421d8e690c6e476c5e940138012000c0a4803b010205ac4ce8abf162e0d4c63385c520f61ea45dc400b8012015c16c800b000a014c1c78b3480172cd41c280ee8013004c035801300ae0074068800920e647cc070816305fa002c3a9874108ae1d5c00f85cf05b2067c2e38025004e354c01480052236010c016838f159218f406f86f9159500b655e8645175d00a6a45923c804f171c0cf801300ae47cc3a987410016007c3ab85cf08ae007417e80e102c603440049073004a0b649928729004e0dd44df863d138614349ae96252af5009e068907301c2058c02b8729137226fcb1582fd033e171c31e86450c6e009c017843b005a3b746e28ea3038203c401490a30d623c141918f7c805f26b40028998805b191417e85bd0b7600a46c081eb01ee369418c831503d900a602e8077009642ac708402791ae22bc5c488ca804b015c99280dd2c5622cc4e389b9137e10ec3ba8f7b1dbe07142dd80768013004c02b91f3003a03840b180d10ea61c7c005801f0eae173c3a0837b001250b4a808065010e206432280dd1341002600980570ea61c7c1bd800b0eae007c2e782d9001200a415840098026015c3a9871f06f647cc00e80e102c60344005874108ae1c6c3ab801f0b9e4c9418b831306823f2418a803b0a320ab402692371fc6181c01380250012015408586b50ebe03aa012c12b00f5002602b93251ebe00244d7401d8016004c02b932523e61d5c16c801f0ea600743a084570e3e1c742e7916b004a024c01780cf021e0424289885b18ea023c138803b023604f41bd925d005a02e42d18aa5006900be005801300ae007c3ab85cf0ea645ac012955d01264c948f982d9003a1d0422b871f01ce03140c6802f03764f7401f803b0fae0d7c34b84bb18ea028c01a80dd135d00fe02b93250dfe022463a827124ba2afc05c8034805f41ec0d784bf06fa146437f808e804b06dc10c8103005d00762e7872907b20f4ca6b818d0eb600943f44013a056004c8e58aa9062e4a4c0fd800b021e232445880e710e221940ed867d0a31) (q (ReplayFast.packedGroup 4 0x4c948038753180e2ffc38d87310e862fbc0018bbf169e446c0078bfd0bba003458f899d02a6300c5e886a920dd003e5df801517fe301c3488a6f0d16300c28a86db17a213dc1488f74801b08ac02880230d5a300c9048c00801700145a74009800e00042d685af002a002400685af0b5a002c04f8bdb264a1d54803875317ba2f3c5dc8bd50e62476c2db8bd909f60232005ca4300160072006c5ad0b5e000400a8009000e00349928755001e291c52186c514aa16dc2918a41200e293431b91c9012a293a007c001002a001c2d685af001200343aa9325001e00441b88005028246848f2907906fa24641e98cf900b600845ee40118002005400385ad0b5e00240068755264a00440098b5b169a16dc5a3900701422d4c31b843b1ef5004e00080150eaa4c940038385176e401c5d18ba90b6e2ebc31b843b012a01245d88e0f176500465a883851759003e0008015000e16b42d78009001a1d54803800f17a62fc46048bc127be5764606803d1815003e0008015200e1d54992872d00220f8c00780cf03ee00e2008c5ad17722f745e78bd50b6e18dc21d809500922f5c7078bd8801f000400a87530e3a401c00393df237a00ec7e9812b000200543a993df00761cb41f1916b0e3a401c3aa8037014203742d280b3035612ec1ac80c9144e) (ReplayFast.packedGroup 1 0x4003800900163014001920b17562d3c1c780051589002e1c6800b002d000e00480010e52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35520 : (runProg 6 (evenMask 217) (s35520,get4 s35520 0) p35520).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h46 h64 h76 h91 h94 h100 h109 h111 h116 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s35520 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3594,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z806 u76 76),(R Z4870 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1695 65),(R (R Z5490 u27 27) u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2605,Z6911,Z2605,Z2605⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3833,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z976,Z5010,Z976,Z976⟩,⟨Z1838,(R Z5688 u100 100),Z1838,Z1838⟩,⟨(R Z2767 u125 125),Z7198,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4193 u27 27) u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),Z5180,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2053,Z5843,Z2053,Z2053⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z7603 u116 116),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4749 u76 76),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5380,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2257,Z6786,Z2257,Z2257⟩,⟨Z3351,(R Z7838 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3649,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z856 65),(R Z4903 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1744,(R (R Z5506 u27 27) u91 91),Z1744,Z1744⟩,⟨Z2657,Z6978,Z2657,Z2657⟩⟩,⟨⟨Z287,Z3884,Z287,Z287⟩,⟨Z999,Z5040,Z999,Z999⟩,⟨Z1925,(R Z5706 u100 100),Z1925,Z1925⟩,⟨Z2826,Z7274,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4326 u27 27) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),(R (R Z5216 u27 27) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2112 121),Z5864,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2961 121),(R Z7658 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z653,(R (R (R Z4784 u27 27) u76 76) u91 91),Z653,Z653⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5430 u27 27) u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6825,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z903,(R (R (R Z4954 u27 27) u91 91) u100 100),Z903,Z903⟩,⟨Z1788,Z5582,Z1788,Z1788⟩,⟨Z2674,Z7045,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z312 7),(R Z4010 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1054,(R (R Z5091 u27 27) u91 91),Z1054,Z1054⟩,⟨Z1969,Z5741,Z1969,Z1969⟩,⟨Z2854,Z7387,Z2854,Z2854⟩⟩,⟨⟨Z485,(R Z4472 u100 100),Z485,Z485⟩,⟨Z1215,Z5304,Z1215,Z1215⟩,⟨(R Z2187 u110 110),Z6713,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z3046 121),Z7772,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4809 u27 27) u76 76) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1579 u27 27),(R (R (R Z5448 u27 27) u91 91) u100 100),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2425 u45 45),Z6864,(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3801,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z941 u27 27),Z4986,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1822,Z5640,Z1822,Z1822⟩,⟨Z2691,(R Z7150 u116 116),Z2691,Z2691⟩⟩,⟨⟨(R u71 Z330 71),(R Z4048 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5135 u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z5778,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2875,(R Z7481 u116 116),Z2875,Z2875⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4618,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1233,Z5347,Z1233,Z1233⟩,⟨(R Z2240 u111 111),Z6748,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7798,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z770,(R (R Z4847 u76 76) u100 100),Z770,Z770⟩,⟨(R u28 Z1612 28),(R (R Z5466 u27 27) u91 91),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u57 Z2518 57),Z6885,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3610,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z811,(R Z4884 u76 76),Z811,Z811⟩,⟨(R u65 Z1703 65),(R (R Z5494 u27 27) u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,Z6923,Z2611,Z2611⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3859,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z980,Z5016,Z980,Z980⟩,⟨Z1898,(R Z5693 u100 100),Z1898,Z1898⟩,⟨(R u126 Z2800 126),Z7257,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4214,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1143 7),Z5188,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2059,Z5847,Z2059,Z2059⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z7621 u116 116),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4758 u76 76),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u28 Z1408 28),Z5409,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2261,Z6793,Z2261,Z2261⟩,⟨Z3357,(R Z7848 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3663,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z877,Z4935,Z877,Z877⟩,⟨Z1757,Z5535,Z1757,Z1757⟩,⟨(R Z2661 u116 116),Z7002,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z293,(R Z3976 u76 76),Z293,Z293⟩,⟨(R (R Z1018 u92 92) u116 116),Z5050,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u46 Z1935 46),Z5712,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2830,(R Z7284 u111 111),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4346 u27 27) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1195,(R (R Z5220 u27 27) u91 91),Z1195,Z1195⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5871,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7680 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4794 u76 76),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1487,(R (R Z5434 u27 27) u91 91),Z1487,Z1487⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z6837 u116 116),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3776,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z907,(R (R Z4959 u27 27) u91 91),Z907,Z907⟩,⟨Z1802,(R Z5592 u100 100),Z1802,Z1802⟩,⟨Z2678,(R Z7050 u111 111),Z2678,Z2678⟩⟩,⟨⟨(R u7 Z317 7),(R Z4026 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1070,(R (R Z5097 u27 27) u91 91),Z1070,Z1070⟩,⟨(R Z1975 u110 110),Z5750,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2858,Z7440,Z2858,Z2858⟩⟩,⟨⟨(R Z489 u76 76),(R Z4490 u100 100),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1221,(R (R Z5316 u27 27) u91 91),Z1221,Z1221⟩,⟨Z2196,Z6723,Z2196,Z2196⟩,⟨(R u121 Z3058 121),Z7777,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4824 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1588,(R (R (R Z5452 u27 27) u91 91) u100 100),Z1588,Z1588⟩,⟨Z2459,Z6868,Z2459,Z2459⟩,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3808,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z950,(R Z4992 u100 100),Z950,Z950⟩,⟨Z1826,(R Z5659 u100 100),Z1826,Z1826⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7156 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z334,Z4080,Z334,Z334⟩,⟨Z1109,Z5141,Z1109,Z1109⟩,⟨(R u71 Z2016 71),Z5782,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2884,Z7490,Z2884,Z2884⟩⟩,⟨⟨(R u28 Z549 28),Z4730,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u121 Z1268 121),(R Z5357 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2244,Z6756,Z2244,Z2244⟩,⟨(R (R Z3259 u125 125) u128 128),Z7808,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z779,(R Z4853 u76 76),Z779,Z779⟩,⟨Z1640,(R (R Z5470 u27 27) u91 91),Z1640,Z1640⟩,⟨(R u121 Z2542 121),Z6889,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R Z4890 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1715,(R (R Z5498 u27 27) u91 91),Z1715,Z1715⟩,⟨Z2620,Z6939,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3863,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z984 28),Z5020,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1903,(R Z5698 u100 100),Z1903,Z1903⟩,⟨(R u126 Z2809 126),(R Z7263 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z386,Z4274,Z386,Z386⟩,⟨(R u7 Z1149 7),Z5201,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2072,Z5851,Z2072,Z2072⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7627 u111 111),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z631,(R Z4763 u76 76),Z631,Z631⟩,⟨(R u28 Z1412 28),(R (R Z5421 u27 27) u91 91),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2271,Z6807,Z2271,Z2271⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z888,Z4942,Z888,Z888⟩,⟨(R Z1761 u100 100),Z5548,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2665,(R Z7020 u116 116),Z2665,Z2665⟩⟩,⟨⟨Z297,(R (R (R Z3990 u27 27) u76 76) u91 91),Z297,Z297⟩,⟨(R (R Z1022 u92 92) u116 116),Z5066,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1951,Z5716,Z1951,Z1951⟩,⟨Z2842,(R Z7292 u116 116),Z2842,Z2842⟩⟩,⟨⟨Z453,(R (R Z4356 u27 27) u91 91),Z453,Z453⟩,⟨Z1204,Z5242,Z1204,Z1204⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6022 u116 116),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3018,Z7697,Z3018,Z3018⟩⟩,⟨⟨Z689,(R (R (R Z4800 u27 27) u76 76) u91 91),Z689,Z689⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5439 u27 27) u91 91),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6852,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z911,(R (R Z4963 u27 27) u91 91),Z911,Z911⟩,⟨(R Z1813 u100 100),Z5601,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2682,Z7069,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z321 71),(R Z4032 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1075,Z5122,Z1075,Z1075⟩,⟨(R u7 Z1984 7),Z5770,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2863,(R Z7459 u116 116),Z2863,Z2863⟩⟩,⟨⟨Z497,(R Z4510 u100 100),Z497,Z497⟩,⟨Z1225,(R (R Z5321 u27 27) u91 91),Z1225,Z1225⟩,⟨Z2223,Z6731,Z2223,Z2223⟩,⟨(R (R Z3092 u58 58) u64 64),Z7783,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4836 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1600 u91 91),(R (R Z5457 u27 27) u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),(R Z6875 u111 111),(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,Z3521⟩⟩,⟨⟨⟨Z161,Z3823,Z161,Z161⟩,⟨(R Z968 u91 91),(R Z5000 u100 100),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1830,(R Z5668 u100 100),Z1830,Z1830⟩,⟨Z2748,(R Z7168 u116 116),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z339 7),Z4096,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1121,Z5151,Z1121,Z1121⟩,⟨Z2030,Z5786,Z2030,Z2030⟩,⟨(R (R Z2899 u54 54) u64 64),Z7513,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u28 Z554 28),(R (R (R Z4736 u27 27) u76 76) u91 91),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 Z1280 121),Z5363,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2248,(R Z6761 u111 111),Z2248,Z2248⟩,⟨Z3318,Z7823,Z3318,Z3318⟩⟩,⟨⟨Z787,(R Z4857 u76 76),Z787,Z787⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5475 u27 27) u91 91),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2550 121),Z6894,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R Z4896 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1728,(R (R Z5502 u27 27) u91 91),Z1728,Z1728⟩,⟨Z2651,Z6955,Z2651,Z2651⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨(R u28 Z988 28),Z5036,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u109 Z1911 109),(R Z5702 u100 100),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u126 Z2816 126),Z7267,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4318 u27 27) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),(R (R Z5211 u27 27) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2079 u100 100),Z5858,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2953 121),Z7639,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4767 u76 76),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u28 Z1420 28),(R (R Z5426 u27 27) u91 91),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6813,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3729,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z897,Z4950,Z897,Z897⟩,⟨Z1765,Z5570,Z1765,Z1765⟩,⟨Z2670,(R Z7032 u116 116),Z2670,Z2670⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4002 u76 76) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1046,Z5083,Z1046,Z1046⟩,⟨Z1960,Z5734,Z1960,Z1960⟩,⟨Z2850,(R Z7367 u111 111),Z2850,Z2850⟩⟩,⟨⟨Z473,(R (R Z4366 u27 27) u91 91),Z473,Z473⟩,⟨Z1209,Z5271,Z1209,Z1209⟩,⟨Z2177,Z6386,Z2177,Z2177⟩,⟨(R u57 Z3029 57),(R Z7728 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z4804 u27 27) u76 76) u91 91),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1557,(R (R (R Z5443 u27 27) u91 91) u100 100),Z1557,Z1557⟩,⟨Z2411,Z6857,Z2411,Z2411⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z916,Z4980,Z916,Z916⟩,⟨Z1817,Z5634,Z1817,Z1817⟩,⟨Z2686,Z7145,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z326 71),(R Z4040 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1082,(R Z5131 u100 100),Z1082,Z1082⟩,⟨(R u7 Z1992 7),Z5774,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2868,(R Z7466 u116 116),Z2868,Z2868⟩⟩,⟨⟨(R Z518 u27 27),Z4566,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1229,(R (R Z5325 u27 27) u91 91),Z1229,Z1229⟩,⟨(R Z2236 u111 111),Z6741,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u126 Z3204 126),Z7790,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4842 u76 76) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1604 u91 91),(R (R Z5461 u27 27) u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6879 u116 116),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3530⟩⟩,⟨⟨⟨Z165,Z3827,Z165,Z165⟩,⟨(R u28 Z972 28),Z5006,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1834,(R Z5674 u100 100),Z1834,Z1834⟩,⟨Z2758,Z7193,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4130 u27 27) u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1127 u94 94),Z5173,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2044,Z5838,Z2044,Z2044⟩,⟨Z2907,(R Z7562 u116 116),Z2907,Z2907⟩⟩,⟨⟨(R u28 Z560 28),(R Z4742 u76 76),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1322,Z5370,Z1322,Z1322⟩,⟨Z2252,(R Z6777 u116 116),Z2252,Z2252⟩,⟨Z3326,(R Z7828 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z799,(R Z4863 u76 76),Z799,Z799⟩,⟨(R u1 Z1672 1),(R (R Z5479 u27 27) u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6898 u111 111),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z807 u76 76),(R Z4872 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1698 65),(R (R Z5491 u27 27) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2607 u116 116),Z6912,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R Z190 u100 100),Z3835,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z977,Z5011,Z977,Z977⟩,⟨Z1839,(R Z5689 u100 100),Z1839,Z1839⟩,⟨(R Z2769 u125 125),(R Z7199 u111 111),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4194 u27 27) u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1137 7),Z5181,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2054,Z5844,Z2054,Z2054⟩,⟨(R (R Z2926 u116 116) u128 128),Z7608,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u28 Z566 28),(R (R (R Z4753 u27 27) u76 76) u91 91),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1405 28),Z5401,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2258,Z6788,Z2258,Z2258⟩,⟨Z3352,(R (R Z7840 u111 111) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3651,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,(R (R Z4906 u27 27) u91 91),Z859,Z859⟩,⟨Z1746,(R (R Z5507 u27 27) u91 91),Z1746,Z1746⟩,⟨Z2658,(R Z6980 u116 116),Z2658,Z2658⟩⟩,⟨⟨Z288,Z3886,Z288,Z288⟩,⟨Z1002,Z5041,Z1002,Z1002⟩,⟨(R u46 Z1926 46),(R Z5707 u100 100),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2827,(R Z7275 u111 111),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4330 u27 27) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),(R (R Z5217 u27 27) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5866,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u121 Z2962 121),Z7659,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z654,(R (R Z4787 u76 76) u100 100),Z654,Z654⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5431 u27 27) u91 91) u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R (R u109 Z2342 109) u110 110) u111 111) u125 125),(R Z6827 u116 116),(R (R (R (R u109 Z2342 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2342 109) u110 110) u111 111) u125 125)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z904,(R (R Z4955 u27 27) u91 91),Z904,Z904⟩,⟨Z1789,Z5586,Z1789,Z1789⟩,⟨Z2675,Z7046,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z314 7),(R Z4012 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1058,(R (R Z5092 u27 27) u91 91),Z1058,Z1058⟩,⟨(R Z1971 u110 110),Z5744,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2855,(R Z7390 u116 116),Z2855,Z2855⟩⟩,⟨⟨Z486,(R Z4474 u100 100),Z486,Z486⟩,⟨Z1217,(R (R Z5313 u27 27) u91 91),Z1217,Z1217⟩,⟨(R Z2188 u110 110),Z6714,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z3047 121),(R Z7773 u111 111),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4810 u27 27) u76 76) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1581,(R (R (R Z5449 u27 27) u91 91) u100 100),Z1581,Z1581⟩,⟨Z2426,Z6865,Z2426,Z2426⟩,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3803,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z942 u27 27),Z4987,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1823,(R Z5653 u100 100),Z1823,Z1823⟩,⟨Z2692,Z7153,Z2692,Z2692⟩⟩,⟨⟨(R u71 Z331 71),Z4058,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1103,(R Z5136 u100 100),Z1103,Z1103⟩,⟨(R u71 Z2007 71),Z5779,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2876,(R Z7483 u111 111),Z2876,Z2876⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4674,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1234,(R Z5352 u100 100),Z1234,Z1234⟩,⟨(R Z2241 u111 111),Z6749,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7799,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z771,(R Z4849 u76 76),Z771,Z771⟩,⟨Z1614,(R (R Z5467 u27 27) u91 91),Z1614,Z1614⟩,⟨(R u121 Z2535 121),Z6886,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3611,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R Z4886 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),(R (R Z5495 u27 27) u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2612 u116 116),Z6928,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3860,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z981 28),Z5017,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u109 Z1899 109),(R Z5694 u100 100),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u126 Z2803 126),Z7260,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4254 u27 27) u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),Z5190,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2064,Z5848,Z2064,Z2064⟩,⟨(R u57 Z2939 57),Z7623,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4759 u76 76),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u28 Z1409 28),(R (R Z5418 u27 27) u91 91),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2262,Z6795,Z2262,Z2262⟩,⟨Z3359,(R (R Z7849 u111 111) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z882,(R (R Z4937 u27 27) u91 91),Z882,Z882⟩,⟨Z1758,Z5544,Z1758,Z1758⟩,⟨(R Z2662 u116 116),Z7005,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z294,(R Z3980 u76 76),Z294,Z294⟩,⟨(R Z1019 u116 116),Z5052,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1937,Z5713,Z1937,Z1937⟩,⟨Z2833,(R Z7285 u116 116),Z2833,Z2833⟩⟩,⟨⟨Z436,(R (R Z4350 u27 27) u91 91),Z436,Z436⟩,⟨Z1197,(R (R Z5221 u27 27) u91 91),Z1197,Z1197⟩,⟨(R u121 Z2123 121),Z5872,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7683 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z679,(R Z4797 u76 76),Z679,Z679⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5436 u27 27) u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6848,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3778,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z908,(R (R Z4960 u27 27) u91 91),Z908,Z908⟩,⟨Z1803,(R Z5595 u100 100),Z1803,Z1803⟩,⟨Z2679,Z7055,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z318 71),(R Z4027 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1072,(R (R Z5099 u27 27) u91 91),Z1072,Z1072⟩,⟨(R Z1976 u110 110),Z5754,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2859,Z7453,Z2859,Z2859⟩⟩,⟨⟨(R Z490 u76 76),(R Z4494 u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1222,(R (R Z5317 u27 27) u91 91),Z1222,Z1222⟩,⟨Z2198,Z6725,Z2198,Z2198⟩,⟨(R Z3069 u91 91),Z7778,(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4826 u76 76) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1589,(R (R (R Z5453 u27 27) u91 91) u100 100),Z1589,Z1589⟩,⟨Z2463,Z6869,Z2463,Z2463⟩,Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3809,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z964 u91 91),(R Z4995 u100 100),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1827,(R Z5660 u100 100),Z1827,Z1827⟩,⟨(R (R Z2741 u54 54) u61 61),Z7158,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4082,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1114,Z5142,Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z5783,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2885,(R Z7499 u116 116),Z2885,Z2885⟩⟩,⟨⟨Z551,(R Z4733 u76 76),Z551,Z551⟩,⟨(R u121 Z1270 121),(R Z5358 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2245,Z6757,Z2245,Z2245⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R Z7810 u116 116),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z780,(R Z4854 u76 76),Z780,Z780⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z5471 u27 27) u91 91),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u121 Z2544 121),Z6890,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R Z4891 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1723,(R (R Z5499 u27 27) u91 91),Z1723,Z1723⟩,⟨Z2623,Z6940,Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3864,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z985 28),Z5022,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u109 Z1905 109),(R Z5699 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u126 Z2812 126),Z7264,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z387,Z4278,Z387,Z387⟩,⟨(R u71 Z1158 71),(R (R Z5208 u27 27) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2076,Z5854,Z2076,Z2076⟩,⟨(R u121 Z2949 121),(R Z7628 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4764 u76 76),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u28 Z1413 28),(R (R Z5422 u27 27) u91 91),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2274,Z6810,Z2274,Z2274⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3694,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,Z4945,Z892,Z892⟩,⟨(R Z1762 u100 100),Z5549,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2667,(R Z7029 u116 116),Z2667,Z2667⟩⟩,⟨⟨Z298,(R (R (R Z3991 u27 27) u76 76) u91 91),Z298,Z298⟩,⟨Z1023,(R (R Z5073 u27 27) u91 91),Z1023,Z1023⟩,⟨Z1953,Z5718,Z1953,Z1953⟩,⟨Z2847,Z7294,Z2847,Z2847⟩⟩,⟨⟨Z456,(R (R Z4358 u27 27) u91 91),Z456,Z456⟩,⟨Z1205,Z5245,Z1205,Z1205⟩,⟨(R u46 Z2154 46),Z6030,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3019 57),Z7701,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R (R Z4801 u27 27) u76 76) u91 91) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1499 u125 125),(R (R Z5440 u27 27) u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6854 u116 116),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z912,(R (R Z4964 u27 27) u91 91),Z912,Z912⟩,⟨(R Z1814 u100 100),Z5610,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2683,Z7073,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z322 71),(R Z4034 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1076,(R Z5127 u100 100),Z1076,Z1076⟩,⟨(R u7 Z1986 7),Z5771,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2864,Z7460,Z2864,Z2864⟩⟩,⟨⟨Z500,Z4516,Z500,Z500⟩,⟨Z1226,(R (R Z5322 u27 27) u91 91),Z1226,Z1226⟩,⟨Z2224,Z6733,Z2224,Z2224⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),(R Z7785 u116 116),(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4838 u76 76) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1601 u91 91),(R (R Z5458 u27 27) u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),(R Z6876 u116 116),(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,Z3524⟩⟩,⟨⟨⟨Z162,Z3824,Z162,Z162⟩,⟨(R Z969 u91 91),Z5002,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1831,(R Z5669 u100 100),Z1831,Z1831⟩,⟨Z2751,Z7179,Z2751,Z2751⟩⟩,⟨⟨(R u7 Z340 7),Z4098,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1123 u94 94),Z5155,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2036,Z5787,Z2036,Z2036⟩,⟨(R (R Z2900 u54 54) u64 64),Z7518,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z555,(R Z4737 u76 76),Z555,Z555⟩,⟨(R Z1282 u91 91),Z5366,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2249,(R Z6762 u116 116),Z2249,Z2249⟩,⟨Z3319,(R Z7825 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z788,(R Z4859 u76 76),Z788,Z788⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5476 u27 27) u91 91),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2551 121),Z6895,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z4898 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,(R (R Z5503 u27 27) u91 91),Z1729,Z1729⟩,⟨Z2652,(R Z6957 u116 116),Z2652,Z2652⟩⟩,⟨⟨Z267,Z3880,Z267,Z267⟩,⟨Z989,Z5037,Z989,Z989⟩,⟨(R u109 Z1914 109),(R Z5703 u100 100),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u126 Z2818 126),Z7268,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4319 u27 27) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),(R (R Z5212 u27 27) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2081 u100 100),Z5860,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2955 121),(R Z7641 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4771 u76 76),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1447,(R (R Z5427 u27 27) u91 91),Z1447,Z1447⟩,⟨(R Z2291 u76 76),Z6814,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3732,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z899,Z4951,Z899,Z899⟩,⟨Z1773,Z5575,Z1773,Z1773⟩,⟨Z2671,(R Z7036 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4003 u76 76) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1049,(R (R Z5088 u27 27) u91 91),Z1049,Z1049⟩,⟨Z1962,Z5736,Z1962,Z1962⟩,⟨Z2851,Z7370,Z2851,Z2851⟩⟩,⟨⟨Z476,(R Z4424 u100 100),Z476,Z476⟩,⟨Z1210,Z5275,Z1210,Z1210⟩,⟨(R Z2183 u110 110),Z6478,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3030 57),Z7729,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z4806 u27 27) u76 76) u91 91),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1563,(R (R (R Z5444 u27 27) u91 91) u100 100),Z1563,Z1563⟩,⟨Z2418,Z6858,Z2418,Z2418⟩,Z3488⟩⟩,⟨⟨⟨Z88,Z3795,Z88,Z88⟩,⟨Z924,Z4981,Z924,Z924⟩,⟨Z1819,Z5636,Z1819,Z1819⟩,⟨Z2688,Z7147,Z2688,Z2688⟩⟩,⟨⟨(R u71 Z327 71),(R Z4042 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1088,(R Z5132 u100 100),Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z5775,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2872,Z7470,Z2872,Z2872⟩⟩,⟨⟨(R Z519 u27 27),Z4574,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1230,(R (R Z5326 u27 27) u91 91),Z1230,Z1230⟩,⟨(R Z2237 u111 111),Z6743,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z7792 u116 116),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4843 u76 76) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1605 u91 91),(R (R Z5462 u27 27) u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2507,(R (R Z6881 u111 111) u116 116),Z2507,Z2507⟩,Z3531⟩⟩,⟨⟨⟨Z166,Z3828,Z166,Z166⟩,⟨Z973,Z5007,Z973,Z973⟩,⟨Z1835,(R Z5676 u100 100),Z1835,Z1835⟩,⟨Z2761,Z7194,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z344 7),Z4148,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1128 u94 94),Z5175,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2047,Z5840,Z2047,Z2047⟩,⟨Z2908,(R Z7576 u116 116),Z2908,Z2908⟩⟩,⟨⟨(R u28 Z562 28),(R Z4745 u76 76),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5375,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2253,Z6780,Z2253,Z2253⟩,⟨Z3328,(R (R Z7830 u111 111) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z800,(R Z4864 u76 76),Z800,Z800⟩,⟨(R u65 Z1689 65),(R (R Z5480 u27 27) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6899 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3606,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z809 u76 76),(R Z4874 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1700 65),(R (R Z5492 u27 27) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2608 u116 116),(R Z6915 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3854,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u28 Z978 28),Z5014,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1871,(R Z5690 u100 100),Z1871,Z1871⟩,⟨(R Z2770 u125 125),(R Z7200 u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4195 u27 27) u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1139 7),Z5184,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2055,Z5845,Z2055,Z2055⟩,⟨(R Z2928 u128 128),(R Z7615 u111 111),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z568,(R Z4754 u76 76),Z568,Z568⟩,⟨(R u28 Z1406 28),Z5403,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2259,Z6789,Z2259,Z2259⟩,⟨Z3353,(R Z7844 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3656,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,(R (R Z4922 u27 27) u91 91),Z864,Z864⟩,⟨Z1755,(R (R Z5508 u27 27) u91 91),Z1755,Z1755⟩,⟨Z2659,Z6988,Z2659,Z2659⟩⟩,⟨⟨Z289,(R (R Z3915 u27 27) u91 91),Z289,Z289⟩,⟨Z1008,Z5045,Z1008,Z1008⟩,⟨Z1928,Z5710,Z1928,Z1928⟩,⟨Z2828,(R Z7276 u116 116),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4334 u27 27) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),(R (R Z5218 u27 27) u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),Z5868,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2963 121),Z7663,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z657,(R Z4789 u76 76),Z657,Z657⟩,⟨Z1484,(R (R Z5432 u27 27) u91 91),Z1484,Z1484⟩,⟨(R (R (R (R u109 Z2344 109) u110 110) u111 111) u125 125),Z6832,(R (R (R (R u109 Z2344 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2344 109) u110 110) u111 111) u125 125)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z905,(R (R Z4956 u27 27) u91 91),Z905,Z905⟩,⟨Z1790,(R Z5588 u100 100),Z1790,Z1790⟩,⟨Z2676,Z7048,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z315 7),(R Z4014 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1060,(R (R Z5095 u27 27) u91 91),Z1060,Z1060⟩,⟨(R Z1972 u110 110),Z5745,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2856,(R Z7393 u116 116),Z2856,Z2856⟩⟩,⟨⟨(R Z487 u76 76),(R Z4476 u100 100),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1219,(R (R Z5314 u27 27) u91 91),Z1219,Z1219⟩,⟨Z2189,Z6715,Z2189,Z2189⟩,⟨(R u121 Z3055 121),(R Z7774 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4811 u27 27) u76 76) u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1582,(R (R (R Z5450 u27 27) u91 91) u100 100),Z1582,Z1582⟩,⟨(R Z2427 u45 45),(R Z6866 u111 111),(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3805,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z943 u27 27),Z4989,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1824,(R Z5656 u100 100),Z1824,Z1824⟩,⟨Z2719,Z7154,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4062 u27 27) u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1106,(R Z5137 u100 100),Z1106,Z1106⟩,⟨(R u71 Z2010 71),Z5780,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2877,(R Z7484 u116 116),Z2877,Z2877⟩⟩,⟨⟨Z547,Z4682,Z547,Z547⟩,⟨Z1235,(R Z5353 u100 100),Z1235,Z1235⟩,⟨Z2242,Z6751,Z2242,Z2242⟩,⟨Z3255,(R Z7801 u116 116),Z3255,Z3255⟩⟩,⟨⟨Z774,(R Z4850 u76 76),Z774,Z774⟩,⟨(R u28 Z1623 28),(R (R Z5468 u27 27) u91 91),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u121 Z2538 121),Z6887,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),(R Z4887 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,(R (R Z5496 u27 27) u91 91),Z1706,Z1706⟩,⟨Z2613,Z6933,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z982,Z5018,Z982,Z982⟩,⟨Z1900,(R Z5695 u100 100),Z1900,Z1900⟩,⟨(R u126 Z2806 126),Z7261,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4256 u27 27) u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1146 7),(R (R Z5193 u27 27) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2070,Z5849,Z2070,Z2070⟩,⟨(R u57 Z2941 57),(R Z7625 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z628,(R Z4761 u76 76),Z628,Z628⟩,⟨(R u28 Z1410 28),(R (R (R Z5419 u27 27) u91 91) u100 100),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2267,(R Z6804 u116 116),Z2267,Z2267⟩,⟨Z3373,(R Z7851 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z885,(R Z4940 u100 100),Z885,Z885⟩,⟨(R Z1759 u100 100),Z5545,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2663 u116 116),Z7011,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z295,(R Z3986 u76 76),Z295,Z295⟩,⟨(R (R Z1020 u92 92) u116 116),Z5053,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u46 Z1942 46),Z5714,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2836,(R Z7287 u111 111),Z2836,Z2836⟩⟩,⟨⟨Z440,(R (R Z4351 u27 27) u91 91),Z440,Z440⟩,⟨Z1198,Z5237,Z1198,Z1198⟩,⟨(R u121 Z2125 121),Z5962,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7685 u111 111) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z680,(R Z4798 u76 76),Z680,Z680⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5437 u27 27) u91 91),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6849,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z909,(R (R Z4961 u27 27) u91 91),Z909,Z909⟩,⟨Z1805,(R Z5596 u100 100),Z1805,Z1805⟩,⟨Z2680,Z7059,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z319 71),(R Z4028 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1073,(R (R Z5100 u27 27) u91 91),Z1073,Z1073⟩,⟨Z1977,Z5757,Z1977,Z1977⟩,⟨Z2860,Z7456,Z2860,Z2860⟩⟩,⟨⟨(R Z492 u76 76),(R Z4502 u100 100),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1223,(R (R Z5318 u27 27) u91 91),Z1223,Z1223⟩,⟨Z2207,Z6726,Z2207,Z2207⟩,⟨Z3071,(R Z7780 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z722 7),(R Z4831 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1594,(R (R Z5454 u27 27) u91 91),Z1594,Z1594⟩,⟨Z2472,(R Z6872 u116 116),Z2472,Z2472⟩,Z3517⟩⟩,⟨⟨⟨Z141,Z3818,Z141,Z141⟩,⟨Z966,(R Z4997 u100 100),Z966,Z966⟩,⟨Z1828,(R Z5661 u100 100),Z1828,Z1828⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7165 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4084,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1115,Z5144,Z1115,Z1115⟩,⟨(R u71 Z2022 71),Z5784,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2888,Z7508,Z2888,Z2888⟩⟩,⟨⟨(R u28 Z552 28),(R Z4734 u76 76),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 Z1271 121),(R Z5360 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2246,Z6759,Z2246,Z2246⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z7813 u116 116),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z783,(R Z4855 u76 76),Z783,Z783⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5472 u27 27) u91 91),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2547 121),Z6892,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R Z4892 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,(R (R Z5500 u27 27) u91 91),Z1724,Z1724⟩,⟨Z2632,Z6942,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3866,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z986,Z5025,Z986,Z986⟩,⟨(R u109 Z1908 109),(R Z5700 u100 100),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u126 Z2813 126),Z7265,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4306,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),(R (R Z5209 u27 27) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2077 u100 100),Z5855,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z2951 121),(R (R Z7630 u111 111) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u109 Z635 109),(R Z4765 u76 76),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u28 Z1414 28),(R (R Z5424 u27 27) u91 91),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2280,Z6811,Z2280,Z2280⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z894,Z4946,Z894,Z894⟩,⟨Z1763,Z5567,Z1763,Z1763⟩,⟨Z2668,Z7030,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z3992 u27 27) u76 76) u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1032,(R Z5076 u100 100),Z1032,Z1032⟩,⟨Z1954,Z5732,Z1954,Z1954⟩,⟨Z2848,Z7298,Z2848,Z2848⟩⟩,⟨⟨Z459,(R (R Z4362 u27 27) u91 91),Z459,Z459⟩,⟨Z1207,(R Z5251 u100 100),Z1207,Z1207⟩,⟨(R Z2160 u58 58),Z6174,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3020 57),Z7723,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z4802 u27 27) u76 76) u91 91),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1553,(R (R Z5441 u27 27) u91 91),Z1553,Z1553⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6855,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3787,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z913,(R (R Z4965 u27 27) u91 91),Z913,Z913⟩,⟨(R Z1815 u100 100),Z5611,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2684,Z7076,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z324 71),(R Z4038 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1077,(R Z5128 u100 100),Z1077,Z1077⟩,⟨(R u7 Z1987 7),Z5772,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2865,Z7461,Z2865,Z2865⟩⟩,⟨⟨(R Z514 u27 27),Z4541,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1227,(R (R Z5323 u27 27) u91 91),Z1227,Z1227⟩,⟨Z2230,Z6739,Z2230,Z2230⟩,⟨(R (R Z3120 u92 92) u128 128),Z7787,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4839 u76 76) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1602 u91 91),(R (R Z5459 u27 27) u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),Z6877,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,Z3527⟩⟩,⟨⟨⟨Z163,Z3825,Z163,Z163⟩,⟨Z970,Z5003,Z970,Z970⟩,⟨Z1832,(R Z5670 u100 100),Z1832,Z1832⟩,⟨Z2755,(R Z7185 u111 111),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z341 7),Z4106,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1124 u94 94),Z5159,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2041,Z5788,Z2041,Z2041⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7520 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4738 u76 76),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1288,Z5367,Z1288,Z1288⟩,⟨Z2250,Z6763,Z2250,Z2250⟩,⟨Z3321,Z7826,Z3321,Z3321⟩⟩,⟨⟨Z794,(R Z4861 u76 76),Z794,Z794⟩,⟨(R u1 Z1663 1),(R (R Z5477 u27 27) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z6896,Z2560,Z2560⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R Z4899 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1735,(R (R Z5504 u27 27) u91 91),Z1735,Z1735⟩,⟨Z2655,Z6974,Z2655,Z2655⟩⟩,⟨⟨Z268,Z3881,Z268,Z268⟩,⟨(R u28 Z990 28),Z5038,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1920,(R Z5704 u100 100),Z1920,Z1920⟩,⟨Z2821,(R Z7270 u116 116),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4320 u27 27) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),(R (R Z5213 u27 27) u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2082 u100 100),Z5862,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2956 121),Z7652,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z646,(R Z4778 u76 76),Z646,Z646⟩,⟨Z1461,(R (R Z5428 u27 27) u91 91),Z1461,Z1461⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6816 u116 116),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3750,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z901,(R (R Z4952 u27 27) u91 91),Z901,Z901⟩,⟨Z1779,Z5578,Z1779,Z1779⟩,⟨Z2672,Z7038,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4004 u76 76) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1051,(R (R Z5089 u27 27) u91 91),Z1051,Z1051⟩,⟨Z1963,Z5737,Z1963,Z1963⟩,⟨Z2852,(R Z7375 u116 116),Z2852,Z2852⟩⟩,⟨⟨Z483,Z4430,Z483,Z483⟩,⟨Z1212,Z5296,Z1212,Z1212⟩,⟨(R Z2185 u110 110),(R Z6622 u116 116),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z3032 57),Z7769,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z705,(R (R (R Z4807 u27 27) u76 76) u91 91),Z705,Z705⟩,⟨(R Z1574 u27 27),(R (R (R Z5445 u27 27) u91 91) u100 100),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2420,Z6859,Z2420,Z2420⟩,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3799,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z938 u27 27),Z4984,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1820,Z5637,Z1820,Z1820⟩,⟨Z2689,Z7148,Z2689,Z2689⟩⟩,⟨⟨(R u71 Z328 71),(R Z4044 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5133 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z5776,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2873,(R Z7471 u111 111),Z2873,Z2873⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4582,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1231,(R Z5340 u100 100),Z1231,Z1231⟩,⟨(R Z2238 u111 111),Z6744,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3211,Z7793,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4845 u76 76) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,(R (R Z5463 u27 27) u91 91),Z1606,Z1606⟩,⟨(R u57 Z2509 57),(R Z6883 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3534⟩⟩,⟨⟨⟨Z179,Z3829,Z179,Z179⟩,⟨Z974,Z5008,Z974,Z974⟩,⟨Z1836,(R Z5678 u100 100),Z1836,Z1836⟩,⟨Z2764,Z7195,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z361 71),Z4177,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1129,Z5176,Z1129,Z1129⟩,⟨Z2049,Z5841,Z2049,Z2049⟩,⟨Z2914,Z7584,Z2914,Z2914⟩⟩,⟨⟨(R u28 Z563 28),(R Z4746 u76 76),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5376,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2254,Z6784,Z2254,Z2254⟩,⟨Z3335,(R Z7831 u111 111),Z3335,Z3335⟩⟩,⟨⟨Z804,(R Z4865 u76 76),Z804,Z804⟩,⟨(R u65 Z1692 65),(R (R Z5488 u27 27) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6900,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3609,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z810 u76 76),(R Z4875 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1701 65),(R (R Z5493 u27 27) u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2610 u116 116),Z6919,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3858,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u28 Z979 28),Z5015,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1897 u45 45),(R Z5691 u100 100),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R Z2771 u125 125),(R Z7225 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4201,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),Z5185,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,Z5846,Z2058,Z2058⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7616 u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z599,(R (R Z4756 u76 76) u100 100),Z599,Z599⟩,⟨(R u28 Z1407 28),Z5405,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2260,(R Z6791 u116 116),Z2260,Z2260⟩,⟨Z3355,Z7845,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3658,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z871,Z4927,Z871,Z871⟩,⟨Z1756,Z5532,Z1756,Z1756⟩,⟨(R Z2660 u116 116),(R Z6990 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z292,(R Z3974 u76 76),Z292,Z292⟩,⟨(R Z1017 u92 92),Z5047,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1931,Z5711,Z1931,Z1931⟩,⟨Z2829,Z7278,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4342 u27 27) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,(R (R Z5219 u27 27) u91 91),Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z5869,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7665 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z663,(R Z4792 u76 76),Z663,Z663⟩,⟨Z1485,(R (R Z5433 u27 27) u91 91),Z1485,Z1485⟩,⟨(R (R (R (R u109 Z2345 109) u110 110) u111 111) u125 125),Z6835,(R (R (R (R u109 Z2345 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2345 109) u110 110) u111 111) u125 125)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3775,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z906,(R (R Z4957 u27 27) u91 91),Z906,Z906⟩,⟨Z1791,(R Z5591 u100 100),Z1791,Z1791⟩,⟨Z2677,Z7049,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z316 7),(R Z4022 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1067,(R (R Z5096 u27 27) u91 91),Z1067,Z1067⟩,⟨(R Z1974 u110 110),Z5748,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2857,(R Z7421 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R Z488 u76 76),(R Z4478 u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1220,(R (R (R Z5315 u27 27) u91 91) u100 100),Z1220,Z1220⟩,⟨Z2194,Z6718,Z2194,Z2194⟩,⟨(R u121 Z3056 121),Z7775,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4812 u27 27) u76 76) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1583,(R (R (R Z5451 u27 27) u91 91) u100 100),Z1583,Z1583⟩,⟨Z2454,(R Z6867 u116 116),Z2454,Z2454⟩,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3806,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z947,(R Z4991 u100 100),Z947,Z947⟩,⟨Z1825,(R Z5657 u100 100),Z1825,Z1825⟩,⟨Z2735,(R Z7155 u111 111),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z333 71),(R Z4074 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1108,Z5138,Z1108,Z1108⟩,⟨(R u71 Z2013 71),Z5781,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2878,(R Z7488 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z548,Z4698,Z548,Z548⟩,⟨(R u57 Z1242 57),(R Z5356 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,Z6755,Z2243,Z2243⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z7806 u116 116),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z777,(R Z4852 u76 76),Z777,Z777⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5469 u27 27) u91 91),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z6888,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3617,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R Z4889 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R (R Z5497 u27 27) u91 91),Z1712,Z1712⟩,⟨Z2619,Z6937,Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3862,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z983,Z5019,Z983,Z983⟩,⟨(R u109 Z1902 109),(R Z5696 u100 100),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u126 Z2807 126),(R Z7262 u111 111),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4268 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1148 7),Z5198,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,Z5850,Z2071,Z2071⟩,⟨(R u57 Z2946 57),Z7626,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u109 Z629 109),(R Z4762 u76 76),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u28 Z1411 28),(R (R Z5420 u27 27) u91 91),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨Z2269,Z6806,Z2269,Z2269⟩,⟨Z3375,(R (R Z7852 u111 111) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z887,Z4941,Z887,Z887⟩,⟨(R Z1760 u100 100),Z5546,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2664 u116 116),(R Z7014 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z296,(R Z3987 u76 76),Z296,Z296⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R Z5058 u27 27) u91 91),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z1947 u54 54),Z5715,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2837,(R Z7288 u116 116),Z2837,Z2837⟩⟩,⟨⟨Z452,(R (R Z4354 u27 27) u91 91),Z452,Z452⟩,⟨Z1203,Z5240,Z1203,Z1203⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5970,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7687 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z683,(R (R (R Z4799 u27 27) u76 76) u91 91),Z683,Z683⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5438 u27 27) u91 91),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6851,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3782,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z910,(R (R Z4962 u27 27) u91 91),Z910,Z910⟩,⟨Z1808,Z5598,Z1808,Z1808⟩,⟨Z2681,Z7064,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z320 71),(R Z4030 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1074,(R (R Z5101 u27 27) u91 91),Z1074,Z1074⟩,⟨(R u7 Z1981 7),Z5759,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2862,Z7457,Z2862,Z2862⟩⟩,⟨⟨Z493,(R Z4508 u100 100),Z493,Z493⟩,⟨Z1224,(R (R Z5320 u27 27) u91 91),Z1224,Z1224⟩,⟨Z2217,(R Z6729 u116 116),Z2217,Z2217⟩,⟨(R u28 Z3091 28),Z7781,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4833 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1595,(R (R Z5455 u27 27) u91 91),Z1595,Z1595⟩,⟨Z2498,Z6874,Z2498,Z2498⟩,Z3519⟩⟩,⟨⟨⟨Z156,Z3822,Z156,Z156⟩,⟨(R Z967 u91 91),(R Z4998 u100 100),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1829,(R Z5665 u100 100),Z1829,Z1829⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7167 u111 111),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4094,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1118,Z5145,Z1118,Z1118⟩,⟨(R Z2024 u111 111),Z5785,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2897,(R Z7510 u116 116),Z2897,Z2897⟩⟩,⟨⟨Z553,(R Z4735 u76 76),Z553,Z553⟩,⟨(R u121 Z1279 121),(R Z5361 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2247,Z6760,Z2247,Z2247⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7817 u116 116),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z784,(R Z4856 u76 76),Z784,Z784⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5474 u27 27) u91 91),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z6893,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R Z4893 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1726,(R (R Z5501 u27 27) u91 91),Z1726,Z1726⟩,⟨Z2634,(R Z6944 u116 116),Z2634,Z2634⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3868,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z987 28),Z5027,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1909,(R Z5701 u100 100),Z1909,Z1909⟩,⟨(R u126 Z2815 126),Z7266,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4317 u27 27) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),(R (R (R Z5210 u27 27) u91 91) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2078 u100 100),Z5857,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2952 121),(R Z7632 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u109 Z638 109),(R Z4766 u76 76),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u28 (R Z1415 u27 27) 28),(R (R Z5425 u27 27) u91 91),(R u28 (R Z1415 u27 27) 28),(R u28 (R Z1415 u27 27) 28)⟩,⟨(R Z2289 u100 100),Z6812,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3386⟩⟩,⟨⟨⟨Z35,Z3713,Z35,Z35⟩,⟨Z895,Z4948,Z895,Z895⟩,⟨(R Z1764 u100 100),Z5569,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2669,(R Z7031 u111 111),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z304 7),(R Z3999 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1044,Z5078,Z1044,Z1044⟩,⟨Z1956,Z5733,Z1956,Z1956⟩,⟨Z2849,Z7303,Z2849,Z2849⟩⟩,⟨⟨Z472,(R (R Z4364 u27 27) u91 91),Z472,Z472⟩,⟨Z1208,Z5258,Z1208,Z1208⟩,⟨Z2166,(R Z6342 u116 116),Z2166,Z2166⟩,⟨(R u57 Z3021 57),(R Z7725 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z4803 u27 27) u76 76) u91 91),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1556,(R (R Z5442 u27 27) u91 91),Z1556,Z1556⟩,⟨Z2407,Z6856,Z2407,Z2407⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z915,(R Z4979 u100 100),Z915,Z915⟩,⟨(R Z1816 u100 100),Z5613,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2685,Z7078,Z2685,Z2685⟩⟩,⟨⟨(R u71 Z325 71),(R Z4039 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1079,(R Z5129 u100 100),Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z5773,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2866,Z7464,Z2866,Z2866⟩⟩,⟨⟨Z515,Z4564,Z515,Z515⟩,⟨Z1228,(R (R Z5324 u27 27) u91 91),Z1228,Z1228⟩,⟨Z2235,Z6740,Z2235,Z2235⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),(R Z7789 u116 116),(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4840 u76 76) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1603,(R (R Z5460 u27 27) u91 91),Z1603,Z1603⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z6878 u111 111),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3528⟩⟩,⟨⟨⟨Z164,Z3826,Z164,Z164⟩,⟨Z971,Z5005,Z971,Z971⟩,⟨Z1833,(R Z5673 u100 100),Z1833,Z1833⟩,⟨Z2757,Z7189,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z342 7),Z4114,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1126 u94 94),Z5163,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2042,Z5800,Z2042,Z2042⟩,⟨(R (R Z2904 u54 54) u64 64),Z7542,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4739 u76 76) u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5369,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2251,Z6764,Z2251,Z2251⟩,⟨Z3322,(R Z7827 u111 111),Z3322,Z3322⟩⟩,⟨⟨Z798,(R Z4862 u76 76),Z798,Z798⟩,⟨(R u1 Z1666 1),(R (R Z5478 u27 27) u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,Z6897,Z2576,Z2576⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z4901 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1743,(R (R Z5505 u27 27) u91 91),Z1743,Z1743⟩,⟨Z2656,Z6977,Z2656,Z2656⟩⟩,⟨⟨Z269,Z3882,Z269,Z269⟩,⟨Z997,Z5039,Z997,Z997⟩,⟨Z1924,(R Z5705 u100 100),Z1924,Z1924⟩,⟨Z2825,Z7273,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4322 u27 27) u91 91) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),(R (R Z5215 u27 27) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),Z5863,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2957 121),Z7656,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z652,(R Z4782 u76 76),Z652,Z652⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5429 u27 27) u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6817,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3754,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z902,(R (R Z4953 u27 27) u91 91),Z902,Z902⟩,⟨Z1787,Z5579,Z1787,Z1787⟩,⟨Z2673,Z7044,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z310 7),(R Z4006 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1053,(R (R (R Z5090 u27 27) u91 91) u100 100),Z1053,Z1053⟩,⟨Z1966,Z5739,Z1966,Z1966⟩,⟨Z2853,(R Z7381 u116 116),Z2853,Z2853⟩⟩,⟨⟨Z484,Z4441,Z484,Z484⟩,⟨Z1213,Z5301,Z1213,Z1213⟩,⟨Z2186,Z6674,Z2186,Z2186⟩,⟨(R u121 Z3045 121),Z7771,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4808 u27 27) u76 76) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1578 u27 27),(R (R (R Z5447 u27 27) u91 91) u100 100),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2423 u45 45),(R Z6861 u116 116),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3800,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z940,Z4985,Z940,Z940⟩,⟨Z1821,Z5638,Z1821,Z1821⟩,⟨Z2690,(R Z7149 u111 111),Z2690,Z2690⟩⟩,⟨⟨(R u71 Z329 71),(R Z4046 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5134 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z5777,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2874,(R Z7472 u116 116),Z2874,Z2874⟩⟩,⟨⟨(R Z541 u76 76),Z4614,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1232,Z5342,Z1232,Z1232⟩,⟨Z2239,(R Z6746 u116 116),Z2239,Z2239⟩,⟨Z3231,(R Z7796 u116 116),Z3231,Z3231⟩⟩,⟨⟨Z758,(R (R Z4846 u76 76) u100 100),Z758,Z758⟩,⟨(R u28 Z1611 28),(R (R Z5464 u27 27) u91 91),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u57 Z2512 57),Z6884,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3545⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3830,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u28 Z975 28),Z5009,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1837,(R Z5687 u100 100),Z1837,Z1837⟩,⟨(R Z2766 u125 125),Z7197,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4179,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),Z5178,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,Z5842,Z2052,Z2052⟩,⟨Z2920,(R Z7586 u116 116),Z2920,Z2920⟩⟩,⟨⟨Z564,(R Z4747 u76 76),Z564,Z564⟩,⟨(R Z1339 u94 94),Z5378,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2256,Z6785,Z2256,Z2256⟩,⟨Z3337,(R Z7832 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z805 u76 76),(R Z4866 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1694 65),(R (R Z5489 u27 27) u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6909,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3593⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35520 ok35520)
