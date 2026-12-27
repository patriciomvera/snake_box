import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s15757 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1044916484390191124) (lf 90117) (lf 90117)) (lf 1450033) (lf 14832853149) (lf 8412526029114077249560)) (node (lf 918828892453707908) (lf 12953559221) (lf 1117020816129425608) (lf 9150395803058917769260)) (node (lf 819738705199775878) (lf 44535120453701) (lf 3227907) (lf 1035927977370370102)) (node (lf 15369281699) (lf 6376005711) (lf 3244369) (lf 981901274516242516))) (node (node (node (lf 1597587) (lf 8560199085085080240196) (lf 1597587) (lf 1597587)) (lf 12148170899) (lf 15369789603) (lf 9150449835259330035736)) (node (lf 9731940489) (lf 4765294659) (lf 1925351) (lf 8486322028001467220020)) (node (lf 85232590957989897410068490) (lf 57729796874249) (lf 3293455) (lf 9150503897146556252218)) (node (lf 15503646887) (lf 14027432137) (lf 3514795) (lf 9150639029324633423974))) (node (node (lf 13221666949) (lf 9002857884217955877012) (lf 9003074083391570215076) (lf 6715425576528734748700)) (node (lf 14161191059) (lf 117111478853827) (lf 2007251) (lf 9150503893848021368884)) (node (lf 14832345229) (lf 50033081294923) (lf 3309863) (lf 8634058116775067467840)) (node (lf 127555161342088) (lf 1531272257522516036) (lf 3359091) (lf 8560226073697495678984))) (node (node (lf 13490069641) (lf 66524816023605) (lf 62129454243941) (lf 9150485866255372320796)) (node (lf 117110136316053) (lf 8412670172895966150788) (lf 8120901689) (lf 7379562420672666271798)) (node (lf 2885984291) (lf 42336231399437) (lf 3473723) (lf 981894677446475848)) (node (lf 26941055131685) (lf 48933972287513) (lf 100064618741814) (lf 7453223273088327909388)))) (node (node (node (node (lf 155659) (lf 936830092259754004) (lf 155659) (lf 155659)) (lf 11216124826914795126800) (lf 14832804045) (lf 7379517368183718068248)) (node (lf 385055) (lf 12685058205) (lf 1630361895557480490) (lf 9150449846254446313516)) (node (lf 48929945346057) (lf 48933703852103) (lf 3482023) (lf 1116992771199991862)) (node (lf 15369347237) (lf 14027448523) (lf 3424597) (lf 1053958868554301524))) (node (node (lf 2483101701) (lf 12550824099) (lf 8634112179769926238370) (lf 8412670144302153367576)) (node (lf 1187977) (lf 13356277955) (lf 15705358542) (lf 9150422829054728552500)) (node (lf 102265051635858) (lf 128107132035271) (lf 3277079) (lf 9150611983537613340730)) (node (lf 15637733541) (lf 1728595) (lf 3457381) (lf 1103466581033435156))) (node (node (lf 319495) (lf 31339772698647) (lf 56631493189671) (lf 9150395794262824747036)) (node (lf 12013756563) (lf 117111747322053) (lf 134155586912434) (lf 981883682330198068)) (node (lf 6375596055) (lf 120410416455883) (lf 3457325) (lf 1026926275673751616)) (node (lf 90067113590792198824411146) (lf 1098999269653364932) (lf 3252619) (lf 6124985642184786214924))) (node (node (lf 221195) (lf 172627285393450) (lf 62129454243913) (lf 954848890426392604)) (node (lf 7822122132367603810436) (lf 98531217785703672605851654) (lf 16712106216) (lf 9150449851752004452406)) (node (lf 12013838499) (lf 1495237412451287052) (lf 3547567) (lf 1026930673720262728)) (node (lf 1351106279510458404) (lf 52232909840411) (lf 6641530511643681980440) (lf 1044912086343942156)))) (node (node (node (node (lf 548883) (lf 93464394399786) (lf 548883) (lf 548883)) (lf 105564995944592) (lf 192420910841886) (lf 7084387477402337886232)) (node (lf 1187975) (lf 1581243) (lf 1062978719843958954) (lf 1035922479812231212)) (node (lf 84122774184073) (lf 48933166964745) (lf 3260681) (lf 7822320309438543102010)) (node (lf 99517413499013) (lf 1695947) (lf 3359067) (lf 9150621008329054142554))) (node (node (lf 9463472261) (lf 1387139475112869924) (lf 1603338648727339044) (lf 9150566928849641881624)) (node (lf 1712273) (lf 13624729795) (lf 7583965233) (lf 8412580087702768582708)) (node (lf 1286173) (lf 114912455598217) (lf 3244315) (lf 1116994970223247418)) (node (lf 11879620745) (lf 14295916739) (lf 3359083) (lf 5534653800828964536328))) (node (node (lf 1368199) (lf 100617260679318) (lf 15638257831) (lf 819740901605031964)) (node (lf 29139004497941) (lf 125907571875973) (lf 2007221) (lf 9150611980239078457396)) (node (lf 1581213) (lf 981897982156300482) (lf 3375413) (lf 1053947873438023744)) (node (lf 129204227498147) (lf 1098999269653250196) (lf 3539321) (lf 7231790286609372577804))) (node (node (lf 42334217805837) (lf 12550824107) (lf 66527500738633) (lf 1026906484464451612)) (node (lf 7822230220957885309060) (lf 13490512067) (lf 1941693) (lf 918834387058524214)) (node (lf 15235080355) (lf 114912724033677) (lf 3260743) (lf 1053952271484534856)) (node (lf 103915460059301) (lf 120960977617098) (lf 702645112269930520) (lf 7674584206371291693076)))) (node (node (node (node (lf 1335429) (lf 1044949469739221048) (lf 1335429) (lf 1335429)) (lf 3959873587) (lf 7181492323) (lf 7379562404179991855128)) (node (lf 5435957261) (lf 1581121) (lf 15906676941) (lf 7379517383576880857140)) (node (lf 1269787) (lf 44535120437257) (lf 3162383) (lf 8633977048683239768122)) (node (lf 8412526040113556504708) (lf 12396576851988690042896) (lf 3162463) (lf 1053967664647323748))) (node (node (lf 10000375941) (lf 99517816152213) (lf 130307766132901) (lf 1035911484695953432)) (node (lf 1812127763) (lf 46734412161093) (lf 974899) (lf 8486403092794760036404)) (node (lf 156132597465100) (lf 1044945627757707400) (lf 3195173) (lf 9150503900445091135552)) (node (lf 96768164659336) (lf 1728659) (lf 3285391) (lf 7674728314962298044424))) (node (node (lf 9740205138888510980100) (lf 35737953558553) (lf 127008828350631) (lf 864776897878818844)) (node (lf 99516071190675) (lf 8412670172896167502018) (lf 2039929) (lf 9150639001836842729524)) (node (lf 1581201) (lf 1053962173398212802) (lf 3506485) (lf 9150503904843137646664)) (node (lf 128654404575394) (lf 14094483606) (lf 3383707) (lf 666609716570521612))) (node (node (lf 774704907479523460) (lf 12953559227) (lf 15638257893) (lf 9150638988642703196188)) (node (lf 10256632915856673923078) (lf 15503777987) (lf 991297) (lf 981884781841825846)) (node (lf 1351717) (lf 8707854109071898083468) (lf 3375437) (lf 1035940071998275660)) (node (lf 8707709976289488437388) (lf 120410617757850) (lf 6862999526919656341528) (lf 8560054943508725055508))))) (node (node (node (node (node (lf 155653) (lf 882786896731209748) (lf 155653) (lf 155653)) (lf 62125695688749) (lf 1810645) (lf 810731503327019032)) (node (lf 253963) (lf 12953559213) (lf 1925227) (lf 819749697698054188)) (node (lf 1253401) (lf 48933166964805) (lf 3252619) (lf 9150620988537844842550)) (node (lf 125906229436579) (lf 5302214727) (lf 3342673) (lf 1026937270790029396))) (node (node (node (lf 1597603) (lf 8560226106682844512324) (lf 1597603) (lf 1597603)) (lf 12550856883) (lf 15772475619) (lf 900803495874592792)) (node (lf 1187981) (lf 5033730115) (lf 15772475599) (lf 819754095744565300)) (node (lf 102814874558611) (lf 57730333745161) (lf 3326223) (lf 954865383100809274)) (node (lf 1035927981061849222) (lf 14027432081) (lf 3375461) (lf 1117019159479058534))) (node (node (lf 13221798021) (lf 1098981675319459988) (lf 9003074085041038983332) (lf 7084360458003596869660)) (node (lf 10403111059) (lf 125907571876035) (lf 1859795) (lf 8412670159695316156468)) (node (lf 8117414155484147122316) (lf 50032947060803) (lf 3326247) (lf 981890279399964736)) (node (lf 127555161325704) (lf 1531272257522515988) (lf 3424627) (lf 5534689831825006821388))) (node (node (lf 13490135177) (lf 66524279119897) (lf 66527500755045) (lf 918820093407363100)) (node (lf 99516339626117) (lf 8412670172896167501956) (lf 66527500640313) (lf 7822284278442500816950)) (node (lf 2886000675) (lf 44535388872717) (lf 3506491) (lf 9150566955237920948296)) (node (lf 26941055131661) (lf 66526426865689) (lf 105562176880704) (lf 765688906225369100)))) (node (node (node (node (lf 286731) (lf 8560226080294565445652) (lf 286731) (lf 286731)) (lf 12953460909) (lf 14832738461) (lf 8412535036313332006936)) (node (lf 647199) (lf 12684992669) (lf 15772442827) (lf 900814490990870572)) (node (lf 48932092846103) (lf 57729796874311) (lf 3178761) (lf 7822284280641524072506)) (node (lf 12148056197) (lf 14027448519) (lf 3473749) (lf 1117009263874408532))) (node (node (lf 4630585349) (lf 12550824083) (lf 1876069) (lf 954846691403137048)) (node (lf 11879456905) (lf 13624713411) (lf 7584161873) (lf 7379562419573154644020)) (node (lf 119857237680274) (lf 114912455614601) (lf 3293463) (lf 1035930176393625658)) (node (lf 11879637129) (lf 6107603027) (lf 3506533) (lf 1103489670777962516))) (node (node (lf 581639) (lf 12282388647) (lf 65427854647335) (lf 6863008536317934354460)) (node (lf 14161240211) (lf 125907840344261) (lf 2040053) (lf 9150566944242804670516)) (node (lf 1286297) (lf 129206509478091) (lf 3522861) (lf 9150611986836148224064)) (node (lf 90068884478223274941366282) (lf 1098999269653364884) (lf 3408249) (lf 6272559594774731063308))) (node (node (lf 352267) (lf 172627285393434) (lf 66527500755017) (lf 9150539909450900865052)) (node (lf 7822230220957885309074) (lf 12027736542807803314182) (lf 2007261) (lf 8486403093894271664182)) (node (lf 15235063971) (lf 1495239061920055308) (lf 3162439) (lf 9150611991234194735176)) (node (lf 1351104630041640972) (lf 1558297154224275482) (lf 6715317487938654404632) (lf 7231817312605183361044)))) (node (node (node (node (lf 548899) (lf 7453367408067613327408) (lf 548899) (lf 548899)) (lf 1466419) (lf 1802448) (lf 8412553050711841521688)) (node (lf 1695889) (lf 1581239) (lf 15906726117) (lf 9150620983040286703660)) (node (lf 10268893321) (lf 57729259986953) (lf 3293449) (lf 8043681238323460374586)) (node (lf 125906229502117) (lf 1695943) (lf 3440987) (lf 1117012562409291866))) (node (node (lf 10000343173) (lf 1387139475112869908) (lf 1603336999258325028) (lf 8486529178191163850776)) (node (lf 14027202705) (lf 14161633475) (lf 1657386792259289136) (lf 8486367063997741006900)) (node (lf 15944730714125) (lf 128106595131529) (lf 3375389) (lf 900825486107148352)) (node (lf 15637815461) (lf 14295916691) (lf 3441003) (lf 630578720528236552))) (node (node (lf 1630343) (lf 35737953558581) (lf 128108608413863) (lf 9150404801462079504412)) (node (lf 46731190542357) (lf 125908377247941) (lf 8121147495) (lf 1035926877858742324)) (node (lf 12953264273) (lf 1053955576194228418) (lf 3391797) (lf 9150639008433912496192)) (node (lf 129205167038635) (lf 14161600663) (lf 3187075) (lf 7305577262904345001996))) (node (node (lf 81000833945388945089052676) (lf 12550824091) (lf 66528037642313) (lf 9150611967044938924060)) (node (lf 84022336846697872777953286) (lf 127007083520195) (lf 1810621) (lf 9150503894947532996662)) (node (lf 12013887651) (lf 8707854109071898132676) (lf 3293511) (lf 9150639012831959007304)) (node (lf 8707709976289488486564) (lf 120960977617050) (lf 9150287705672744402968) (lf 6494019607249497178132)))) (node (node (node (node (lf 1597573) (lf 7674737355146901635140) (lf 1597573) (lf 1597573)) (lf 12282405043) (lf 15504023779) (lf 7527136356769936703512)) (node (lf 3288473609) (lf 1581245) (lf 15906676909) (lf 7527091336166825705524)) (node (lf 50031738724379) (lf 48933166948361) (lf 3211535) (lf 900822187572265018)) (node (lf 10846928735012479320070) (lf 12396716465226540187664) (lf 3277151) (lf 9150639028225121796196))) (node (node (lf 11074117765) (lf 1098981675319574692) (lf 9003074085041039229124) (lf 9150620972045170425880)) (node (lf 10134659219) (lf 55530505183301) (lf 811091) (lf 900818889037381684)) (node (lf 10537361557) (lf 1044949476249747592) (lf 3162407) (lf 8634031095177303195712)) (node (lf 127555161342116) (lf 14698569923) (lf 3408241) (lf 8560172030501967134728))) (node (node (lf 9740205143286557491204) (lf 66524816023607) (lf 15503777959) (lf 9150449837458353291292)) (node (lf 99516339626131) (lf 7822338331541218279556) (lf 8121147497) (lf 1116991671688364084)) (node (lf 105563586494608) (lf 1679437) (lf 3522869) (lf 8486457146985404858440)) (node (lf 128655344107691) (lf 1622166) (lf 819738704125280280) (lf 666609716973174796))) (node (node (lf 918820095555379332) (lf 12685107381) (lf 15638257865) (lf 1116978477548830748)) (node (lf 10256632915856606773254) (lf 15503843527) (lf 925761) (lf 9150566945342316298294)) (node (lf 55528894341157) (lf 1695823) (lf 3391821) (lf 9150621000632472748108)) (node (lf 3288719403) (lf 1810651) (lf 7084360455804573614104) (lf 7453277320681902964756))))) (node (node (node (node (node (lf 286725) (lf 8560172037099036901396) (lf 286725) (lf 286725)) (lf 62125695672337) (lf 1810637) (lf 9150395792063801491480)) (node (lf 385035) (lf 12953559197) (lf 199018786078794) (lf 9150404810258172526636)) (node (lf 48929945346069) (lf 57729259987013) (lf 3318163) (lf 1053942375879884854)) (node (lf 12148121765) (lf 6375989323) (lf 3375445) (lf 1035944470044786772))) (node (node (node (lf 873787397950718084) (lf 1044942872669569092) (lf 873787397950718084) (lf 873787397950718084)) (lf 12282388643) (lf 15504007363) (lf 9150485864056349065240)) (node (lf 11879456909) (lf 5033746499) (lf 1925327) (lf 9150404814656219037748)) (node (lf 120409073885339) (lf 114912455614661) (lf 3162391) (lf 9150539925943575281722)) (node (lf 11879637157) (lf 14027399313) (lf 3391845) (lf 1117021358502314090))) (node (node (lf 73735) (lf 1499191) (lf 1892455) (lf 8412526031313100505116)) (node (lf 12013723795) (lf 125907840311491) (lf 1859763) (lf 954862084565925940)) (node (lf 2080595991) (lf 58829979623499) (lf 3162411) (lf 9150566950839874437184)) (node (lf 1400875) (lf 1531270608053633044) (lf 3473779) (lf 5682263784414951669772))) (node (node (lf 7379382255801213173892) (lf 66524816023577) (lf 57731273498697) (lf 9150503880653881835548)) (node (lf 117110136283269) (lf 1630279) (lf 13872496543862660726840) (lf 8486367065097252634678)) (node (lf 11208532131) (lf 1495239061920104516) (lf 3522875) (lf 8486529204579442917448)) (node (lf 24741897609229) (lf 66526426767385) (lf 1116998268757737479) (lf 8560054939110678544396)))) (node (node (node (node (lf 548875) (lf 8560172038198548529174) (lf 548875) (lf 548875)) (lf 11879686289) (lf 192420910940238) (lf 819738702581776408)) (node (lf 647215) (lf 7084401006900703232156) (lf 15772442795) (lf 954857686519414828)) (node (lf 48932092846089) (lf 44535120453641) (lf 3211529) (lf 864793390553235514)) (node (lf 15369412773) (lf 1712335) (lf 3490133) (lf 1026940569324912730))) (node (node (lf 4630618117) (lf 6863008549520194945170) (lf 57731139018789) (lf 9150539907251877609496)) (node (lf 14026940553) (lf 14161584323) (lf 7584161841) (lf 7527136372163099492404)) (node (lf 119859250954395) (lf 128106595147913) (lf 3326231) (lf 9150620990736868098106)) (node (lf 15637815463) (lf 1745107) (lf 3539301) (lf 1103496267847827476))) (node (node (lf 1122439) (lf 12282388631) (lf 128108608643271) (lf 7084369465202851627036)) (node (lf 7748434236364146507923) (lf 125908377215173) (lf 2007269) (lf 8486529193584326639668)) (node (lf 12953297041) (lf 129207314784459) (lf 3244337) (lf 1035933474928508992)) (node (lf 90068884532267569981440010) (lf 1098995421161226388) (lf 3424633) (lf 6493920523659648335884))) (node (node (lf 614411) (lf 1414162721943142426) (lf 66528037642341) (lf 981870488190664732)) (node (lf 7822230218758660702340) (lf 12027736546106405347334) (lf 2007229) (lf 900819988549009462)) (node (lf 11476983971) (lf 114912724082885) (lf 3211591) (lf 1035937872975020104)) (node (lf 97318390292645) (lf 1558295504352788506) (lf 7084252369413516525592) (lf 7674539170375017906196)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1044942872669356088) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 3691421747) (lf 6913040483) (lf 837753101091291160)) (node (lf 13825605766) (lf 1532087) (lf 15906726093) (lf 1116987273641852972)) (node (lf 10268876937) (lf 48933703852101) (lf 3326217) (lf 8412616119798322495546)) (node (lf 125905692565637) (lf 1712209) (lf 3473755) (lf 1035953266137808996))) (node (node (lf 11074084997) (lf 1387137825643986964) (lf 1603338648727093284) (lf 1026904285441196056)) (node (lf 1204243) (lf 15235375299) (lf 974947) (lf 864790092018352180)) (node (lf 156132597514260) (lf 128107132035209) (lf 3440925) (lf 9150485886046581620800)) (node (lf 15637717129) (lf 1794259) (lf 3457387) (lf 1044909887320424456))) (node (node (lf 9739988966106397196292) (lf 31339772813337) (lf 15504007367) (lf 9150422815860589019164)) (node (lf 46732801155093) (lf 125907840311429) (lf 8121147447) (lf 9150620987438333214772)) (node (lf 1253521) (lf 1053962173398221003) (lf 3424565) (lf 1116998268758130752)) (node (lf 129205167022243) (lf 1720518) (lf 3219847) (lf 7453151215494289850380))) (node (node (lf 95117487743109) (lf 12550758555) (lf 13282160193960349040712) (lf 1035913683719208988)) (node (lf 10256524826167014998022) (lf 13893181639) (lf 134156258083004) (lf 954863184077553718)) (node (lf 15235113123) (lf 8707854109071898132620) (lf 3342663) (lf 1117002666804641864)) (node (lf 8707709976289488486540) (lf 120960977551514) (lf 9150359763266782461976) (lf 7453250299084138692628)))) (node (node (node (node (lf 1204359) (lf 8560181070686570725444) (lf 1204359) (lf 1204359)) (lf 12550840499) (lf 15772459235) (lf 8412580072309605793816)) (node (lf 5435957257) (lf 1581233) (lf 15906480301) (lf 7822239241346715402292)) (node (lf 50031738740763) (lf 57729259970569) (lf 3244303) (lf 9150485882748046737466)) (node (lf 10847144907794593103878) (lf 14027448525) (lf 3318163) (lf 1117018059967430756))) (node (node (lf 13221601413) (lf 1098981675319574676) (lf 9003074085041039229092) (lf 9150638986443679940632)) (node (lf 10403094675) (lf 55531042054213) (lf 679987) (lf 9150485879449511854132)) (node (lf 12684861589) (lf 1044949476249731208) (lf 3227943) (lf 954868681635692608)) (node (lf 1044931881714614408) (lf 14698569875) (lf 3457393) (lf 7674737322161552801800))) (node (node (lf 9740205143287027277830) (lf 66524279136281) (lf 1044962122311188646) (lf 8486403079600620503068)) (node (lf 117110136283283) (lf 8412634141899923931268) (lf 8121032793) (lf 837769593765707830)) (node (lf 1335331) (lf 44535388921925) (lf 3359035) (lf 954873079682203720)) (node (lf 1053944578930204834) (lf 14094483606) (lf 900803497418096664) (lf 8559955859918876213260))) (node (node (lf 918828891648401540) (lf 12685107373) (lf 16712016101) (lf 6715425585324827770924)) (node (lf 12282175639) (lf 8486430125394151096454) (lf 3187075) (lf 1026920778115612726)) (node (lf 10773348923200854310916) (lf 5436465227) (lf 3457357) (lf 1053954470507790412)) (node (lf 3288719399) (lf 14832853205) (lf 7379508360984463310872) (lf 8560081965106489327636))))) (node (node (node (node (node (lf 548869) (lf 7674755343157132083220) (lf 548869) (lf 548869)) (lf 11215908654132681342992) (lf 1810589) (lf 7084369463003828371480)) (node (lf 385031) (lf 12685058221) (lf 199018786078762) (lf 864785693971841068)) (node (lf 31337759301641) (lf 40136939708425) (lf 3326211) (lf 9150639002936354357302)) (node (lf 11611185285) (lf 6375989319) (lf 3391829) (lf 9150621005030519259220))) (node (node (node (lf 1089541) (lf 8560226107782356140102) (lf 1089541) (lf 1089541)) (lf 12282388627) (lf 15504007331) (lf 9150503878454858579992)) (node (lf 14026940557) (lf 5570617411) (lf 1892559) (lf 837768494254080052)) (node (lf 120409073868947) (lf 128106595147973) (lf 3227927) (lf 1026922977138868282)) (node (lf 11208532105) (lf 941365585509941392) (lf 3424613) (lf 1103463281961631756))) (node (node (lf 188423) (lf 31339772796967) (lf 57731273252903) (lf 810733702350274588)) (node (lf 14161207443) (lf 125908377182403) (lf 1728691) (lf 9150539922645040398388)) (node (lf 6375596059) (lf 99740291179273090748661770) (lf 3440941) (lf 8486529200181396406336)) (node (lf 58827831877675) (lf 1531272257522401300) (lf 3506547) (lf 6051198665889813790732))) (node (node (lf 106507) (lf 1531963) (lf 66528037642343) (lf 8412670146501176623132)) (node (lf 6641530511650192507012) (lf 12027628456416746422278) (lf 2040052) (lf 864791191529979958)) (node (lf 11476967587) (lf 1495239061920104460) (lf 3350935) (lf 8634103157169387765832)) (node (lf 26941055082509) (lf 1794139) (lf 1117019160485757030) (lf 76971719983116)))) (node (node (node (node (lf 286739) (lf 8560172040397571784730) (lf 286739) (lf 286739)) (lf 12953460881) (lf 1576312102422429726) (lf 9150404799263056248856)) (node (lf 81605370723245044590002182) (lf 12953542839) (lf 15772246187) (lf 1026915280557473836)) (node (lf 10268893333) (lf 57730333745223) (lf 3227913) (lf 9150449853951027707962)) (node (lf 15369281669) (lf 13893198023) (lf 3539285) (lf 1035947768579670106))) (node (node (lf 4630814725) (lf 1482805) (lf 1603338648727339076) (lf 981868289167409176)) (node (lf 1450129) (lf 15235326147) (lf 62129454063665) (lf 7822284277342989189172)) (node (lf 119859250946194) (lf 128107132035269) (lf 3195163) (lf 9150639005135377612858)) (node (lf 15637733513) (lf 14698586323) (lf 3211625) (lf 5460866824533992112136))) (node (node (lf 1237127) (lf 12282290327) (lf 15638257863) (lf 7822239228152575868956)) (node (lf 1220629) (lf 117111478853765) (lf 2007253) (lf 1026919678603984948)) (node (lf 1286289) (lf 129207314768067) (lf 3309873) (lf 9150620994035402981440)) (node (lf 102815948431523) (lf 9003002017000365523092) (lf 3449251) (lf 666609714423037964))) (node (node (lf 42334217674757) (lf 12685107371) (lf 62129454227529) (lf 8486529180390187106332)) (node (lf 7822230220957683957892) (lf 12027736546106338197510) (lf 1941725) (lf 9150485880549023481910)) (node (lf 12013854883) (lf 112713566560397) (lf 3227975) (lf 9150620998433449492552)) (node (lf 103915728511147) (lf 121510733373595) (lf 8412417942723020161048) (lf 7453223277486374420500)))) (node (node (node (node (lf 1204357) (lf 1044943972181000248) (lf 1204357) (lf 1204357)) (lf 3959857203) (lf 7181475939) (lf 9150422813661565763608)) (node (lf 1187857) (lf 12886425782) (lf 15906726061) (lf 7084369478396991160372)) (node (lf 84122707067016) (lf 57729796874309) (lf 3195149) (lf 8486403096093294919738)) (node (lf 125906229436549) (lf 62127843418185) (lf 3490139) (lf 9150621013826612281444))) (node (node (lf 13221568645) (lf 1387139475112755220) (lf 128108474425509) (lf 9150611964845915668504)) (node (lf 1543675923) (lf 1613893) (lf 974931) (lf 9150449850652492824628)) (node (lf 1279038238836817932) (lf 1044949476249747652) (lf 3490077) (lf 918839884616663104)) (node (lf 15637815433) (lf 1728707) (lf 3539307) (lf 7305793433487435923464))) (node (node (lf 79791760533807327459983364) (lf 66524279136309) (lf 15504007335) (lf 8633941003393546321948)) (node (lf 46732801187861) (lf 125908377182341) (lf 7986798647) (lf 1053941276368257076)) (node (lf 1581209) (lf 1053962173263995074) (lf 3473717) (lf 918844282663174216)) (node (lf 102266125508770) (lf 1720470) (lf 3416479) (lf 7674512144379207122956))) (node (node (lf 112711552868493) (lf 846779546229620890) (lf 128108608659657) (lf 9150620974244193681436)) (node (lf 10256632912558071889926) (lf 15503794375) (lf 991345) (lf 9150539923744552026166)) (node (lf 8338730055520019054755) (lf 8707854107422429315212) (lf 3162443) (lf 954875278705459276)) (node (lf 8707709974640019669132) (lf 990912328639266970) (lf 6715425574329711493144) (lf 7674611227969055965204)))) (node (node (node (node (lf 1335443) (lf 7674755369545411149892) (lf 1335443) (lf 1335443)) (lf 12148170915) (lf 15369789635) (lf 864774698855563288)) (node (lf 5436219409) (lf 1597507) (lf 1067481769849749676) (lf 8412535051706494795828)) (node (lf 50031738707987) (lf 48933703852041) (lf 3260687) (lf 918836586081779770)) (node (lf 15503515811) (lf 14027448521) (lf 3342687) (lf 1053968764158951526))) (node (node (lf 11074183301) (lf 1098977826827436180) (lf 9003056068993060733092) (lf 1116976278525575192)) (node (lf 12013707411) (lf 55531042086981) (lf 1666396739890462770) (lf 918833287546896436)) (node (lf 12684861581) (lf 1663051) (lf 3260711) (lf 9150539929242110165056)) (node (lf 127554490237064) (lf 1744981) (lf 3482023) (lf 8560181037701221892104))) (node (node (lf 13490004101) (lf 35737953542169) (lf 1908841) (lf 900805694897848348)) (node (lf 99516339658901) (lf 8412670170696942895236) (lf 8121032761) (lf 9150422830154240180278)) (node (lf 2617548835) (lf 44535388921869) (lf 3440955) (lf 9150539933640156676168)) (node (lf 128655344099490) (lf 66526426865737) (lf 1116976279532273688) (lf 675616915825278988))) (node (node (lf 918828892453732493) (lf 12685107357) (lf 15638241481) (lf 810742498443296812)) (node (lf 12282159251) (lf 1646665) (lf 3195139) (lf 9150611981338590085174)) (node (lf 12148056227) (lf 5436465223) (lf 3490125) (lf 1117004865827897420)) (node (lf 3154468903) (lf 14832853197) (lf 7527082313574408159256) (lf 81369766494228))))))
set_option maxRecDepth 524288 in
private def p15757 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xdfc186852f01f5239622d81a28a33011c28c48e380860092470c4250991072e0fd816103c2072a2bdc38f0af5237e13a829691bb09d40eb48db882a10c246cc40309e9235e20183c891ab0ed41f940f1817a04a2075c0f1002e03aa164c3af0591234e1d783c88af70ac417e447d88fa132a171c42f0af616ca16cc2d900360b8a468c55b0461233e2628440919b15f41b448cb87fa0ebc1e548c9869a226a2d2c5870b4a10bc25d83c0918f0ebc1e743cd875a0f32462c281031a090a461c4c3087a10ec02182ad05b523061d683ca917f086c11f48bd85a6110245dc5890abd22e6031833c916f03f41eb48b5884200922d3c4210b4d22ce13e84f4829f053c04a48b18aba14ca457c41d087922b610b826c91570e4425448a987560fb2005c0490ae6221c437888900160672453c03d00f52296152831305d30ba4297c52f00b1228e018807a9143030c2b6489f876a0fc244ec0c30251226e1da83fb07e104ee05e813b025121b6249886c913304a409680cb07e1115622a84c8912f15d41734895851208ea449c0530129220e10d823a90f30c9c17e4875892a12422ecc41d0875175e02780948bab0eb416445d3809e222a05cc2490171173e10b826880cf0d8c0334323848a0a5a0e6c32300b9058e0b188770a8a066c0e6824504ce0a5a2e4c40909e9171e1c982a905f9171628385508b87125c0f945bf817604022dcc2610c050a661c980948283099c14c8296827f04fc0a084f4855f0abc15684c88b6b0eac15c83c08b4f107c012452180921482281c06d0a0513f602584fc8b3b02742ce4347870a220a02cc04500b10156022805480b7011402d4057808a015a0cdc0490335072e03581ca824301a409042eb80960baa174c04b05d10bbe036834685cf012c17342ed80960bba07dc04b05d903e602380fa81eb011c07a40f7808e03da079c04701f101ce02380f280cf019c03941cd80d607322d0c5cf0b8515ee2e785a68aef175c2bd45018b9214022a0c5d30a8115a62e985768acb15a42b2455b8ad2156a2a5c5690a95165e2d085968b1b16842c6457f8b4215fa29bc5a10a6d16c62df85b48afb16fc2be45a98b7e16a2283c5d90a0d167e2ec85b08acf159c2cf45838ace160a2cdc5b90b3514e62ea8538897f171c25f45c18b8a12fa283c5c1097d005628380148a03140400a451d8092147205cc0b9008e21e221ec4cd087908fe268823e84831344120482f80a220ba0d1c05103450f2e26783ca85fb014c17e4101809e0402032c04d00c910ee266843a88871334221443f899a10fa220c4cd08810f4626783d0879b133c1e643c9899e0f221e7c4cf079d08f6268823c84871344121423b89a208ea0b5c4d102d520a60288828821f013c08788749103125427a45498b7e1522436c41d092115be24c84f48adb013c08981008a3f026c083800e833b01240ce408f8a3e023a297c56b0a15149e297856c8a3b07fc4364519811e149c07a4007811e146428e85d30b92142c2b7800705cd21ce02880948b3b0c641cc4007800e0162281c09b0706140a2a6c37d008a0a9418682e88a47148c04745038626011428145418a32023a290c5210339146e022851a8a57143c2a6405d808a017228dc02900a9003e022851b0b3a15040cd800f000a21ca28dc0450a2614ac44044ff802a023c28d84fe8aeb159c2ba41c980d607222e6c5cf0b99161e2eb85869123085c119488f842e09aa446c2170461222e1c680948a0b0284282487b8236085c43d45458ba6151229ec5c90a79143e2e4850e910b011c047852701f521ee118817104d515762ec855c822b00cc08a45178baa145a438c4bf10e2168a29dc04911091416018807889fb14ec2a084fd0a0a142c2b9887a911314740474503811e146428e84fd0a06142c2b7887b90f60162443c5c90add22160b1819c91070a94177488180aa000c079487f8712025243ec87d011d149e29385c90a3921f628f852901e5153e282854e90f7001c17445258ba614922dec055011e16f42854879828a03ca43bc5d30a7514be2ea852e8ad7174c2b5451b8baa146a43ac0bb020121ce07980550a4a174c28548718bb21702437c5050a8114862a0808f0a0a1482436c163033521ae061812e8b7b174c28c45098a1216f2430c18d10990b2626782c908120f220b8c8610ab905be0b78171099121a607e825090cf046c09a48658b96154e2eb855290c7134410d823c82d305a401248618bb2154242fc3ab0785170e2e184be8b13173c2c4485d8b2e16842b145858b0a16462ec859090b7046c13648598466215e29a85558b9e1552214c01f004210a242ac17503b1214e14284f490a3005c01082da909f09dc0b381d883e3059c0f881d690830ac4420484d89a20a0411d484b90961184236877a90971dfc231877890930a0c27a4115809a02a408a8064908f15c4294c5b90a5105ae13d821d047505a60b4816b0991211626183d68b33174c2cc44e9817603a2265c4cb09d1139e26584e6908702bc1084841871e0d4241fc4d1031a110a41dc2ab107520f61c58053064a0aa417e483b86da0e241a84183876e0ee426384c10476065c0c180249073102c27a45a58bae169241bc4c1093a20d620284f49067131c0d0825090630d141f6482f88b620a2416c39f074a0252415c3b107660092414c16d0345) (q (ReplayFast.packedGroup 6 0x23ae47587528f2713ec36d469f8f261d122cac5951061182e305869f04ba18024cdc17b133623ba4efc4c9128b10944a249dd82fe062c01242f383421094179845c93b70bdc19b48e1876e23824ecc9030789275e0a6809492ff25fc4a7490781aa0f84483440f92fe23ba047c08f0b36103a4eac3ab122b11bc15e83e1122923fe47f89ac93a70bd41ed49d180a60a624e7c2f5095127361e2897f124d272e4bf8434939308541d58906938f063421f4143876e1322051c0a3007a050a4e2c2d1087d270e235874c93830bdc19d49bf883610fa4dec2f708b926ee2be858a8147050c051807c93730eac41849b78032008c16d41bd806e06f24dac18f08851b8e13086e2936710840c084408d5f11fc21d45fd821e0f5a2fdc5fd0d7a189412f87348bef181c2fb85fb04b6181234ec6c70d5e096c34e460786f226cc30346b98832121a115c4730d7108a6114822b004926ce130825304be183a303c6e904aa18821bcc25704c60984303437786f20dda4bdc49912f509fe266849904fd1e6615583568ecf1e6423684730ecd1e663cc84710ee126c6038885891a70ff446949af884e13224d6c1d904ed182e12b82630c15216610a80d104aa216409b49ab8842060421e4915924e24542d549a984be17d22d2c2bf0b49241648283c69327035c4cc88ee92e3264c2d545c5842a17144b849a7842a135c28348b5888610f416a88b4934b085411849a3876a0f522bfc2f707a90da61b4857f0865268601d8080933f01c41b4499d807601ea4cdc911046926662d585ad0ab616344ca823487130e242094997831207ca4cac4bd0789264e2c683c693230ef409383f292df035c4b742b185620e3c1a9498f866e00dc19d49878506261a1bcc35907120de24b0c02501ce25824c6c46d08de1dca4c5c2570df9262627c8750930f082c0fc4985876e00924c1c0fd07b50ad615a835882e305c42e74981878a25fe2c685aa92fb130c1ea497b859624624bcc0c3025525de2e585530b0e08cc25e83c292eb0624221496989ae25a22c2c3b909910f061d588a90b0a0f024b9c3b901fe0f724b8c253121925be2ad890c92db0b540cac195088125ae33d80d70f1525a62d085b2927324e41e3496782da077a4b2c1df003e04a24a4c46111a123f61c888fc88230e04208452f813a14ba28fc1fd0a3d23ce1ca894891bf125c46f430586260c12090c1470241026623188f280cf0264033434780960d1a4b1c46111b52156246885492c30aac1e7495f87e6131c13b495d89de104a4adc17b03d52566262845c92af1074249843c92ab026c1744953814e01fa27ec391091e12a2174c2e909f9254601f80ee8bf3099413085f8929f0afc477494d88060f2a4a5c46f08d211cc3cb4949861a0c7230cc27703da213a2fec5fd0d56098c30c45fd84c209942fe48f18f0e0afc3bd48a388c211bc236876e8ecb1dac47887648223028445140bb806602ec08880e8928f0ebc1f94945884e00924a1c44f0bd923f624788fc928302b419a8064919f0a1c467493f82ca068a46fc1d303e520ee01e8078866700dc199806484df0eac1e041f184de07c240ec24511bd206e1b6883b11960b6a18ec81b06320c74413481b90360c8440e493d8876130c1e7430586160c1249dc15f033524e62c7855b046d159e29685670821150604d81fd0a821464285800300a91ee648884348a7707fc29d4305860a1ee249bc41b087924d624e884885d3004c00282e89267105421749318b1a24be06a83c691a3234446d491792062242467c49b0326233c11d44fd89fa067244fc2a106060b9a41ec031014201922f6c39305f917a62f985ed04c217a21b7c36f10730aac1a8427f84fe20e2090c3e9024120b61ff8349113d1b0e209862991d220b22f1c74d09421d422f0c8c1122e104c087824d075a133c1ea83c908aa20f22cac5b10b2912e626984d5097212d427b84f90c5216dc2b285e10bc60a4c14886f90dba0fec46a8667823209aa2f1c7430dce0fec46a8295023209ac38645e18bc2178c3a686e7094e0a54386826b0236053c32c46298c52178614987010bc2129c322c159012918a631485e30e9a1b9c25384a1052a02543a8870d090a121c1a2833f038e1cdc3438405074601dc24e83748c531914149874d0e86128444d86290ea1191638086f90942226c3828629867e12122f7c6450c5217bc06a86668c53034406b86288c8b180432280d30d8524b613c84f492570eb42644929857a249e20b842e896f12dc25c8906924b0af42d24919883624622bfc57f0b550b8e20b82e30909248e11080dd0481248620c8484923f0b0c1688024923b00f4040491b882e10c4468c8d10b59246623b843a922f0eb41eb44bf897e24562c683c09023071c408491388160dd219cc2f7067124462d48556921f08540688232921b085411948c188062302485c417086124261a2848489130d1424449078786241611989038ab6163a480c5b10ac122961c188a482e705cc0ba84c891ff13240ba827690f30aa443c48fd86a60d641ff88d491f709d409448f9815e025247bc1ed11eb059c0eb4035806a0192479c47108da1db2478c46708d6118c3b448e9809e23a2477c41708650d7e1af835d0fa123b627c88eb89f61e923c9c4fb0f2504263ec81090f8523a602983da91cf02c405187d68a5f) (ReplayFast.packedGroup 6 0x6de08487ae8137026c0dac0150f5d06be08387ce83570e344394113834a1f1a04fc37f00520c840d885150b060274255839a802306bc0d681a908a21ebc3e787cd0f8e00a408987d3061a06c42858545013e1f34254848303961f2c414824502fa1f3400887d8822700a42288395072621e408987d109060c640d8850b0a8a15a40e587cb09fa1f541ae837d05460bba089c393095102a644587d6805f175c3e14015802a1f7405487d7035600bc3e940a9871a072200ac02f0fa61f643e78207036e06d43e487c702be00543e681fd1276150c2ba830f015214fc44f87c30fa2044c1994207815201340d787dd005e02543e9838d053d0726054804d012900be02680a9053100563e3824501521f2402487cf04921f0c450856d022606ec3e28017016a0194199832d128201a417f87d10fa61f5c017837f0542225c00a417d849e1f0a0b0ca7f02c205e422d87d308a21f742228097012600a41898059114a142c28685130faa151405785390a9e1f340fd81e1039605f410484830a4e12bc15587d706da0d4a0a0c1fb03c2081c0a081c8951305240a387c30f8a228404f87ae81e715ac2928a89048a093c3e187cf020e03ca544c82f10521f4c222845101f62a1e18987dc950b09243e748e3855e238a541c0510f4e146c02a87c7004e05940158025055e1f4204fc3090f9a027c01480591037142c2b5857187220cc651487d48023042c0088a830ae10a7e0d587d6802314fc3e4810b053e1ebc04d83110a36142c29280f701e6004404582e6853f0a7c0d781ab0fb90a7e3eb829f061f0e1c3ed429f913e1f4401b8331035e1f741878a2905ce1f5414f881a8a7f042c0fe8249127614fc541c52901e6166e0a487da8823120c0e587ca8363027402c41ab815201340d582a50faa0e4404a41ab86120dfc17388870b0215cc43785710b360c241bf87db15021f340d887c703561f24223815f033a02242084a81813e12bc1cd4a7f81521eba184c3090fb129f63d7894386221f62196c065065a06ea403c32712851ab611d8863007e03a21b1c3630d5a098c12f87388d5b1ab413286c08c3724fc0e145ff8e7e196c06b86b686c7189c2ff82610c350d761ae880706c21f5a1aec36306ba1f52077c04101dd29ee064812890070ae440147bb93ba08fa180c30d06021eea53cc07101ae04e21e1c3ab01a60f0a18ec45f06260c7253bc4c5087d149e3e3842d0fa10d1e1a38527024129d61da83f8916b126445a4a73893210ea1a4c34907e1065624d82d70329237e0e9827d11be01ee0fb80a500f529c627b86b494df13dc30f46b184ca1ac2536c89d07ad29ae12986ee8d9b262436684670d9d295e52b84eb14d121c6438842e94d328442094a6789ee180a453c4f70e791b8e3ae84f70ebd0dc61b888a68d3b1b8c34e86f704a61cfa532c63314c7119c31a4a618c0a05ec31b4a5f8cd603543244a5d8f1611843c347a38e9e13ec3d14a5b8f062966231878494af1304027805307b1295610b8a53838e09b2528c0bf0049293e01c8080949b126c0c989369497062424d843c814302840124207840e146a337c46d0cdd292626783fd09e901f61fd8407025500c6018807c948f230420180410791291624c84428d5f124c3574a43834206ea520c0b1082528fe13a88988a5705cc0eb42078a56081a51ec0710be928ee09482dd802e0b72135c21904d5148612b860285bb008416e400d801a004c2904a2f883628ba41ec83d037128e61fd83f287130e241f84a3781ae24320ccc043033128d603189c09467063420d823b09e210f2212c42505f21172518c4c707ad28be23c843c869f0d3c1f84a2d808628124aac1fd12a928ae381874f04a61b5228ec2490a3902de0a480b694530e0c15282e685370a6c27a4a27829203e2457c49308fe22ba512c49708fe10740c4843c928f0ff44a348578136016202bc51100ad208e42b8134860f0c1c4114507842e141a28fc2490a3d037e14480de85e711ec179496d893a25b245ec4991179237e13e88de94470fec46a4a0984f628222f0c4030bc121f6023887c82c707fc0b14a21863200ac02b4a1f8a7e144402a800503392876019806494370a1c0c2823a943310ec4d5891e942f035c4484a1580820b6a509c22104792846058888a941f219c42b8890941b03fc1eb4607834203fc12840a193f2161203ec0a100f9096612c86070bed1b8e371869c8ba30eac1e240ed808203b20f4c1c703d1019e2ad85d109c900b601680669417059c0ee4a09843a08f2503c0c3020128161558024816f02dc07a42b385660d42501c04f018e2612500c9f9099127fe21e84c5047527f606d802493f7087c110802493f3089411380248a8301242a049f78772089c264495f81fa22dc1ed83b705f9037e06f8242817f02fc06084c88803125c27a427f818a0f62092c28b03a609fc092840112bd09fe13f841d092e074c248839106a20aac0c4844093eb101c27a46e38dc6136412b869c87470e8c1ce89f391d202524f8c4fb0c7d1ee63dc82309313118c23686d28daf13dc4c4469789ee1b5a2fbc4d90bee099412e869693df097c3a749ed8d2605ec36a49eb8eaa097c31f42598c0e17dc35b82590d49119623287a293d3172c27249e793ba08ea343c4f909ee1a1a4f2c4f713c713e439e49e1852223aa207c40f04dd))) (q (q (ReplayFast.packedGroup 6 0x12c172800500a2166c017405180221f24035837f002a1ebc186804b03fa026c003c045000d004600881ab0fad0046028804b002a1ebc00887dd0642025408b83930fa6044c1c881a30fb61f5412280f702fa03e451480030aea145407a41178fba045c22d87d2822f11141bd80150f5e0c8402583910faa153444385811501012e3e689d1009502ce00a8a7c813f250c174404b8fa6027c02587dd036602cc3e340f5861a06c2059c0150f5e00a4023852f0fad027e02587dd002a1ebc04f87c903661f1c01480b313a21f4c14e804704221f5c18681b10a1615ac2b884450f4e12a4241849702c613d40f787ca81670a7400a87af00961f740d987c7005202cc02387d707261f4c186881b036102ce05988930fa502ce05987d709e613bc00a87af00961f740d987c70052111418681b10422142c0fb856b09fa0cc2059c04b008d027e0d6804b802a1ebc02587c900a206943e380f50fa6007404f404b8096111c029c9d10fa5012e025805308be132c2f387cf09c61f62029c04b00a60144027845f12b209440258051002a1ebc3e4804f0f861f3c0838249022e176a04fc09f0fad027618982e8809700543d7801d0fae025404e839307221f4c3ea854d0ae621bc45280290f8e06943e4853b0f96129447b81f104ea09c430c40058fa61f240fe804b013a0dec1c887d50fb601b41528309024200340a487c3002a1ebc51485730aea21bc28a805d000a040c059411384020e443ea87db06120a94036804b013a0dec0b2816d0f8e1f2c0fd81130243222444382e682272a2407bc14902f903d61c98206819705740a087ca818b1f3c086805c81871f1c04987cd095213f420840b583fa026c006850f0a7a01740a38103021202ce122810081530aa454088070fb9021628a857b03961f6a02cc41d0881015e27e87d480931f2c47d87c4808f011c3e6809b0fba0e343e7805705fe0cd4194832f0f5e1f4c3ec87d1021a0174285856b016221cc3e48a110092022c44f405780ae0e544734057871a02543ec804d009e014c3d7811702121f4c18885dc8093013402787af0a3e1f0a023c7cf0fb2139c00e804d009e1ebc08b810909c2177a00ec0b31115003602b87d3061e1f6c00687cd00921f0c0a4801d0f8a021405a8113008e14644428103048a0a7405782970246056a023c01d0f8a008400f8046801b06d404d801d0f8a008400f800d008f01ac03687cb0faa0e4424781df024e0d62006c0490f8602140a480b502121462005c00b001a0bb200ec059003a044c47c80490f86051403480570fa6011c042837b07220e3429187d50fae15d4152830905cd016602487c301521f2454280570fa6007402c87cd0136030a054c01d015201a402487c3028a021406280cb016a007c0d182451109032e02b87d3003a0dfc50887d6818b031406587d6818b044c22280490f86051403480570fa6011c042837f0a4615d422881ed0fb9030e02487c300d2051405a8085110901661bd837f02bd015e02b805908b61f2202cc0490f862a1402c405b87021f6a02bc02101860bf402b87d706561ebc19287d10056012408482ff0f8602d43ed814901ea14a4288805a80af1f6c04e80490f8605241c081b50042030c17e82ff00921f0c04280b5018a03d428c85290002015a062c0490211030e02487c3010a02d41bd838f07161f6c3ea87d7029201b404e80c50a31016602487c3010a02d402c837b071e0e2c3ed87d50fae0524036809d110901660da80c30f9a026c010805905fa111402480850fb2042407b85290a22287c3e48453039a1f7202cc04905fe04842948511002a1ebc06187cd0212026c02e4005800a01620a3c857000b00140cd4121802a1ebc07bc0490f8602d408480f6818b00540db40c3803a23e2047c59b0f85021e084805c809300740ff8095012e021c3e4804901861f1403480c7018a021401087a709921f6c0a381210faa0e140474121891604820ffc0870f92044c1bd804901861f14034808507221f6c3ea8147011f0fa4047412186b20d4c1ff83f282270074054c097013a02a2043c24f010d032e00e8a10810f1e9c06380c5003e032c0d14085803e1e9c04281210346021c3e180c5018e032a043c089016a021c00a87af035e03d2043c01d010e007c04281210346128c04a84510fba111408987d3011a14b42ba88e703db0c2c07d41618f8e01740d48a8682bf239c04a411382260486042824f07720f5a089c085003e239207cc15f01f1021e04280b5003e021c1c6839307221f5c3e987db0faa044c0d18245061204843e18a2702bf211c5144121803e0214089824f0345044e2538087810a007400f8095010e077c3e581fb0f9a12a40b08112810f00740428021002e1e9c11480870952032e22b84c8810f00841338085016a007c1de80cb06b21f143ea8087088a116c3e983470fb5021e14a81a2810b00743e481fd0f9a23e43e483910faa0e4c3e982a50fb607fc3e581fd0f9a021c04280b5003e12940ec81df03da099c13a87c70f8a057c09085310a0200a40da420985321f620e5c2ff0702160c54087dd064e1f4417f809d0532288428a85830412072a14cc10d0f9d08261c0809d1442142c28a85990b0616741ad884107ce1032103c0af10e506b60d687dc839702741ca87d506ba0df41cc41c9863e1f6204ec09d0369) (ReplayFast.packedGroup 6 0x9ce27b875c84e3209441083e9101d09a63b584f70ed100ee040891d00760162125c17b129109261ff834d001228fc1fa41ad91d206b41a78024848f0fec261848b07e109164748a68844b23a44f3420984ea04b2103c8e901c627f2100c193093627fa0b4c3e301a605a20ffc4cd092613d20fec3fd118d07ee4ca823283ef0b2c07041f1882a1184217400f8b4616b42ae854b0ab6003a07cc0f90f820c1c41341ef8a56124207cc8f301f21efa0f6c49905a6102449e41df8ece1e6c4c687a4839b13ac20941cb80e200020e4c2df05b6126449b41b78d7a13dc35d41b589ee1db20d9c1b30e6613dc39a41b389f213ec3ba41b18e9613ec3ce41af89ee1d220a1c82b079d02860a180a0835b0ef41dd8024835713e427b873681df25440778440820b04143a5863704be1b420d4c27314f5069626785c8809b01340198a50833b00dc170419b876a0f5a0bec0110be2035c301416f8d0a1a0412a85f4820b0414358860082db0a1c0c2824282d30afc4b8802a82cf0dd441d837282c714dc43341358a6e04d2033c0671121058632c86b501a2187a066c0ff019904ae2fc812b04be185a0afc4f305160a0c0a0828304fa13cc520841302be174c1ed838b052e22dc419895e82bf13cc361414d8c820984329414790a203ba0a2c3ad11ad0506520815a825717e43544129922e217a091c12314be034c06886c6824718b42f980d70c0904861da8a6d1445045e2f481170c92099432141178bd2098c12f865a82270f1c481808a82130ed446a8a7b0991041613082630c3903ee09483f6808b063402240f986160c0207bc479146503d61fd838881e70fec1a440e1883a1aba05bc105016d036e24985d881970eb452340a7814e0dc2062c3790bed030e11289ae817300fc0b440b58806104a059c57f139e0f52058c69709ce1b62023c47f008d02a623f8974813f0f7c2da409d893a22ca04dc4cf11b1026624d82830416265a04bc0d7078d024606b8134811f10c4488808a811b023435a86db04b61a8a046c08d0dce0984384408d84a6095c3aa408b842e08d2044c1a30371021e1a285950909021620a802a80b3124c02c4083856e033c4cd407d842e1ee2039c2cb148901b623188d0803f006400f80e880d7038c06d894480bb071c35c405b8182261202bc40301c20f2c26383b107661eea02ac487120209a2029c0bd0255014624881f707220dba001c00312960144238846b0f2901464a5879d0856252c232404f892e074c13e81f6809701f427a404989721392023ca191356169c48f89b4808b218423f8a76805f10fc22184c509e20902015c2bf085d00a620d84771389009e2788882802b0a1c0c288828027024c14986c313a6101c07e815a8023004406980d50c8d004633480d10d89003e10b817b14aa071c4ad81330469003606b8917078d002e24d844080130d3443a4007814e01e2002c49b031228ba001c7650132228c3ba40018002001405787cd03f61f2c0fe87c9011a022400a87af0006001447380150f5e02bc3e680090fa60c3400387c3012e06bc02e4009800207ec3e581fd0f92023404480070f86001404b80150f5e0034417824b0f9e041c541800381e6142a000c0050002016c473400180160004003808e8003003c3e4800100221f3400387c3000a025c00a87af008a16f40138003005600a443e87d10f8e09140094001800e1f0c0028097002a1ebc00687a700d601b40348083000200243e587d50f8a01540b682750a1623744b3812f0a4a125c1f7807305360c8a007c007002a1ebc084800f008e142c43b8525000e1f0c002800d029a1f3c28e80b90091003e00387c3001e166c0174047800a239c04b80150f5e072402e402f80221f3400387c3002a15043d7400f800e1f0c0028097002a1ebc035806901061f2c3e2881d001d004e0b28005012200543d7800d034611140128a0505521f540d487d30a061f72003c005015e1f6400a87af000e0c7c02387d6800f004c3e987db0fb200543d787cd005e1f240028097016a160402387d707020e640548a8106be1f443ee87d5000e113c042404781620012009c7cd005e1f240fe804b0a1615ac43b80b3009e011c0ce801305d5013e3ec804b0a1615ac0598a290faa1f3401787c903fa00543d7800510ee1514048800d0fae0dfc44f895505ce1f44222844b0892004c153819b01860914516810102ce054c3e787cb048e17042d8892102c5012e00a87af000a025c3ec8311018900be006802f049e0402017c7a701fa00bc3e983d302de2392017c103000a025c00a87af005e142c28d8160805f03f408187db002a1ebc3e68545000a025c01784450c3606a441481a301961f1a017c3870ad6001400a87af01f60c344734011815e0012005c01504121eba002c00500a5001e015831903610016002808b000d001600887c9000a1f5c023804b03fa00543d7809b013d001e003804f00160e0c01787d4801700143eb804b00221f240fe809b0016011e2238046805f001443f87d6800f00143eb804b00221f240fe80150f5e026c0038445008e0c3c04e4007800a1f5c02580110f9207f400a87af0136011c22383130a061f5427e87cb0a7621dc2858086800b0b9402580110f9207f400a87af01360014186837f05d2111401787cb012a013c3e1859b000e01b402b402f8022)) (q (ReplayFast.packedGroup 6 0xa04121804102ae03a20a9c31902a613640d941538632018401384d908be11cc04681df02a60c64239833282a70f7c23980610836009c22f84f90dce0854134817902a60dbc1274269937e0adc48280d5049f052c30f41df8666136404683df083613e43738659042a035c4828153856e0ae45398736822b05f407dc0eb000101ae1fd80fa80c302dc238847300c20f7c3c14061816e11cc238802708be01ac3c18153022a01820a9c6fd049e1b3c10a84f90e92054c31a80d505221c9c1348891120e1e3416d855080d702dc2398471004e136415381df0dfa0b9431a825d00c21a3c035872703b62042172c4f902a61d22153c0b708e611c401382e50c1618d43c186cf0dfa035410a8233120e154427c83ab0aba1d243c68291054e1c9a172c0b708e611c40ab806082a7129c0a940d989a208740b58a0902fe062c06c83110659093e4c586ce83df1cac235871a83930b9c4a6418188d6119c345412f89b213e427b89c3036503b627c870c81870b1453940b989ee0cc2051c86d094a0d42021c0bf01d1009e2f0832f014607bc0218027031a030c115402781460cbc0f780c301460cbc021845f0456009c05c8a4481470cbc266845f083606844fb830f084a0db44df81c9006e06fa021c043065e028c0f780c3802612a2051c3270087178419781ef008608bc26680c30526171c14a8973130603b42548391113604bc051818106da0c341db824d07b9028e4c1897308be0c2412783dd0986230c52584ef09e2028c0ad424f849e0b9205cc2c501720c2624c833c8187030c27782448187010c197845f0876110c20f836d017317b44b94043865e133422f841b13ee010c1d680c3061226fc05c81a108490c26163830886e30b4c5394043865e133420d89f708be0684002842506da26fc0e482931086010a195c2cd08060caa115c37108ce08aa1b8c6bb08d61b4a017c18d005d0cae22f832b06e20f221bac8d706560dc61d883b306d902a624d80a886df098c06a83e312710c2e2038852847f226c15889a284471afc05883450d91009e013823e83df133422f841d0926255c06d835f149626ac1b6830b061a0ab411181ee86db063c0c08024865710fc22184c3065500be22f843f005e107c21080dc8173133422f843b09de02e2184c41b05ae0c22031c06303850d7e266841d13ed08fe22f89ab0436063441f843d047e107c06e8a1486bb26740fa433d88be110c16282ec80632474018833c86b30fec27a434f83fa28ec4a3434d875e0ff407d80bd07ed0d2617384c88613133c1738308837b0fc427584c881bb039406e40b981720f3a021c04303790cbe197846308da0d2427c82930e990d261978471016e0c9e22f8326868f13e43a64335894e0c82199c4f90d690996132861f04c61ad2132c2650b710cc627c8658865f13dc1498060864f0bdc4be83db049e117206ec0dd00490bce27b806189f21d2202fc4a705e6068402f806105fa175c128430f834226f2035ca09043a21340bf818b05c6134402d832d061e01ac21180dd01b20c9a196c05b09910cae27783c886530edc1874327843a09e4426818b109e282405e80e8864b0eac4ec889086470eb42fe88c082e705cc0ee40b78bc202da0a9c15313e50c860aa89f2863f0eb4187413b875e232c09d8a38841b08344f9415b8126056a18cc4a705410b960df81bb006e02ac032420f841e27ca05bc0b705220b92189c0a500fd050e4748142814323a405040b991d202e202bc8e900ad016e474805a862323a44a2430f91d2277a035c8e900d50c3647488e2861723a4516401d91d20072184c8e91401011e4748046860f23a4502430191d227ea17ec8e913f10bbe47489dc845323a411442ed91d222d2175c8e912c10ba6474891e829f23a40a7418391d2060a012c8e900490b9e474882a85cb139c0d942e3843a286a16dc55d054d0ace44c83f4854f0ea425e866714710a962d289e8812b23a42538094816f02dc14fc3fb048904a606b8257025109d613182570c1109ae12e89e884d3035412a81288427046c1e188bb04d504561058185022902de05b816d880a09120a4c1510cbd047e47489d6816f139c14f80b70dc5047608e811f09fd02de0a482a504d20afc05b87610ee21dd41d5841709f21ccc13884dd09b6103c25f81790426085c42686ba816f09d4474814905b202dc13482bf02da077c1a284a706aa12ac256881f003a204a0b6c2bf054613dc3b9411582da04540e142a58e321c54389871b0e3a0d1415f846d05c502de0018481054e09a415f80b70ec21dc4151c34505c502de13a82a307560afc0f880b702320a9205bc80f016e21ac40642a78e321c543898271868a0afc171414989ce128414f86e304e21204001886b02320b6413482bf101a052415f87610eda02dc499414990d60afc40682a3057e04640f88275016f16ac2c685a30b220eac454826f07d60f141a081490ace02da138c4e709420a7c13886e28533046c038813684e30a64001848104e20ea416c8269057e0a960d982a50eea1db4269841510e20a4c10c86ec854b203c27b876302360544330427185b21c543888713057e09c425282b285330a6442083d4854713dc3b7429989ce0a62150c8e90c890a6614f84a105b20a64001848104d21b8c15f8270853f1d6427b875685331d8413ac4f70ec5) (ReplayFast.packedGroup 6 0x8060a5802e83b713640e7c4f7011906ee0948622805f05f401785e109f20f8c45341a788aa0f720bec4f914dd05860028189093607cc41481a708fe06ea017c02f018b13e427b86e6805f031401781c9032d031627c80c4802305f4008862a818b003426a80c509ca172c2a981c909ee1ad40b0890c8393101c12241b5836a0bc418041a9905206e20d3c1f303f220a441e4075850e01d20cfc0c305d9067612a890e8187107c061418184361ab207bc49711bd03c61008a2a81c713dc19940dd81e2251a020c4c7035228e2017c33501ba11e40c6893709e2126420d89c701ee090c10f8221008200bc0c080e9142a0aa40714181926e13c4491830c81bb03740c0821b034221a20c0c31901ba036414b40dd89a2037410d81a104a2238407f8225025f13cc12240dd863213dc00680dd016e178425c812913c613e43a486e70c3e2494135412987be0f9431540dd81ba05ac14b40dd8302037417b847b09a2062c0d389c1067206d41d0812881bb0bdc23d845d098615fa069c21b0342094426880ff11c20bba039c281098e0ecc1d8822480c30b3c16080dd039101160c4820b038500b60cf802c801b13dc00640298432294a006c029008a052c006404589f200a40228157056205da022c02902ae13e43a884dd09be018422f818d005e05ac50d870d03b620443434029805201842038269082500be262821f04420ba44e3402980c20034097802f025e0034030845f031a01140cb84f90c3e196439e80d300e61cdc268841b149a00a44df8687010201c412780bf0001065e0ad84a8805f0b340174045918a2184022801f04420ba2097c5e1025d05de3a484630e9903d646982c9075e03d418282c106a504be097819702ee1e0c18c8a58832f0c6405a4177825e05dc18c825a82ef04bc0bb84dd0632065c1488727053e084c3c6419788c60a44395829f04261e3a0bbc63508c60c6431c412f80c2117c27c874908c61d3417b8269048a276c4c783d5080a0ab417041158dea0f8c3064029832e00a2006c12f09ee003408a80610d9a0cac07580270d461b14301817d04ba00c2097c4f7001a04ba08ac4f7022904be0ab8332822b003427c83190d6902d615784670cdd00360068241016900b60e78176801b13dc08a802d004e0034120806108be19a432885f102fa095c10a83e3025d0456016800d004e045437a87890f0a18ac12b8419121e15444d383a90166018208ac02d02fa0034120806108be045412b821509ba04be48282b7139e0cda08ac02d02fa03ac013860d04e600c61f187fe805b0184120845f117200b408a803109f20a2208ac4f902ae1cf2018c21504ae0adc188402d804e13e40ab86e6801b13dc26e806105fe11140ce842b08ea16bc28b897b004e001409780810482117c27c84df006203ac00686690ca205f408a8215120a00b4404400d81d600144bd812f0102003431587770d1a00440e5412f831e00a2006c4f9001a0adc4ed4031917200c415b812f0513055c32c412f801a1ddc144868c801b04bc00682150dba0a44373419d833a1014120841285630904030845f1469067622f806104820ac40c8c9c105ee06440ce42b18482018422f89da855f19d42318670851301c43f34269873e081c254425b804e1bf42318700848318a40304207874a0bdc2e983da83230ab41ea4075832201d40fc42018402095c12d86b284031b9413086a083df0ed446a83f1113a0ac41ed418185ee0eb41ea41738302062c0bf817281c70a240da824101c6016c1ea41b5898e0f520c0c289112a090c071830082e70a241038301047904a615782e08063254c0184097857e025a030c4d908be01840948003040201840f78173036a119c27c81510e6505ce0f7806109b2000c09484d108be0c3c18b846703021dc4184875700e2137c0d98861098e131410e8173138e09a418f430989b2000c0c68309044221840d9431780c206d40f7c06109b2000c094845f03de0806143820083df0184239846b062e11cc23580610d2219d409484d900061e7c18e877900e2117c27c874d10c2131410e821f138e07bc0ee84df04d32474134431d88e611ac0c68309044221841a341298bc204a2188c4dd025d08ae1ae81f2825f035c48240a7814e07e2094c12f0252136414881b2825f1374030822b025201841888151025d0c46239802708d61c0410a82570f0a11c43ca867501ae04bc482827905720b6c3bc412989ba04a2187c65d08ce197a094c06104560c4409484d902a206ca094c31100c20c3c030831f063a06d4233865f025204843b0431f83de119c38b431d804e1bac23386ec86231374188806104550c46235847300c20c4418bc4f902a21d32188c46b08e60184188867503de1e1409481210f1d0c462358473004e1c02187c75b08ce1d72186c2d7058e0092182c34d1195069624e81a480c3178403042e588360dc206fc18d01bd09ce35182630c19077e267831e82a70c7418287b7062e1ef2030c061000a054c139815308e613e425382a10e79054e0a984d903be06ca16dc4cd054f126441a415382a601840c681df02a611cc1ef84f909be1a1c3a8806108be26fc49b8499136e05ac0ee88110e1909a60e387e2849f1964127861e83bf05440a98061031a01840a9845f137e24dc24c885103bd093e0698001008203a20efc45f137e)))) (q (q (ReplayFast.packedGroup 6 0x13dc34381b30dae02e427c809f0e7a1cdc3a1858b057201c41a288cc828f12a41c9898280c711fc421806281df22bc077414181ae07ea077c115002a03bc24984cd051a0d640a040ef852a009205fc0bf01dd04ee06e81fc825311e452140cb9182032c1d68a0d01cd0456149802481ff13dc1394025804a03fc0a8802e81ff0094252814e80830b3402040f789ee1afa074c0d7096e25dc27240a382ae045203cc0d713b228da020c477137d009601280410936261c04c8005041603a2020c0790082028a059c0eb00220002051c245016613bc1dc804680f301e42f0802509ee055c093407989ee00942f08041002a03fc03c812901ee0a7c05140f78eee1bc407b866282531bb43ae865f01ef095c51b88650091028e05187050dea194434186f905720d1413789bb133d028e12b80490b96154c4868157002101e636286470d7e1aec15c829f0d7e1b2403c89bb04dd01e633f8223133d010614f8025115e010414881408083124c26688d9004a13cc24984cd053500e60ac8212804b010401c802f1192057c0178493083a01641658a2f0b8e0b144b684cd01ca014c012405184fa074c0284053877204a2027c0f7007a013a020c29f007200bc02c805303a600bc01c8a25005e01640298041038a01e2020c039005e016420e819501ee04ec163802f083a065426680a303a20b9c0208024825309fc2644041817e253201cc129002a00bc02c8493099a00e416282d504520a3441a4039805e22bc0a3816b002a13640e78147025203fc02485cb0b0e13dc0208038828f00bc094805905ae0b1c1148296825304a40a3816b82d622bc017416b89b213e427b81b307be1cf20a3c16d005e22bc00a802f0252016426c81cf028e00bc3ff84f7002205a625283208283124c02c841d136e214411081b8825304a4017805905ae0b1c20e88bd099a0a7c05181d5069104a600a84cd051a00bc24988d8824f06ec09483e30eb904460b483e3096a0a9207fc45f12ae0032072c1d100a1036627b874c81a718c41a286268177093c1ea40759192087a02dc11b0c61012e13688a900870714016c33f10d9007e27284f70b961c8c2d2871e802b005414a84d10096005410e88e1005a05cc00f402d89a2012c00a821d11c209ec016827711fa29d2016c0d309a2005410e83b50992281c422401f81a602ec2df804b003e134400a821d030a00b40698043094e069c4f9820d00b601d42778140803f005410e827b09a2012c47080d3003e108c05f822481a7012c06c80148177282400ac04b03e6086c26888e102e607cc088804b0436010c0d0825101fe005406980e5034202ea072c0e503bd044602581f301a622fa025c16d009501ce38784fb0e61012e0e481110302087450d816b031a09ec2688073109e049c24f804a80e70604088816b031605fc0394111830205ac0bf8a090316016c10e8a1b04f606d42688855099101ae08882dd00d506060218181052e064e25483931306056a0c0c5e1094a07cc10d89f3048a055427988630302064c06083d682eb23d4248405381460aac436401f82ea24ac00f80528443006c00c84a503ae0d442484213894a27ca0bbc4f902ed01e627b8213117600e627c809e800f0ddc01c800700f20dcc04982b48177210c05d421389ee13e406280ed0e86196410c885a8373075c10940bb84a202ec0dc421f87f622ac15940ed89ee03b20f9c043052d05de0bb846d08ce1d1a0d6c247049101ce1fd8073035905d60da817500a7014c4d641b580a609da0d4c2bf130200aa016c4270059054e31b82bd0c5904461a7879880f701ec0f940e9822206a2039c3fb13210186230863e809b090423984710c69010e149815102ae13441408159063201340c6818b00e60bbc0bf80610602010c11e4089886a236c15f8778808727cc02184a508510136039828106321344121884d098a087c026808880e700cc14080230042006c03080e9036a08f2030c0330806018403983c8821f1e0c42f878c8067043c140815902ae00d403280330485043e149810f05020a740ab8289047208f42638221043e0f64273818d05de0be40a94239853a043c01f828102ae0a24273818d02fe016c0a9823907b1043e1408243109a043c518423989a20a8c01f823902fe09ac226845903810a8e0e184530371054e24081528513043c509810084d71614194802484b7008416f42418c7e11bc31b423b88062122109c059060e21b2100c4f70de1022614e808882a7068c0e040f982a603e20f7c2bd12e224a20c9c23b047a00fc274418388fe0b341ba40df87f60a540f7402f805e031202bc4bb078900be36b816d09f208fc01780df0326052c12284f300ae060c26883d712f20a5c10e88fe80af08fc017819300ae003427b873d0e6e1d0c1388748832713e406f82010bc2136427b8687011a1cf439b86b50cb228dc2ac853714f1037e27c802f001a13642f084f704d609040c980df04b61cf439b86590e860d1410981b305c60f7c15c870d02360f02120c00d0bc209ac24d84cd09ee057c26c86b5011a1cf44fa829f0cb228dc2a8800504810a1e26689f484d713dc3a4873d0e6e0afc14f82a30e8509a64b785ac84b70fec0b581ee849f280c1ed409f8e7a1ccc39b809f0e85090639e86b50e861d3420c83ab134d084e0c98287119e08ec16182d10601) (q (ReplayFast.packedGroup 6 0x55c07ec00104ea000437782550c4903a607a8051006606da028c04f002a0144273800101d2098453540e980021b8412b873480a313ec355404f81ea06cc0a480e901ea1dd4098816d002205e4028829f0ec206cc148804e81ef05c4448405181ea1dd400082570dd9013e43d871a8013126c20e812503a601640288009009d03d623e80b681d3005435d40e1827a0a3206cc00104b1032e14180a784160582051c4171211021e20b8086814317d40e3861680f7005c12d40638142048a023ca610be9000600a8000802713340874001839200040af80470026062416d800a808f0a4c27380010026001406c80a301ee0004009849b0312133414984e702be0d8c05380e1030602a4023823f01d60b44031820900f5029e27381170002057c06585fb01d6048c07482b9072e0a541ac812d01fa03d408d87ed0fd6007405340f78002004c056c15f05b5004e2738293002602b408240e5838a1ae2051c26501c9027e24d84cd1091000605680010526027a031c227014500061498127000211e408880628003049c23e82930bc20a5406c80fd01ca03fc07b80e902520d8c08985fb08fe0724000411388d20e5c15c84fb0d6e188406a83e1022624bc2c5812b8afa14241b581e7096504a6266849905b60e8c015814f027e0e44489400186c603fc08b80eb02460002093c0130526139c0d8400180e20004090c505062626840e1411d823a17d208fc4930615047631380eb024601fc0e585f281c30384457835f05860db2088c18f0342109417e860706d9043e205856e81e71e1c06b867681bf11bc0f740138526004a05ac11b111d017e24a809306960e740b3401389ce02d400a80ad0bc203a406f80e500be03dc2548111002617ea02fc0b5002a02b407285e101d2037c079829f01ea0eac27d8621122a17ec103847b00be270206fc0e9094203dc06f8415053e03d41d58245039210140874111857a07c427d85ab0c42044435b411592fe019a088c3e11261043e09181a906c503fe34489a90d0103f6095870e81ef18ec3a7825f0da9037e07280df08c227bc31d40f58d9618c412f874481e702c431e825f0ea503a6316873f04be1b1a072c9eb0db5003e0bd800e81bf1b6c23086d481b305a40a340cd8506069205ac293002a02b404f40a38772033204bc0f313e502260a8801e80fb129408f406d856e0f3200fc16d08560054036800d003e1364250884a80db01f400f806d011200440bc8201042a13dc48d877c80db128403e801f00da022612b820080db00440bc8201042a01b427b8778801f003c485407d81ee007e27c807d09be01f400f808908c611b4006801102f2128438089a50ab2163426e80970bc2296a044c07d001a12844c4407d80fa076c03e8089002205e427b802f018a085403684a10e990226538807d81ea007c03e85e1002205e427b80b50112036437a80a301d1036610a89a51236155c2d48435057e12843c440898f0a1c041348088816b13dc03688db042a16ac2d686f50b1a156c15f814080fb13dc2f081570229007e00f800d094202d200fc01f01b202e400f807d002205e406f82150462004420181790aae16a421a82b711ae0f441d9803f02ae039a06fc4f70ca101f603e80d984ae098c32681570bd501f6008817900fa0364326407d80fa03664d284f70aae16a421a82bf0cd101f632782bf00fa0a44325401f89ee191a008c0110016007c179402b82be0a3200fc02b003e02b607e8155015a20cc45b40ad8426051a015c02b0022005404f4067857e0f12015c02b002206aa015c01500560a5400f402b815a019c0158011003e1b5c20b8027080603b406c89270b4616b42ad8891019e12e428383a90795036615b83cd11ae033c1d488910aa212e428340ad89f2019c015801f004e004407680ad0172036449385ad0ab6285c4f240d9857e2792056c73b0cae037c15f80d7064a1d02033c4f9002229c2015c5e10022007c01380b913ca04440b4817c803f005400884d9039e007c2228011005e120c27c84f70bc5007e00881ab0022002c0bb8011003e13e406c401f802a004420a84f9018a02e427b86b5003e17844f2401f946e24440154011852600542f0801f001600440ab80ef08da182a008c1570022002c00f800d094213dc53285ef0f0603fc1f185590b1a0a7c087401182ae007c23680eb002213743ff401f8bc2055c00a80dd09ee005407580ad001612e4008811501ca2004148801f08f6049a00fc067003d03963c1863501ca19c208ac6cf0d8a191c35f81110c0503be139825d01dd03fe31a86710d9e067437e40ad815a005407ac15701bb037427b80ef8a4209ca06ec25d01fd02b6191800b01ba02b40ab8a5705420bd44e9897d00a7014c08040ad89b2120405b82d9102a0c0c18a831b102e20643da838b015a0e9a06ec01502ae03ac05087fe80d301a408e406b875e03d406e806b027503961f180e88157133c24b823a814313dc008400b801600140058115004a018e23c8129034206fc0558210807b0a2c24d8286801707242f08063022a00940c9815f0936016420e804f06be03bc09080e505d2171c0ad820d07b607e412684cd001600f405040ef86be107402c80fd02be126c0cd80e505d2171c4c1409f89ee0992031c063022a03bc0cb4063813e0454031409f81de045401280df09b2) (ReplayFast.packedGroup 6 0x132c00a804500960094313800d0026001c007c283093a101449a8291013601dc30b812d024603ac318811b0f51001e012804b000e18dc3028215008e17840258025001a18fc3028013024608d42ab85a90a92258c03e85f50522128430b863d03d212b400740078096009400680450c4e18fc2028013099a126407880ad125a26ac003812301d600e430b85f50c7a07740e387f9095612b43fb801d0fe5001e00b80c3093210140f6837105a60b9c05e841d1472001a022c001008a132c0068283014e0094265804b008a003431f805f00ca004c00a820b02b2048c07589f306320e7c03e80610ffa12c44054065801a056420184cf109227cc1cf895c80bf012c012800d05060d6c00980010c4a00cc10581610c6e013415d85e1024603ac16c8804808b012c0128045099617d2022c01306b604842658013002a01c402585e1006900de148800c804b04bc265801500ea0094057800d02b2004c0008045143a01944608017006e048c046805f01e2027c3d582bd0da2095437f405f8996005403a8025015e00340ac8a1d118202341f080130246019401b8803012901162658015004a00340ac80130002011403f820b0382070c0b281a3030e27cc17d80ba808b0114265801500ea0094057800d02b2004c000805f041620dc0e081c302ca068c4f983a305f60c8c1ec80f900f6040202fc4050996000405980c904aa1c2437f820f105a017c19186fb018e1c1a064c0b309961b4436d820f080a0004416805f06461b2c05880c793aa0232059c159000207040e1893f02ca27cc1d1819905f603e2057c0fd0d79027e2028001110201441f0809f04aa02c436d80df0da1027e383870901be1bfa046c0af0d8d011601284cb001a00540ac8013099a0114153807f800205bc014807f012a01c401a808d1182042c08685bf0f61025600086c104aa1bca046c001006a23042df87b3020e1f7a01ac12301f5009603a84cb001a00540ac80130052000400f826304ba03fc34c83e5004a011433e82db00fe1a6c03887e908e603ba012c065006a005c078802480eb132c006807502b200044f982f5018e0f6a03ac15901d227ca025c01500020372014c02904aa097400a8648805300043298263002a1902009c1510996003600a80d88017038c08c800d0926002c36484cd0bc21b1400985890616191c0ab860307c60f0a009c0750d4e046400682930d46086400586c90bc21b14009811b0222191a009c5930abe012a006c4d9002602c403a86a700161b2408c85e10d8a038c08786a30226191c08d800d0abe164c01489b90cfe032435f400d80ea1a9c08786a3043212e400680b10bc21b1400586c9075617342d0804908320f8c36983350c0500260c4800880270004009808c80eb0a44071401382ae0412005c0e3052204641fd80e3013e19fc03a80b10026002c3538a0b038e044c32383fb00ea004c006811900161afc266867f134201c43f28437021101d608c8493099a0fec03a8849066501d607181190026002c26684930cfe1afc2f0830b0c8e268403881570165004e071811900261264266830b0359004e1ff811909321334009892d01c5004e08c810f005e004c087802f02b2025403a41198d9e038c08bc2930111044e0a880e2821f0a4c0714105800203ba073c0010119031e2b680c707a901860308a630c6d01862318060818303ac07380c1079103ce1f3883881e3030c1b6819e81930a0c16d408792d61b6a021ca170aa216442ae88a9008622b2041c3ab01ae171202bc0570f4501f602b8001002a03c202bc119010e1e8400a86d500fa19dc04180570936133414182db06b208ec3bd87910f0e0d1408d88a910ba223a043c0150daa020c02b849b099a0a0c03e867705b60d64055877b0f221e1c079811b111e157c2b185890a6e165c2e8813706c222a203ec08300ae126c141828680af054433b807d002a1b5402b87910f0e0eac3cb82930e06055c31d825500f205b4478407d810602ac04340578106021c24b828300ae29243c34057820a021c03e83bf0f2e08bc04382930e060864133808311920ed43bd8057021e074424684fd037a0fe4064822c810f17843c38797010e0a7c3c840878f42045c1d580870236054433b408382a20a4c38180150daa0854089879713da020c02b811782da1dea041c1170f42005408987970d260a4c38186d5042a23040418144822f0054089879713da0a4c38186d5042a054408b877b0646015a08bc2910e5a0054089879713da0a4c38186d5042a054433b88c90f22046c08f81170ced047e4118234822f034408b405786b61e1c07988f1046a26642ac84330b1a015a089c15702261e4426680150daa054433b82930e0618ec0688255023e101424c892d141e1cb208fc1510cee0a4c38180150daa18ec08987910d261dec038885902360466148872c8227005436a81510cee1a4c14987030226288c464811902ae1dec4d8863a82271a4c3d082910e5a071c089411782ae18ea089c2930e06005436a821502a219dc511811902ae09b431d855f0aaa0672088c4cd023d043e14181790416170a016c1c5005a0fb2082c0150da902be00082550ded025e000869c80ef06b424e8405098213b41f9809700ee259405781f481ff000430540e98c520bd419d404f89ee013a009c2850025014607a80e900a2))) (q (q (ReplayFast.packedGroup 6 0x6a009c1b102a219cc0ab8007002a1b44068801305221ca414f8a0f001d00c624e8405006100de14f800e806b295c200403394ae20d2018ca571091004e009801d000d00be00a801c805b0e5c00d400f804a139c007869e8053002c3c5402388c2023200dc0f5009e06cc02880330d7a054433080230ebe0a7c3b180750035008e01986bd05221c740a8866100a20a7c3b18a0f003f033c460401b85221c72008c0050132039402b400b8392002a007c4f7001d002e018800b003e00b2005c02900220054012829f09b2002c0d984f709f2038c06280b913ca1d0c06b83df1391002e0fb800a8023009426c8015005d002e00a802509b200bc00d801102f20094011800b0b96154c11b803501ae279201ac0250171008e0148025053e129401189e507c627cc0aa817c8047279427b84f9018a02e401187428063002c2e585530002009426c801513ca038c05c8a17052a01ca017c4f701cd00b627c8025035d00a6012802e804f055c3a9402585260a841c9838d02ae014a011c0d7139100864f284e70e7d006e00a807080170a4c14a801b09f213dc0008015053e002c3a185e10392279403a80b88037009c000801b009201fc27c83e305261784385401b89f213dc0ab870c8033133405f40178aba164408d802d1159003e00780150d92005c00082570df1005e00a86c90392178433681570f02035c31780eb0061003e27c8742800f00e400a8025001e00a414f804b000e17d40228017024603ac08e803501260204052835500321fec3f781d903c21fd200bc029001e001c0228039053e012c31886270be618f401289f10c42005c31f801b0976106402b804100fa0e5c1b385790b2220c408d80368037001c2fa8039001e0a7c0258631005217cc313863d13e218840a282b7133e15e42cf84890522028200bc0150072003c014829f0806005c00380450096189c012863d0c6e011c20b83690fc2293c03640078bc2001a00bc3570046008400d83b105d5001e14f8631005217cc00a80550246001c31b8017141e02ba003c29f0c6218b41d58029002a048c00786270be600e431e89f10c42015420b82bf00ce06a402e858f08be01fc2ad8007051e28dc307400f93e218840a889f10c4200542f9800f007218f402d807f13e2188413c82db0c6e00fc00a8055004a17d4023805f0aae16a4044863f009a0e842ea80eb09561fc202dc29f002a00fc02d85f500aa17cc01c863d0c62046c52a81350ac5016e01f8405002a127402d80eb053e27c431082670be618c408d8849025a1ea202ec3ab139a0174192405b93e20334310403f819e0054056402593e218840a8801513e218840538283004a1274030809b02450096030802513e2188401c801500aa00fc2d1855d012a01fc0a885f30246223c035805a80c305e400a805500c200fc2d6855b00bd0186030807f13e218840538283007218f4012863702f2005402a8405034a0274316863f02a217cc075899300be054c2ab86250b520e8448584ab0f59018600a805502f200e431e80250c6e105c047845f0116155c2d4803f11de0adc03080b7009900fe0128637007218f40bc88ef056e27c431080150c4e253c316840300da00fc0a880c0814f27c43108151004a18dc01c863d02f2005402a85f50166017c2ab85a911de0adc044804d00c2117c2aa80a7016f0e844ed40b3802a27c431080cf02a202b6460812280bb117c003402582f2017401285570aa215242ae80ad015f025403f40ad899a27c43108015015a0a0c24d809b13ea048a056c01500aa099c01c863d13e218842fa80a114aa07ac09981510be5009601c863d02f2005402a81890bea02b403f888d0002001c3078479004a015a056c01500aa0174266817913e218840568439000e2694149860e815b27c43108015125a0c2c201812280bb05e400a805500ba155402f405d831227c4310805d00fe09e416d8151014f14d42f980450271017600a85f50b66151c01c863d0c7e05e44f8862104ce07a402e81c71416015c0f5815108f2011417280eb095a1fe201cc9f10072188204ac9f10522188201bc29100fd00a64f881510c410076014825504ba139c00e402989ce040c0068029012a098c0008037014e1b7a01bc103006d029e0008263053e1bec08d888f01a2058c2b1402982a200a204ac4e7012a0072026c04d00f9027e15f89cb00cd025627b807680c3018431c8633011b11b402b405392fa0f6c0e680528113242c00a817b00a901fe03f861309ce185c27c81170c2101fe03f847d0c2d01fe27b861480fb02dc027847d0c4901ee000814c80e703b4039401389b2004a03bc00b0db501d606b8a0e80e313dc0054017802e0032032c4f90f25017e11b823500020854307405594ce139c302401380260032025c0d30c7901163138a3d0be5010e08d8042803b040c0068319008a005402f86d100ae105400086a50206003400e820b05221aa410c8283016205440ac8055038a0914277840504550076081801d00be0114025800d06321202025c01508f6012c02b405f802a040c0068017003a11e402b8045009700040b786a5001a02c401282910d5100960e38024808b040c01c800c804b086420c8054803b040c00340178002032a009c0010112182a003c001004a012c00384cb0c1d001e02580250026001c26585f2800f) (ReplayFast.packedGroup 5 0x25a44904019880e01d4030804509de28bc20d80051342006401840238026003c04583ab0856005420382bf09f6000c03a8027139a117c0478089004500a627d8017802a101c02f805b0052039c03b8081001e283c1d58073052a011c03c82b70072005c15f800a802f13bc00480271232015c20c808280070024001800a8013100c00b802f09de005420e84070032011403a806100da002401d80318396013a017c017005e0024039402f805e13bc00a841d080e100c00c803b09f6017c02d807d03960142017c0150039005e00a8017003b019402a4017802a101c201800f003a025c1d5802f0236005c2998090805f0114129807a803b003c2018407003a00bc27d8044805f003c20180430115007602d80430051006e27d804e8023139c0a8801b002200c402e40118036139c0038151002a024c00e801f0066155c2ac85b10b1a004401380370156018c01740118022002c0518036806722444868041051e00fa00dc5e109ce001c00a80930506007400f803700660a4c148804b0aa215642ae858d016a013402483ab0ba2006c03382b70109018e1d5801b00ce2894005404b809608ca00dc01b00720f1a00fc01f02a200540ab84e700c5024e03b80250119006e1f0801a811f11bc00d400f87f6003a008c47d0021023627d8054810b02a4005408389ae020a025c217042a012a03fc08d000701fc00d842b0bc2005414f84a10116003c02b8003057a24cc2d5858d0ba207240428080811b021c0b68012810f01fc00d85e101160af414f800f004e09c423781c9010d00ce24e803280ff01fc2f08015053e0724122808b001e10141d58013057e021c27d8075022a027c01384a1004501fe03f85ab0b1a178400a829f03920914045800f080a0eac00982bf00ce021c042c4fb00e901fe2f0829f048a003c202801300fe022c1388085004e128402b408b804213ec014407f83921784215845f085a0224011808700fd02261228405040e06444ed4087853e003c1d5801500ee039c040805b064a01e40398295008d004e02f84fb00c1002e00580128023002c00840078016001a040c00b010d015e005805680ff002c52e407d801625aa03ac00b0bfd01c600585e480db002c387406b80161d52030c00b0e71017e005877e80bb002c332405b801619ea02ac00b0d6d014e00586e880a3002c34a404f80161a22026c00b0e41012e00586de8093002c392404780161c22022c00b0cb501060058654807f002c329402f801619aa013c00b002a02c401f8679053e003c0138007005e03440208a0f0e5d009e00588ed004d010600589e0807f002c0a888ea8017178400540398572)) (q (ReplayFast.packedGroup 4 0x5c12240038002017c01b801500ee007400f801102a2014402d80b511620a62000c0010022000400180050016021c0094005802600f40138005003a00dc1a289210b6e159400a84fb012602d402240018006009400d801d0012009c0e38001000e00342f0808b01aa03da000c001003a005401b84fb0296011450785e100e9002600a808c8007000c01280018002003a001c009004a057c00180348013009400a808d003a099c010802308be0022011c493083a00dc4ab80db02ea12940794009803a008c014888d0aae142427d804f00e2101c01080130012124c01b821704ce005423f802d09660814101802f056e00e402c89b30116063c0708142805f15442ae85570afa124c20e826706d60d940f1806f067e0d041a1826d092201a40ae81d68053007427d804f0042004c0bc805912ae22bc15b845f005a04ac2b08029096616ec2bb836b03ca173a014c12b0ac200740f085ce8043007410b80208047007410b8267002a0a3400480218016128402b824b0035002600481fe803b006400e4005800a015a00ec02500e5006600c829100d61784097807f0016091416d801680330a54148800f8bc213ec0298245080a003a008c1570021003e00a801d001e005410a802300160024014802700c200841a283ab005e006402b402f8832) (ReplayFast.packedGroup 0 0x2738025003200540e48001005601fc16d800a800300042f0800300d6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15757 : (runProg 6 (evenMask 217) (s15757,get4 s15757 0) p15757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h64 h69 h80 h84 h92 h107 h108 h112 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u111 := (R u127 (R u112 (R u107 Z2433 107) 112) 127)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127) u128 128)
  have u79 := (R u95 (R u80 (R u71 Z739 71) 80) 95)
  have u87 := (R u119 (R u95 (R u71 Z1175 71) 95) 119)
  have u31 := (R u95 Z1553 95)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s15757 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z7135 u92 92),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1182,(R u126 Z2384 126),Z4793⟩,⟨(R Z298 u69 69),(R u126 Z1539 126),(R Z2713 u120 120),Z5206⟩,⟨(R Z540 u79 79),Z1819,Z3321,(R Z5500 u120 120)⟩,⟨(R u84 Z894 84),(R u7 Z1986 7),Z3691,(R Z5765 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z7806,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1271 121),(R u121 Z2542 121),Z4836⟩,⟨(R u71 Z361 71),(R u1 Z1663 1),(R u127 (R u119 Z2862 119) 127),Z5322⟩,⟨Z625,Z1837,Z3388,Z5540⟩,⟨(R u84 Z952 84),(R u112 Z2067 112),Z3763,Z5864⟩⟩,⟨⟨(R u65 Z70 65),Z1339,Z2611,Z4937⟩,⟨(R u65 Z422 65),Z1740,(R u121 Z2952 121),Z5371⟩,⟨(R u80 Z693 80),Z1873,Z3505,Z5628⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z2157 u46 46) u58 58),Z3833,Z6876⟩⟩,⟨⟨(R u84 Z186 84),Z1407,Z2667,Z5000⟩,⟨Z482,Z1763,(R u64 Z3090 64),Z5431⟩,⟨(R u1 Z817 1),Z1931,Z3594,(R Z5684 u120 120)⟩,⟨Z1077,Z2257,(R Z4358 u120 120),Z6953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z7163 u108 108),(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1205 u20 20),(R u126 Z2391 126),Z4801⟩,⟨(R u7 Z314 7),(R u126 Z1545 126),(R (R Z2744 u54 54) u61 61),Z5245⟩,⟨Z555,Z1823,Z3335,(R Z5506 u120 120)⟩,⟨(R u84 Z903 84),(R u71 Z2007 71),Z3710,(R Z5783 u120 120)⟩⟩,⟨⟨(R u1 Z38 1),(R u121 Z1279 121),Z2556,Z4862⟩,⟨(R u80 (R u71 Z365 71) 80),(R u65 Z1689 65),(R (R u119 (R Z2874 u87 87) 119) u120 120),Z5338⟩,⟨(R (R Z646 u69 69) u79 79),Z1850,Z3427,Z5575⟩,⟨(R u84 Z1000 84),Z2083,Z3780,Z6106⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1349,Z2629,Z4950⟩,⟨(R u65 Z430 65),Z1749,(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z5394 u120 120)⟩,⟨(R u7 Z723 7),Z1899,Z3531,(R Z5640 u120 120)⟩,⟨Z1044,(R Z2183 u108 108),Z3854,Z6888⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2672,(R Z5018 u120 120)⟩,⟨Z488,Z1788,(R (R (R Z3123 u92 92) u108 108) u128 128),Z5441⟩,⟨(R u65 Z845 65),(R (R Z1949 u46 46) u54 54),Z3620,(R Z5695 u120 120)⟩,⟨(R (R Z1098 u30 30) u54 54),Z2310,Z4735,(R Z7032 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z7648 u92 92) u108 108),(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1232 u87 87) u120 120),(R (R (R Z2426 u43 43) u48 48) u63 63),Z4813⟩,⟨(R u71 Z319 71),(R u127 (R u95 Z1583 95) 127),(R Z2770 u125 125),(R Z5304 u120 120)⟩,⟨Z574,Z1827,Z3355,Z5522⟩,⟨Z907,(R u119 (R u71 Z2019 71) 119),Z3733,Z5830⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1310 u30 30) u58 58),(R (R Z2582 u54 54) u58 58),Z4881⟩,⟨(R u80 (R u71 Z369 71) 80),(R u65 Z1698 65),(R u64 Z2898 64),Z5346⟩,⟨Z652,Z1857,Z3445,(R Z5584 u120 120)⟩,⟨(R u84 Z1008 84),(R u121 Z2117 121),Z3801,Z6714⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1391 u92 92) u123 123),(R u119 Z2646 119),(R Z4963 u120 120)⟩,⟨Z452,Z1754,(R u126 (R u121 Z2998 121) 126),Z5406⟩,⟨(R u112 (R u80 Z800 80) 112),(R Z1919 u69 69),Z3563,(R Z5647 u120 120)⟩,⟨Z1056,(R Z2188 u108 108),Z3864,Z6893⟩⟩,⟨⟨Z267,(R u95 Z1484 95),Z2680,(R Z5044 u120 120)⟩,⟨Z492,(R u107 Z1793 107),(R u126 Z3208 126),(R Z5461 u120 120)⟩,⟨(R u65 Z853 65),Z1963,Z3647,(R Z5702 u120 120)⟩,⟨Z1107,(R (R Z2342 u111 111) u125 125),(R Z4748 u120 120),Z7090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7761 u92 92),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 Z1248 57),(R u57 Z2518 57),Z4826⟩,⟨(R u7 Z338 7),Z1606,(R u126 Z2815 126),Z5315⟩,⟨Z599,Z1831,Z3382,Z5528⟩,⟨Z915,(R Z2052 u48 48),Z3750,(R Z5857 u120 120)⟩⟩,⟨⟨(R u65 Z66 65),Z1322,Z2599,(R Z4895 u120 120)⟩,⟨(R u1 Z398 1),Z1723,(R u57 Z2941 57),Z5358⟩,⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z1868 u108 108),Z3489,Z5606⟩,⟨(R (R u84 Z1017 84) u92 92),(R u121 (R u107 Z2125 107) 121),Z3823,Z6858⟩⟩,⟨⟨(R Z164 u20 20),Z1400,Z2655,(R Z4988 u120 120)⟩,⟨Z469,Z1759,Z3071,Z5413⟩,⟨(R u112 (R u80 Z804 80) 112),(R Z1923 u69 69),Z3569,Z5661⟩,⟨(R (R Z1072 u69 69) u87 87),(R (R (R u107 Z2239 107) u108 108) u123 123),Z3881,(R Z6897 u108 108)⟩⟩,⟨⟨(R Z294 u69 69),(R u126 Z1530 126),(R u84 Z2696 84),Z5052⟩,⟨(R Z518 u43 43),(R u107 Z1805 107),(R u64 (R u62 Z3277 62) 64),(R Z5485 u120 120)⟩,⟨Z864,Z1976,Z3671,(R Z5744 u120 120)⟩,⟨Z1128,(R (R Z2347 u111 111) u125 125),Z4785,Z7116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7148 u108 108),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1186,(R u126 (R u112 Z2386 112) 126),(R Z4796 u120 120)⟩,⟨(R u7 Z308 7),(R u126 Z1541 126),Z2719,(R Z5219 u120 120)⟩,⟨Z546,Z1820,Z3322,Z5501⟩,⟨Z899,(R u7 Z1990 7),Z3696,(R Z5776 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z7810,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1274 121),(R u121 Z2544 121),(R Z4846 u120 120)⟩,⟨(R u80 (R u71 Z362 71) 80),(R u1 Z1666 1),(R u119 Z2863 119),(R Z5324 u120 120)⟩,⟨Z631,Z1838,Z3390,(R Z5548 u120 120)⟩,⟨(R Z969 u87 87),(R u112 Z2071 112),Z3775,(R Z5866 u120 120)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1340 u92 92),Z2612,Z4939⟩,⟨(R u65 Z424 65),Z1741,(R u121 Z2961 121),Z5376⟩,⟨Z703,Z1876,Z3506,(R Z5629 u120 120)⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R Z2159 u46 46) u58 58),Z3837,Z6884⟩⟩,⟨⟨(R u84 Z187 84),Z1410,Z2668,(R Z5009 u120 120)⟩,⟨Z483,Z1764,Z3091,Z5433⟩,⟨(R u1 Z823 1),Z1937,Z3595,Z5685⟩,⟨Z1079,Z2258,(R Z4458 u120 120),(R Z6972 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z7165,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u84 Z1219 84),(R u126 Z2394 126),Z4807⟩,⟨(R u7 Z315 7),(R u126 Z1546 126),(R u119 Z2757 119),(R Z5255 u120 120)⟩,⟨Z556,Z1824,Z3351,Z5511⟩,⟨(R u84 Z904 84),(R u71 Z2010 71),Z3712,(R Z5786 u120 120)⟩⟩,⟨⟨(R u1 Z39 1),(R u121 Z1280 121),Z2560,(R Z4865 u120 120)⟩,⟨(R u71 Z366 71),(R u65 Z1692 65),(R u64 Z2895 64),Z5340⟩,⟨(R (R Z647 u69 69) u79 79),Z1851,Z3428,(R Z5578 u120 120)⟩,⟨(R u84 Z1002 84),(R u57 Z2089 57),Z3782,Z6138⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u95 Z1378 95),Z2633,Z4952⟩,⟨(R u65 Z431 65),Z1750,(R u126 (R u121 Z2992 121) 126),Z5395⟩,⟨(R u112 (R u80 Z797 80) 112),Z1900,Z3534,Z5641⟩,⟨Z1046,(R Z2185 u108 108),Z3859,Z6889⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2674,Z5019⟩,⟨Z489,(R Z1789 u43 43),(R u126 Z3205 126),Z5449⟩,⟨(R u65 Z847 65),(R (R Z1950 u46 46) u54 54),Z3642,Z5696⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z2318 u46 46) u61 61),Z4736,Z7060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z7706,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1235,(R (R u112 (R (R Z2501 u108 108) u111 111) 112) u128 128),Z4820⟩,⟨(R u71 Z322 71),(R u127 (R u95 Z1586 95) 127),(R u126 Z2803 126),Z5305⟩,⟨(R u80 Z577 80),Z1828,Z3357,Z5524⟩,⟨Z908,(R u119 (R u71 Z2022 71) 119),Z3737,(R Z5835 u120 120)⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1311 u30 30) u58 58),(R (R Z2585 u54 54) u58 58),Z4889⟩,⟨(R u71 Z370 71),(R u65 Z1703 65),(R (R Z2901 u54 54) u55 55),Z5347⟩,⟨Z657,Z1860,Z3451,(R Z5595 u120 120)⟩,⟨(R u84 Z1009 84),(R u121 Z2119 121),Z3805,(R Z6727 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1395,Z2649,Z4964⟩,⟨Z453,Z1755,(R u57 Z3020 57),(R Z5409 u120 120)⟩,⟨(R u80 Z801 80),(R Z1920 u69 69),Z3564,Z5648⟩,⟨Z1058,(R u107 Z2230 107),Z3866,Z6894⟩⟩,⟨⟨Z269,(R u95 Z1485 95),Z2683,Z5045⟩,⟨Z514,Z1794,(R u126 Z3209 126),Z5462⟩,⟨(R u65 Z854 65),Z1971,Z3649,Z5703⟩,⟨Z1124,(R (R Z2344 u111 111) u125 125),Z4749,Z7107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7798,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 Z1265 121),(R u121 Z2535 121),Z4827⟩,⟨(R u7 Z340 7),(R u95 (R u80 Z1635 80) 95),(R u126 Z2816 126),Z5316⟩,⟨Z609,Z1833,Z3384,(R Z5529 u120 120)⟩,⟨(R Z938 u20 20),(R Z2055 u48 48),Z3754,Z5858⟩⟩,⟨⟨(R u65 Z67 65),(R Z1336 u92 92),Z2607,Z4896⟩,⟨(R u65 Z415 65),Z1724,(R u57 Z2945 57),(R Z5360 u120 120)⟩,⟨(R u80 Z679 80),(R Z1869 u108 108),Z3498,Z5613⟩,⟨(R (R u84 Z1018 84) u92 92),(R u121 Z2126 121),Z3827,Z6861⟩⟩,⟨⟨(R Z165 u20 20),Z1401,(R u119 Z2658 119),Z4989⟩,⟨Z472,Z1760,(R u64 Z3076 64),(R Z5415 u120 120)⟩,⟨(R u80 (R Z805 u79 79) 80),Z1924,Z3570,Z5667⟩,⟨(R (R Z1073 u69 69) u87 87),(R (R (R (R u107 Z2240 107) u108 108) u111 111) u123 123),Z3990,(R Z6898 u111 111)⟩⟩,⟨⟨(R Z295 u69 69),(R u126 Z1533 126),(R u84 Z2702 84),(R Z5054 u120 120)⟩,⟨(R Z519 u43 43),(R u107 Z1808 107),(R u64 (R u62 Z3279 62) 64),Z5486⟩,⟨Z882,Z1977,Z3672,Z5745⟩,⟨(R u7 Z1132 7),(R u126 (R u112 Z2377 112) 126),Z4786,Z7122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z7150,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1198,(R u126 (R u112 Z2388 112) 126),Z4797⟩,⟨(R u7 Z309 7),(R u126 Z1542 126),(R (R (R Z2740 u54 54) u55 55) u61 61),Z5220⟩,⟨Z550,Z1821,Z3326,(R Z5503 u120 120)⟩,⟨(R u84 Z901 84),(R u7 Z1992 7),Z3707,(R Z5780 u120 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z7815 u111 111),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 Z1276 121),(R u121 Z2547 121),Z4847⟩,⟨(R u71 Z363 71),(R u1 Z1672 1),(R u127 (R u119 Z2865 119) 127),Z5325⟩,⟨Z635,Z1845,Z3422,Z5549⟩,⟨(R u84 Z997 84),(R u112 Z2074 112),Z3776,(R Z5869 u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1341,Z2613,Z4946⟩,⟨(R u65 Z427 65),Z1744,(R u121 Z2962 121),(R Z5379 u120 120)⟩,⟨(R u7 Z716 7),Z1879,Z3517,Z5630⟩,⟨Z1023,(R (R Z2161 u46 46) u58 58),Z3839,Z6885⟩⟩,⟨⟨Z189,Z1413,Z2669,Z5010⟩,⟨Z486,Z1765,(R Z3095 u58 58),Z5438⟩,⟨(R u65 Z840 65),(R (R Z1945 u46 46) u54 54),Z3596,Z5693⟩,⟨Z1082,Z2262,Z4461,Z6980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z7270,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u84 Z1220 84),(R (R (R Z2422 u43 43) u48 48) u63 63),(R Z4810 u120 120)⟩,⟨(R u7 Z316 7),Z1547,(R u119 Z2758 119),(R Z5274 u120 120)⟩,⟨Z566,Z1825,Z3352,(R Z5518 u120 120)⟩,⟨(R u84 Z905 84),(R u119 (R u71 Z2013 71) 119),Z3713,(R Z5825 u120 120)⟩⟩,⟨⟨(R u1 Z42 1),Z1282,Z2576,Z4866⟩,⟨(R u71 Z367 71),(R u65 Z1694 65),(R u64 Z2896 64),Z5341⟩,⟨(R (R Z649 u69 69) u79 79),Z1854,Z3430,Z5579⟩,⟨(R u84 Z1003 84),(R u121 (R u107 Z2112 107) 121),Z3783,Z6150⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u95 Z1379 95),Z2642,Z4953⟩,⟨Z436,Z1752,(R u126 (R u121 Z2996 121) 126),Z5403⟩,⟨(R u80 Z798 80),Z1905,Z3547,(R Z5644 u120 120)⟩,⟨Z1049,(R Z2186 u108 108),Z3860,Z6890⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z1472 u30 30) u61 61),Z2677,(R Z5033 u120 120)⟩,⟨Z490,(R Z1790 u43 43),(R u126 Z3206 126),(R Z5451 u120 120)⟩,⟨(R u65 Z849 65),Z1951,Z3644,(R Z5699 u120 120)⟩,⟨Z1103,(R (R Z2320 u46 46) u61 61),Z4738,Z7063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z7746 u92 92),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u57 Z1239 57),(R u57 Z2509 57),(R Z4823 u120 120)⟩,⟨(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),(R u127 (R u95 Z1592 95) 127),(R u126 Z2806 126),(R Z5310 u120 120)⟩,⟨(R u80 Z583 80),Z1829,Z3359,Z5526⟩,⟨Z909,Z2030,Z3738,(R Z5854 u120 120)⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1313 u30 30) u58 58),(R (R Z2586 u54 54) u58 58),(R Z4891 u120 120)⟩,⟨Z387,(R u65 Z1704 65),(R u57 Z2939 57),(R Z5349 u120 120)⟩,⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z1863,Z3454,Z5596⟩,⟨(R u84 Z1012 84),(R u121 (R u107 Z2121 107) 121),Z3806,(R Z6846 u92 92)⟩⟩,⟨⟨(R Z162 u20 20),Z1397,(R u119 Z2651 119),Z4977⟩,⟨Z456,Z1757,(R u57 Z3022 57),Z5410⟩,⟨(R u112 (R u80 Z802 80) 112),(R Z1921 u69 69),Z3566,(R Z5650 u120 120)⟩,⟨Z1067,(R (R (R (R u107 Z2236 107) u108 108) u111 111) u123 123),Z3868,Z6895⟩⟩,⟨⟨Z285,(R u95 Z1487 95),(R Z2689 u20 20),(R Z5048 u120 120)⟩,⟨(R Z515 u43 43),(R u107 Z1796 107),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z5470 u120 120)⟩,⟨(R u65 Z856 65),Z1974,Z3651,(R Z5705 u120 120)⟩,⟨Z1126,(R (R Z2345 u111 111) u125 125),Z4782,Z7112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7801,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 Z1268 121),(R u121 Z2538 121),Z4832⟩,⟨(R u7 Z341 7),(R u95 (R u80 Z1640 80) 95),(R u126 Z2818 126),Z5317⟩,⟨Z615,Z1834,Z3385,Z5530⟩,⟨(R Z940 u20 20),(R u112 Z2058 112),Z3756,(R Z5860 u120 120)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1337 u92 92),Z2608,Z4899⟩,⟨(R u65 Z418 65),Z1726,(R u57 Z2947 57),Z5361⟩,⟨(R u80 Z690 80),(R Z1870 u108 108),Z3501,(R Z5614 u120 120)⟩,⟨(R u84 Z1019 84),(R u121 Z2128 121),Z3829,Z6864⟩⟩,⟨⟨(R Z166 u20 20),Z1404,(R Z2663 u123 123),Z4997⟩,⟨Z476,Z1761,(R u64 Z3088 64),(R Z5428 u120 120)⟩,⟨Z811,Z1925,Z3589,(R Z5669 u120 120)⟩,⟨(R Z1074 u69 69),(R (R (R u107 Z2241 107) u111 111) u123 123),Z4002,Z6899⟩⟩,⟨⟨(R Z296 u69 69),(R u126 Z1535 126),(R u84 Z2707 84),Z5193⟩,⟨(R u107 Z529 107),Z1814,Z3318,(R Z5496 u120 120)⟩,⟨(R Z887 u20 20),(R u7 Z1981 7),Z3675,(R Z5747 u120 120)⟩,⟨(R u7 Z1135 7),(R u126 Z2380 126),Z4787,Z7126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z7158,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1203 u20 20),(R u126 (R u112 Z2390 112) 126),Z4800⟩,⟨(R u7 Z312 7),(R u126 Z1544 126),(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z5244 u120 120)⟩,⟨Z554,Z1822,Z3327,Z5504⟩,⟨(R u84 Z902 84),(R u7 Z1995 7),Z3708,Z5781⟩⟩,⟨⟨⟨Z35,Z7825,Z35,Z35⟩,(R u121 Z1277 121),(R u121 Z2548 121),Z4857⟩,⟨(R u71 Z364 71),(R u1 Z1674 1),(R u127 (R u119 Z2868 119) 127),(R Z5337 u120 120)⟩,⟨Z644,Z1847,Z3425,(R Z5574 u120 120)⟩,⟨(R u84 Z999 84),(R Z2079 u120 120),Z3778,Z6030⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1343,Z2623,(R Z4949 u120 120)⟩,⟨(R u65 Z428 65),Z1746,(R u121 Z2963 121),Z5380⟩,⟨(R u7 Z720 7),Z1894,Z3530,Z5638⟩,⟨Z1032,(R (R Z2162 u46 46) u58 58),Z3840,Z6887⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1447,Z2671,Z5015⟩,⟨Z487,(R Z1787 u43 43),(R (R (R (R Z3120 u92 92) u108 108) u123 123) u128 128),(R Z5440 u120 120)⟩,⟨(R u65 Z843 65),(R (R Z1948 u46 46) u54 54),Z3613,Z5694⟩,⟨Z1088,Z2295,Z4702,(R (R Z6997 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z7375,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z1225 84),(R (R Z2423 u43 43) u48 48),Z4811⟩,⟨(R u7 Z317 7),(R u95 Z1580 95),(R u119 Z2761 119),(R Z5300 u120 120)⟩,⟨(R u80 Z573 80),Z1826,Z3353,Z5519⟩,⟨(R u84 Z906 84),(R u71 Z2016 71),Z3715,(R Z5829 u120 120)⟩⟩,⟨⟨(R u1 Z45 1),Z1288,(R (R Z2581 u54 54) u58 58),(R Z4880 u120 120)⟩,⟨(R u80 (R u71 Z368 71) 80),(R u65 Z1695 65),Z2897,Z5342⟩,⟨(R (R Z651 u69 69) u79 79),Z1856,Z3443,Z5582⟩,⟨(R u84 Z1006 84),(R u121 Z2115 121),Z3794,Z6713⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u95 Z1384 95),(R u119 Z2645 119),Z4956⟩,⟨Z440,Z1753,(R u126 (R u121 Z2997 121) 126),(R Z5405 u120 120)⟩,⟨(R u112 (R u80 Z799 80) 112),Z1914,Z3550,Z5645⟩,⟨Z1054,Z2187,Z3861,(R Z6891 u92 92)⟩⟩,⟨⟨Z266,(R u95 Z1475 95),Z2678,Z5042⟩,⟨Z491,(R Z1791 u43 43),(R u126 Z3207 126),Z5452⟩,⟨(R u65 Z851 65),Z1957,Z3645,Z5700⟩,⟨Z1104,Z2330,Z4745,Z7089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7752 u92 92),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1242 57),(R u57 Z2512 57),Z4824⟩,⟨Z334,(R u95 (R (R Z1600 u79 79) u87 87) 95),(R u126 Z2807 126),Z5314⟩,⟨(R (R Z596 u92 92) u108 108),Z1830,Z3373,Z5527⟩,⟨Z910,Z2042,Z3739,Z5855⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1314 u30 30) u58 58),Z2590,Z4892⟩,⟨(R u1 Z389 1),Z1712,(R u57 Z2940 57),Z5350⟩,⟨(R (R Z677 u30 30) u46 46),(R Z1865 u108 108),Z3456,(R Z5605 u120 120)⟩,⟨(R u84 Z1015 84),(R u121 (R u107 Z2123 107) 121),Z3809,Z6856⟩⟩,⟨⟨Z163,Z1398,(R u119 Z2652 119),Z4987⟩,⟨Z459,Z1758,(R u57 Z3033 57),(R Z5412 u120 120)⟩,⟨(R u112 (R u80 Z803 80) 112),(R Z1922 u69 69),Z3568,(R Z5660 u120 120)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R (R (R u107 Z2238 107) u108 108) u111 111) u123 123),Z3875,Z6896⟩⟩,⟨⟨Z289,(R Z1498 u125 125),Z2695,Z5049⟩,⟨(R Z517 u43 43),(R u107 Z1799 107),(R u64 (R u62 Z3275 62) 64),Z5471⟩,⟨Z859,Z1975,Z3661,(R Z5714 u120 120)⟩,⟨Z1127,(R Z2346 u125 125),Z4784,Z7113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7803,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1270 121),(R u121 Z2541 121),(R Z4835 u120 120)⟩,⟨(R u7 Z344 7),Z1659,(R Z2821 u120 120),Z5321⟩,⟨Z618,Z1836,Z3386,(R Z5539 u120 120)⟩,⟨(R u84 Z947 84),(R u112 Z2061 112),Z3757,(R Z5863 u120 120)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1338 u92 92),Z2610,(R Z4901 u120 120)⟩,⟨(R u65 Z421 65),Z1729,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5370 u120 120)⟩,⟨(R u80 Z692 80),Z1871,Z3503,Z5615⟩,⟨(R (R u84 Z1020 84) u92 92),Z2136,Z3830,Z6867⟩⟩,⟨⟨(R u84 Z183 84),Z1406,Z2666,(R Z4999 u120 120)⟩,⟨Z478,Z1762,(R u64 Z3089 64),Z5429⟩,⟨(R u1 Z814 1),Z1928,Z3593,Z5670⟩,⟨(R (R Z1075 u69 69) u87 87),Z2256,Z4042,(R Z6913 u108 108)⟩⟩,⟨⟨(R Z297 u69 69),(R u126 Z1536 126),(R u84 Z2708 84),(R Z5205 u120 120)⟩,⟨(R u107 Z535 107),Z1818,Z3319,Z5497⟩,⟨(R u84 Z892 84),(R u7 Z1984 7),Z3677,(R Z5750 u120 120)⟩,⟨(R u7 Z1141 7),(R u126 Z2382 126),Z4788,(R (R Z7133 u92 92) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15757 ok15757)
