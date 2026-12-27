import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s43136 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162395) (lf 90117) (lf 90117)) (node (lf 1286173) (lf 119856968712216) (lf 1286173) (lf 1286173)) (node (lf 102816351084699) (lf 126457528238156) (lf 102816351084699) (lf 102816351084699)) (node (lf 14430036119) (lf 1044942875085275148) (lf 14430036119) (lf 14430036119))) (node (node (lf 79791760605864921497911300) (lf 3162443) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11476967587) (lf 1053928082765594652) (lf 11476967587) (lf 11476967587)) (node (lf 125907571875973) (lf 1026932873280389196) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181459523) (lf 891813891356016662) (lf 7181459523) (lf 7181459523))) (node (node (lf 2214731785) (lf 3375481) (lf 2214731785) (lf 2214731785)) (node (lf 129205167055019) (lf 128650914381864) (lf 129205167055019) (lf 129205167055019)) (node (lf 58829979623499) (lf 5682227753418909384712) (lf 58829979623499) (lf 58829979623499)) (node (lf 58830516477995) (lf 1044931881579446308) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 84022336846697872777953286) (lf 13691314252) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466419) (lf 8486529194683838267446) (lf 1466419) (lf 1466419)) (node (lf 62127843434569) (lf 7674701293364533772296) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023655) (lf 127557308973136) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1204359) (lf 3162407) (lf 1204359) (lf 1204359)) (node (lf 87971467575436) (lf 1035911485232824344) (lf 87971467575436) (lf 87971467575436)) (node (lf 12819325103) (lf 128657222615126) (lf 12819325103) (lf 12819325103)) (node (lf 117661972889752) (lf 6493974571253223391252) (lf 117661972889752) (lf 117661972889752))) (node (node (lf 1663115) (lf 3490133) (lf 1663115) (lf 1663115)) (node (lf 11611185315) (lf 900822184887795752) (lf 11611185315) (lf 11611185315)) (node (lf 56630687899719) (lf 117655798022230) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474425541) (lf 1071984264730230806) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 7674638256168252833928) (lf 83571943604235) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11068316686594672508964) (lf 125355869110316) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 8043708269824413548682) (lf 7453151213295266594824) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856929839) (lf 1044939578295173158) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7896026202252887867526) (lf 15301959780) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12349489316) (lf 7527172404258653405242) (lf 12349489316) (lf 12349489316)) (node (lf 941365585509941392) (lf 5903624713299868942348) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023647) (lf 1044957172897398858) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630618117) (lf 3391789) (lf 4630618117) (lf 4630618117)) (node (lf 12819112095) (lf 819740902141902876) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 15301738596) (lf 15235326147) (lf 15235326147)) (node (lf 122060489244826) (lf 127555698065428) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 7527046280383705464964) (lf 3490145) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 56628540203047) (lf 15301640232) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466154191170060422) (lf 1035953266674679908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777123) (lf 7674584212968361459744) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 7748434236364146507923) (lf 10470121500) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719399) (lf 8634112148975479734316) (lf 3288719399) (lf 3288719399)) (node (lf 112713566560397) (lf 7674539163777948139528) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317723467824) (lf 127555698245674) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10268893321) (lf 112159515148364) (lf 10268893321) (lf 10268893321)) (node (lf 11437512784544503480342) (lf 963872581281824826) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14698602707) (lf 7305586270103599759372) (lf 14698602707) (lf 14698602707)) (lf 3350935))) (node (node (node (lf 188423) (lf 3309887) (lf 188423) (lf 188423)) (node (lf 10625756950164884619280) (lf 10469965852) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 46734412128261) (lf 1026930672914923592) (lf 46734412128261) (lf 46734412128261)) (node (lf 14967070927) (lf 7010483406417541988374) (lf 14967070927) (lf 14967070927))) (node (node (lf 1433745) (lf 3244399) (lf 1433745) (lf 1433745)) (node (lf 26940786647049) (lf 1026937269984591912) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614601) (lf 127552745070604) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266394310) (lf 7305766425083811184672) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10537345173) (lf 11543830572) (lf 10537345173) (lf 10537345173)) (node (lf 12819226791) (lf 12214599734) (lf 12819226791) (lf 12819226791)) (node (lf 6375989319) (lf 7674593206973476683784) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 1044942877501194288) (lf 2023635) (lf 2023635))) (node (node (lf 85232590831888008332066826) (lf 900803493189976088) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651925142) (lf 102262635364410) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 6494001588452941152268) (lf 1761367) (lf 1761367)) (lf 3244303)))) (node (node (node (node (lf 155659) (lf 3293467) (lf 155659) (lf 155659)) (node (lf 15944730714125) (lf 10201464856) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816283967642) (lf 117661971955796) (lf 102816283967642) (lf 102816283967642)) (node (lf 118211661586583) (lf 8781587004781436207116) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 684626317392527492) (lf 3342667) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12013854883) (lf 900814488306286632) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182341) (lf 8634040113371674230868) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789603) (lf 1071957876451164182) (lf 15369789603) (lf 15369789603))) (node (node (lf 5436088337) (lf 3473785) (lf 5436088337) (lf 5436088337)) (node (lf 8633913991695816810634) (lf 8633895976193365557292) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99740291179273090748661770) (lf 7453115184498247565320) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962059) (lf 7674728330355460833316) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 87421443301523) (lf 14228185172) (lf 87421443301523) (lf 87421443301523)) (node (lf 1532083) (lf 100063612108854) (lf 1532083) (lf 1532083)) (node (lf 62128917192781) (lf 1044942874816839688) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577781943) (lf 7674737351848366751806) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335435) (lf 3309863) (lf 1335435) (lf 1335435)) (node (lf 2214846491) (lf 837755296490520604) (lf 2214846491) (lf 2214846491)) (node (lf 860289795624386718) (lf 125358956118106) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 52232909840411) (lf 8191075026037589147668) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 81000833945388945089052676) (lf 3359067) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15369347237) (lf 102261024309288) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821732469624815622) (lf 1026940568519573594) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 127558718603460) (lf 7231844337501482516506) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 1812127763) (lf 117656804573195) (lf 1812127763) (lf 1812127763)) (node (lf 11068316686594672459788) (lf 11543707692) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8634058124478159274122) (lf 8781316786604770230280) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503521126143398363182) (lf 7453376409769309945894) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 18143619768341) (lf 15704342535) (lf 18143619768341) (lf 18143619768341)) (node (lf 1499191) (lf 900822188109135930) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 6493920523659648335884) (lf 1728595) (lf 1728595)) (node (lf 1827007) (lf 1071984269562069086) (lf 1827007) (lf 1827007)))) (node (node (node (lf 10000343173) (lf 3244337) (lf 10000343173) (lf 10000343173)) (node (lf 14966579355) (lf 837755300114546716) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 15436021862) (lf 14161633475) (lf 14161633475)) (node (lf 1826911) (lf 1044942875622146068) (lf 1826911) (lf 1826911))) (node (node (lf 385041) (lf 3424613) (lf 385041) (lf 385041)) (node (lf 88859811120685952352403462) (lf 983080) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 128650914431082) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777095) (lf 1044926383752790048) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 46731190509573) (lf 100059182333963) (lf 46731190509573) (lf 46731190509573)) (node (lf 4228243499) (lf 102266795671606) (lf 4228243499) (lf 4228243499)) (node (lf 936861435992506508) (lf 828750301493461000) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1007735) (lf 1044943976610185258) (lf 1007735) (lf 1007735))) (node (node (lf 101715094446217) (lf 117656804655190) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015777091751) (lf 8634058113476532584506) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569875) (lf 6125012663782550487052) (lf 14698569875) (lf 14698569875)) (lf 3211529))) (node (node (node (lf 1237127) (lf 3178821) (lf 1237127) (lf 1237127)) (node (lf 725166411895472272) (lf 918820093944234012) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 97926681079912863791333380) (lf 109959216758856) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1004422578034032798) (lf 1044923084546768918) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1695883) (lf 3342703) (lf 1695883) (lf 1695883)) (node (lf 1400875) (lf 1026940568519524392) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 127554087198752) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266164902) (lf 7674737335355692335136) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14295441557) (lf 1053936879865249836) (lf 14295441557) (lf 14295441557)) (node (lf 1450033) (lf 12214730806) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 828759097586614280) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 1044949474571059248) (lf 1728691) (lf 1728691))) (node (node (lf 120407194837147) (lf 774702706844860440) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416630936) (lf 119860189937736) (lf 12416630936) (lf 12416630936)) (node (lf 65427317907527) (lf 7305676342096147333132) (lf 65427317907527) (lf 65427317907527)) (lf 3178773)))) (node (node (node (node (lf 548883) (lf 3490077) (lf 548883) (lf 548883)) (node (lf 33537050976269) (lf 8634031073187070640152) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094009373) (lf 126458065109076) (lf 4094009373) (lf 4094009373)) (node (lf 135804116066455) (lf 7674521155976508391444) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 900803498022609030) (lf 3490125) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8338730055520019054755) (lf 1053936877918584872) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670170696942895236) (lf 1026937269984690260) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772442819) (lf 7674728322658879438870) (lf 15772442819) (lf 15772442819))) (node (node (lf 11879456909) (lf 3375485) (lf 11879456909) (lf 11879456909)) (node (lf 26941055131685) (lf 837764096207568940) (lf 26941055131685) (lf 26941055131685)) (node (lf 129206509478091) (lf 5682263782215928414216) (lf 129206509478091) (lf 129206509478091)) (node (lf 130857656139978) (lf 7674638259462424887334) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 118208171548823) (lf 14362001419) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282388643) (lf 117660227125306) (lf 12282388643) (lf 12282388643)) (node (lf 101553310987325458780586000) (lf 1044946173351772168) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 206716307161204) (lf 1044943978355015748) (lf 206716307161204) (lf 206716307161204)))) (node (node (node (lf 1597603) (lf 3457321) (lf 1597603) (lf 1597603)) (node (lf 2080595991) (lf 94568469331996) (lf 2080595991) (lf 2080595991)) (node (lf 5570601027) (lf 14630715482) (lf 5570601027) (lf 5570601027)) (node (lf 12765696389844702937114) (lf 7305658332095684329492) (lf 12765696389844702937114) (lf 12765696389844702937114))) (node (node (lf 112710479126669) (lf 3490139) (lf 112710479126669) (lf 112710479126669)) (node (lf 1368103) (lf 102262098051112) (lf 1368103) (lf 1368103)) (node (lf 127007083520195) (lf 1035947769116541018) (lf 127007083520195) (lf 127007083520195)) (node (lf 127558718357668) (lf 1044928582373425178) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 10403094675) (lf 954846692946640920) (lf 10403094675) (lf 10403094675)) (node (lf 97318390243469) (lf 918828890037256236) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 828744803935240200) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943823) (lf 1044946175365038118) (lf 16040943823) (lf 16040943823))) (node (node (lf 1261021641035644936) (lf 1106032) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 34638307581975) (lf 918836586081779770) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704933395) (lf 7305577262904345001996) (lf 5704933395) (lf 5704933395)) (lf 16040845503))) (node (node (node (lf 11074117765) (lf 3391803) (lf 11074117765) (lf 11074117765)) (node (lf 8191210140627843104918) (lf 116558702215196) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 42336097181763) (lf 8043699260418551283784) (lf 42336097181763) (lf 42336097181763)) (node (lf 53332690001951) (lf 7674755343157132083220) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 385031) (lf 3408231) (lf 385031) (lf 385031)) (node (lf 819750800901554310) (lf 1035937872303685672) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1477224663142154308) (lf 101164197568520) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 128108608413863) (lf 7305703374689027883040) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10182981046450943836164) (lf 327691) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7449600047) (lf 837769592691966006) (lf 7449600047) (lf 7449600047)) (node (lf 1695823) (lf 8191075019440519381000) (lf 1695823) (lf 1695823)) (node (lf 1007715) (lf 882806693846089776) (lf 1007715) (lf 1007715))) (node (node (lf 10805780617) (lf 9060614240) (lf 10805780617) (lf 10805780617)) (node (lf 135802102669463) (lf 1035930175722487866) (lf 135802102669463) (lf 135802102669463)) (node (lf 1531287650685304852) (lf 7231817308207136849932) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3326217))) (node (node (node (lf 22541666164741) (lf 3211591) (lf 22541666164741) (lf 22541666164741)) (node (lf 88521156264080) (lf 8412697168098940895260) (lf 88521156264080) (lf 88521156264080)) (node (lf 117111747289283) (lf 963882478497087564) (lf 117111747289283) (lf 117111747289283)) (node (lf 193520556703776) (lf 7305658333195195957270) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1433759) (lf 3482023) (lf 1433759) (lf 1433759)) (node (lf 90068884532267570048622602) (lf 125351037239336) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13490495625) (lf 882802292242808880) (lf 13490495625) (lf 13490495625)) (node (lf 15638249700) (lf 828753601907441700) (lf 15638249700) (lf 15638249700))) (node (node (lf 7822122132367603810436) (lf 900822189384204346) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 91882494582086001678942224) (lf 918834387595395126) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14966972619) (lf 855785093397463048) (lf 14966972619) (lf 14966972619)) (node (lf 958549) (lf 891820490707484740) (lf 958549) (lf 958549))) (node (node (lf 102815008776339) (lf 7822257240352062128152) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638576115755) (lf 128656283091016) (lf 34638576115755) (lf 34638576115755)) (node (lf 12618104422856248672278) (lf 7305703363693911605260) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3293461)))) (node (node (node (node (lf 1138821) (lf 3277089) (lf 1138821) (lf 1138821)) (node (lf 88521223397517) (lf 981868289704280088) (lf 88521223397517) (lf 88521223397517)) (node (lf 1432179319744348190) (lf 119861129461846) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 14430052505) (lf 828747003763834900) (lf 14430052505) (lf 14430052505))) (node (node (lf 614411) (lf 3375445) (lf 614411) (lf 614411)) (node (lf 55528088969221) (lf 963870381587218472) (lf 55528088969221) (lf 55528088969221)) (node (lf 47833655337027) (lf 1035944470581657684) (lf 47833655337027) (lf 47833655337027)) (node (lf 1603345245797105732) (lf 7674755344256643710998) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 14026940553) (lf 3473789) (lf 14026940553) (lf 14026940553)) (node (lf 24741897609229) (lf 116559775957036) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410416439491) (lf 828743704423596040) (lf 120410416439491) (lf 120410416439491)) (node (lf 1071985919098699946) (lf 936849888703545382) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 118209782145171) (lf 1106016) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416606373) (lf 126456320278586) (lf 12416606373) (lf 12416606373)) (node (lf 114912858317001) (lf 1044957168468213768) (lf 114912858317001) (lf 114912858317001)) (node (lf 1007675) (lf 1044946177512521798) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1409359877) (lf 3244331) (lf 1409359877) (lf 1409359877)) (node (lf 6375596055) (lf 7527091322972686172188) (lf 6375596055) (lf 6375596055)) (node (lf 97322144410151951708749891) (lf 917600) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 122610245066907) (lf 7674638249566820237332) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 112711552835717) (lf 3342687) (lf 112711552835717) (lf 112711552835717)) (node (lf 56628003282983) (lf 14227767336) (lf 56628003282983) (lf 56628003282983)) (node (lf 127008023044291) (lf 1053968763756265568) (lf 127008023044291) (lf 127008023044291)) (node (lf 65427854647335) (lf 7305793443383040573466) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 12013723795) (lf 83572212826136) (lf 12013723795) (lf 12013723795)) (node (lf 95119165653132) (lf 981879284820557868) (lf 95119165653132) (lf 95119165653132)) (node (lf 1495237412451287052) (lf 8191029983444245594120) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1076488969238724782) (lf 828759099868315690) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 88520954929289) (lf 1138808) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437260579116744491030) (lf 8486457139288823463994) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14430150867) (lf 1044916486805815308) (lf 14430150867) (lf 14430150867)) (lf 3195139))) (node (node (node (lf 13221798021) (lf 3178813) (lf 13221798021) (lf 13221798021)) (node (lf 53328528777233) (lf 125354795368476) (lf 53328528777233) (lf 53328528777233)) (node (lf 46734412161093) (lf 954873080219074632) (lf 46734412161093) (lf 46734412161093)) (node (lf 12913148743045081579550) (lf 7305604289999667413014) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 81605370723245044590002182) (lf 3391851) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8486322024707295297670) (lf 1026932871938015272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147973) (lf 720652914045222924) (lf 128106595147973) (lf 128106595147973)) (node (lf 135805726941383) (lf 891813892027105312) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 117108257235091) (lf 126453166161960) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 112162400469046) (lf 16040468655) (lf 16040468655)) (node (lf 7449747535) (lf 1044925282630533128) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 127555698294832) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 702645107438092312) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 1026922977675739194) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916693) (lf 7305631306099873546252) (lf 14295916693) (lf 14295916693)) (lf 3260685))) (node (node (node (lf 40134926016521) (lf 3342663) (lf 40134926016521) (lf 40134926016521)) (node (lf 2886000675) (lf 8486529180390187106332) (lf 2886000675) (lf 2886000675)) (node (lf 125907840344261) (lf 981896876469731404) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778806307) (lf 7305703369191469744150) (lf 6778806307) (lf 6778806307))) (node (node (lf 1187857) (lf 3424627) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 125351842578472) (lf 102815948431523) (lf 102815948431523)) (node (lf 128107132035209) (lf 15570763899) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638233288) (lf 1044928583044513828) (lf 15638233288) (lf 15638233288))) (node (node (lf 47830836387863) (lf 13422878792) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879694508) (lf 8486466144289054965814) (lf 11879694508) (lf 11879694508)) (node (lf 16040845519) (lf 936849886690279432) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 127556637884486) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043492070650799079562) (lf 837753101628162072) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 94905178115550791936065562) (lf 117661435084876) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14967038151) (lf 127555697999884) (lf 14967038151) (lf 14967038151)) (lf 3277079))))) (node (node (node (node (node (lf 155653) (lf 3195163) (lf 155653) (lf 155653)) (node (lf 18143888236565) (lf 10201333784) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155454634) (lf 128656551526476) (lf 104466155454634) (lf 104466155454634)) (node (lf 16577650839) (lf 7674737324360576057356) (lf 16577650839) (lf 16577650839))) (node (node (lf 79791760605869320014209030) (lf 3195211) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12013838499) (lf 85769960947740) (lf 12013838499) (lf 12013838499)) (node (lf 125908377247941) (lf 1035940072535146572) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023779) (lf 936849887629803542) (lf 15504023779) (lf 15504023779))) (node (node (lf 3288473609) (lf 3408249) (lf 3288473609) (lf 3288473609)) (node (lf 129205167022243) (lf 8053981224) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829174300739) (lf 5903588682303826657288) (lf 58829174300739) (lf 58829174300739)) (node (lf 13355992209000575549514) (lf 891813892295540772) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 84023517438318590189256710) (lf 13690830859) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959873587) (lf 1026920778652483638) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192783) (lf 1044939576281907208) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023639) (lf 1071971072872398928) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1335431) (lf 3211559) (lf 1335431) (lf 1335431)) (node (lf 86321998758028) (lf 1053925883742339096) (lf 86321998758028) (lf 86321998758028)) (node (lf 12819325087) (lf 14362214486) (lf 12819325087) (lf 12819325087)) (node (lf 14362935448) (lf 828750302298767380) (lf 14362935448) (lf 14362935448))) (node (node (lf 1155085) (lf 3359063) (lf 1155085) (lf 1155085)) (node (lf 125905692565667) (lf 918836583665713192) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687883331) (lf 1026938370838528086) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108474425509) (lf 6125039693076896153626) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1204243) (lf 9060024331) (lf 1204243) (lf 1204243)) (node (lf 11068262641749675245580) (lf 126455380754476) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8634004080183119200394) (lf 7674512142180183867400) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856897071) (lf 7305793449980110340134) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7896026205551489900678) (lf 15435874311) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12349489300) (lf 8412616119798322495546) (lf 12349489300) (lf 12349489300)) (node (lf 114912791199888) (lf 6051198665889813790732) (lf 114912791199888) (lf 114912791199888)) (node (lf 2023615) (lf 1071984268219891786) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630683653) (lf 3457325) (lf 4630683653) (lf 4630683653)) (node (lf 14966595743) (lf 102265050841116) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 15301804132) (lf 13624729795) (lf 13624729795)) (node (lf 122060489179290) (lf 7305793440084505690132) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 7527046286980775231620) (lf 3514795) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 88858040197222780681601030) (lf 15435874344) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466157489772093574) (lf 1053967665184194660) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108608643271) (lf 828753601639006240) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1220629) (lf 900805696709787676) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 1035922480349102124) (lf 4228259887) (lf 4228259887)) (node (lf 114912724033677) (lf 6051252706886319079432) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007733) (lf 1044942877098541098) (lf 1007733) (lf 1007733))) (node (node (lf 12416393367) (lf 963886877818667092) (lf 12416393367) (lf 12416393367)) (node (lf 105015777091763) (lf 963872582892437562) (lf 105015777091763) (lf 105015777091763)) (node (lf 14430134467) (lf 7453160222693544607756) (lf 14430134467) (lf 14430134467)) (lf 3482023))) (node (node (node (lf 319495) (lf 3350935) (lf 319495) (lf 319495)) (node (lf 88521357631641) (lf 7896125283639350624284) (lf 88521357631641) (lf 88521357631641)) (node (lf 55530505150469) (lf 109959216627784) (lf 55530505150469) (lf 55530505150469)) (node (lf 14967070879) (lf 7305631311597431685142) (lf 14967070879) (lf 14967070879))) (node (node (lf 1695889) (lf 3260783) (lf 1695889) (lf 1695889)) (node (lf 1333091880732508196) (lf 116556286296104) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 15638012103) (lf 936830094205911060) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266394278) (lf 7305793446681575456800) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 117108525703317) (lf 11543085067) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 125356540198966) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 1044926382142177288) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 7453376415266868084784) (lf 2023603) (lf 2023603))) (node (node (lf 85232590957989897410068490) (lf 1026904284635398168) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076626847213796245654) (lf 112163608428616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641470535) (lf 7305658327697637818380) (lf 52232641470535) (lf 52232641470535)) (lf 3260687)))) (node (node (node (node (lf 286731) (lf 3326235) (lf 286731) (lf 286731)) (node (lf 33537051025429) (lf 10201530392) (lf 33537051025429) (lf 33537051025429)) (node (lf 855786745484361882) (lf 119860995244116) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 135804653068487) (lf 6493929535256949604372) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 7379382255801213173892) (lf 3375437) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15235080355) (lf 918828887084204072) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172896167502018) (lf 963886876543598676) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772475619) (lf 7674701301061115166742) (lf 15772475619) (lf 15772475619))) (node (node (lf 5436219409) (lf 3506553) (lf 5436219409) (lf 5436219409)) (node (lf 8633913990596238000266) (lf 819749698234925100) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99740291233317385855918090) (lf 7674476113383164837896) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411962027) (lf 7674737337554715590692) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 100615582834835) (lf 14227767307) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466531) (lf 109963645616186) (lf 1466531) (lf 1466531)) (node (lf 62128917192777) (lf 7674737322161552801800) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577650871) (lf 1044949475510583358) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597579) (lf 3326247) (lf 1597579) (lf 1597579)) (node (lf 2214846487) (lf 10469310492) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 126458467762266) (lf 1597507) (lf 1597507)) (node (lf 50033349713947) (lf 1044923084412551188) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 81000834017446539126980612) (lf 3391835) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125905692565637) (lf 1026922976333217832) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768226848774) (lf 1035947767908532314) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 127558718603428) (lf 7305631313796454940698) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 3422740499) (lf 9060483083) (lf 3422740499) (lf 3422740499)) (node (lf 97318390292645) (lf 8633977040986658373676) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 5903633718300100444168) (lf 1679437) (lf 1679437)) (node (lf 13503516619794991923246) (lf 7674737338654227218470) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 13745439023113) (lf 15704580202) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307680295) (lf 8043699252721969889338) (lf 34638307680295) (lf 34638307680295)) (node (lf 5839167571) (lf 828743704692031500) (lf 5839167571) (lf 5839167571)) (lf 16577847519))) (node (node (node (lf 11074084997) (lf 3309873) (lf 11074084997) (lf 11074084997)) (node (lf 12819095703) (lf 837755300651417628) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 15704391786) (lf 15235375299) (lf 15235375299)) (node (lf 53332690034775) (lf 7453376399873705295892) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 647185) (lf 3457381) (lf 647185) (lf 647185)) (node (lf 127005338427555) (lf 963880277192015912) (lf 127005338427555) (lf 127005338427555)) (node (lf 40136939708425) (lf 666607519493423112) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407277777063) (lf 7305676353091263610912) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10182728842672787832836) (lf 102263909990440) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7449468971) (lf 7527109351664846848054) (lf 7449468971) (lf 7449468971)) (node (lf 114362968260748) (lf 7231844327605877866504) (lf 114362968260748) (lf 114362968260748)) (node (lf 974947) (lf 1044957170749915178) (lf 974947) (lf 974947))) (node (node (lf 10268876937) (lf 117657073287254) (lf 10268876937) (lf 10268876937)) (node (lf 105015777091735) (lf 981886980865081402) (lf 105015777091735) (lf 105015777091735)) (node (lf 8043744303020015894674) (lf 6272586616372495335436) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3227913))) (node (node (node (lf 1368199) (lf 3195205) (lf 1368199) (lf 1368199)) (node (lf 88521290514584) (lf 954848890963263516) (lf 88521290514584) (lf 88521290514584)) (node (lf 112713432342723) (lf 8412670172889455689804) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332689952801) (lf 8781370837496880168982) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1302663) (lf 3408241) (lf 1302663) (lf 1302663)) (node (lf 58827831877675) (lf 1053962166686400552) (lf 58827831877675) (lf 58827831877675)) (node (lf 128107132035269) (lf 127554087247904) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870067985174806694) (lf 1044943975939096608) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10537312389) (lf 12214919222) (lf 10537312389) (lf 10537312389)) (node (lf 62125695688745) (lf 12214796342) (lf 62125695688745) (lf 62125695688745)) (node (lf 14966989007) (lf 7231916385199915925512) (lf 14966989007) (lf 14966989007)) (node (lf 135255098540210) (lf 936853188446388286) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 102814874558611) (lf 100065759117336) (lf 102814874558611) (lf 102814874558611)) (node (lf 1531963) (lf 13422559304) (lf 1531963) (lf 1531963)) (node (lf 52232641372183) (lf 7453250294686092181516) (lf 52232641372183) (lf 52232641372183)) (lf 3195157)))) (node (node (node (node (lf 548899) (lf 3178785) (lf 548899) (lf 548899)) (node (lf 10478020867438799962132) (lf 8412679151501408124952) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1423171021246398492) (lf 128657088397396) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 9076798001593970114710) (lf 8191029990041315360788) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 106507) (lf 3178833) (lf 106507) (lf 106507)) (node (lf 1351717) (lf 94566053412904) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 1053958868151566420) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442787) (lf 1044942875756363798) (lf 15772442787) (lf 15772442787))) (node (node (lf 14026940557) (lf 3391869) (lf 14026940557) (lf 14026940557)) (node (lf 33538393350187) (lf 837764096744439852) (lf 33538393350187) (lf 33538393350187)) (node (lf 120410282221763) (lf 5903624711100845686792) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857656139946) (lf 8191147093527231856678) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 118209782161559) (lf 14362435670) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388627) (lf 119859250413626) (lf 12282388627) (lf 12282388627)) (node (lf 101553901283135817486237712) (lf 8191291192222633558024) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 25233924212) (lf 1044946177378304068) (lf 25233924212) (lf 25233924212)))) (node (node (node (lf 7158066364012550996100) (lf 3522857) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228112411) (lf 774704905331245084) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 15301640288) (lf 5033746499) (lf 5033746499)) (node (lf 12765696388194831515674) (lf 7674593213570546450452) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 112711552868493) (lf 3162463) (lf 112711552868493) (lf 112711552868493)) (node (lf 30239321546787) (lf 102262634922024) (lf 30239321546787) (lf 30239321546787)) (node (lf 118211393167559) (lf 1053962167626055770) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 7305703371390492999706) (lf 1892455) (lf 1892455))) (node (node (lf 12013707411) (lf 963853892201398296) (lf 12013707411) (lf 12013707411)) (node (lf 792728653582860428) (lf 954857685445673004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388872717) (lf 7231799291609604079624) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943791) (lf 8191291208715307974694) (lf 16040943791) (lf 16040943791))) (node (node (lf 84122774184073) (lf 983047) (lf 84122774184073) (lf 84122774184073)) (node (lf 65425170161703) (lf 918836586618650682) (lf 65425170161703) (lf 65425170161703)) (node (lf 6107619411) (lf 7453151215494289850380) (lf 6107619411) (lf 6107619411)) (lf 135255903944894))) (node (node (node (lf 13221601413) (lf 3440955) (lf 13221601413) (lf 13221601413)) (node (lf 1318945) (lf 117658213859356) (lf 1318945) (lf 1318945)) (node (lf 46734412128323) (lf 8412634141893413404744) (lf 46734412128323) (lf 46734412128323)) (node (lf 105784551419033653416149022) (lf 1044949472692011028) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 385055) (lf 3424615) (lf 385055) (lf 385055)) (node (lf 1035923583015338118) (lf 1053952271081603112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1477224663142137864) (lf 127552476635144) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 131407143526599) (lf 7674638256163890004000) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10182981046451145187332) (lf 109955994943499) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11879702699) (lf 8412553067204515938358) (lf 11879702699) (lf 11879702699)) (node (lf 5436465227) (lf 1044923083607244808) (lf 5436465227) (lf 5436465227)) (node (lf 1007699) (lf 891813893100847152) (lf 1007699) (lf 1007699))) (node (node (lf 12416458905) (lf 9060679776) (lf 12416458905) (lf 12416458905)) (node (lf 105015642841255) (lf 102262635233338) (lf 105015642841255) (lf 105015642841255)) (node (lf 12544308434414017740820) (lf 7305604284502109274124) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3178765))) (node (node (node (lf 40133852209157) (lf 3227975) (lf 40133852209157) (lf 40133852209157)) (node (lf 1335331) (lf 981870488727535644) (lf 1335331) (lf 1335331)) (node (lf 125907840311491) (lf 8412697194487219961932) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 7674593214670058078230) (lf 1859683) (lf 1859683))) (node (node (lf 1695903) (lf 3506545) (lf 1695903) (lf 1695903)) (node (lf 90068884532267569981440010) (lf 126450683084840) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128106595131529) (lf 936845487368699952) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542600) (lf 7305658340891777351716) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1237015) (lf 981886982677020730) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795126800) (lf 8486457137089800208438) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040714443) (lf 882806691161735176) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 936856486981271620) (lf 2023543) (lf 2023543))) (node (node (lf 120409073901723) (lf 8412553050711841521688) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576050203) (lf 13422690376) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967038163) (lf 7674638245168773726220) (lf 14967038163) (lf 14967038163)) (lf 3162391)))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 1204357) (lf 1204357)) (node (lf 86322065875085) (lf 1026904284635856920) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732412989545260630046) (lf 14362083414) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14295834777) (lf 7231817312605183361044) (lf 14295834777) (lf 14295834777))) (node (node (lf 1155211) (lf 3391829) (lf 1155211) (lf 1155211)) (node (lf 10773096719422698307588) (lf 100063074762792) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 56629748359235) (lf 1053958869091172436) (lf 56629748359235) (lf 56629748359235)) (node (lf 1603345245797105700) (lf 8191291199919214952470) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 11879587985) (lf 3506557) (lf 11879587985) (lf 11879587985)) (node (lf 33538393350181) (lf 117659287601196) (lf 33538393350181) (lf 33538393350181)) (node (lf 129206509461699) (lf 7010429355525432049672) (lf 129206509461699) (lf 129206509461699)) (node (lf 1957999) (lf 999900283486847014) (lf 1957999) (lf 1957999))) (node (node (lf 118209782210711) (lf 15301640199) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416606357) (lf 128655343566906) (lf 12416606357) (lf 12416606357)) (node (lf 114912724066449) (lf 1071984263790706696) (lf 114912724066449) (lf 114912724066449)) (node (lf 1007677) (lf 1044949476047454278) (lf 1007677) (lf 1007677)))) (node (node (node (lf 2483101701) (lf 3260715) (lf 2483101701) (lf 2483101701)) (node (lf 6375858207) (lf 7822239228152575868956) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 983136) (lf 13356277955) (lf 13356277955)) (node (lf 122610245001371) (lf 1044931880505704468) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 112711552966797) (lf 3375457) (lf 112711552966797) (lf 112711552966797)) (node (lf 56628540153895) (lf 14362001448) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023109831) (lf 126451891093600) (lf 127008023109831) (lf 127008023109831)) (node (lf 13208400242012121219142) (lf 7453376403172240179226) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 14161207443) (lf 10469212167) (lf 14161207443) (lf 14161207443)) (node (lf 96768634421388) (lf 1053936877919010860) (lf 96768634421388) (lf 96768634421388)) (node (lf 1495239061920055308) (lf 1044917586049024008) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129856716849) (lf 7305703380186586021930) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 101715631349911) (lf 918844284475113544) (lf 101715631349911) (lf 101715631349911)) (node (lf 11437512784544503578662) (lf 8634031091878768312378) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698586323) (lf 8781316788803793485836) (lf 14698586323) (lf 14698586323)) (lf 3227907))) (node (node (node (lf 7231862348606289805445) (lf 3162431) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 53328528744465) (lf 126454307012636) (lf 53328528744465) (lf 53328528744465)) (node (lf 55530505183301) (lf 8412679177889687191624) (lf 55530505183301) (lf 55530505183301)) (node (lf 122610245099727) (lf 1044919786011836438) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1187979) (lf 3441003) (lf 1187979) (lf 1187979)) (node (lf 26940786663461) (lf 112157702848552) (lf 26940786663461) (lf 26940786663461)) (node (lf 110514274869385) (lf 720652914447876108) (lf 110514274869385) (lf 110514274869385)) (node (lf 135805726941351) (lf 936849888300892192) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10537312403) (lf 128652189450280) (lf 10537312403) (lf 10537312403)) (node (lf 11745452199) (lf 116560447045686) (lf 11745452199) (lf 11745452199)) (node (lf 5302214727) (lf 828753600028393480) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 7305766433879904206896) (lf 679987) (lf 679987))) (node (node (lf 50031738724379) (lf 85772107743256) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802505322663) (lf 8634112156672061128762) (lf 135802505322663) (lf 135802505322663)) (node (lf 117112149942421) (lf 7674566187574735667212) (lf 117112149942421) (lf 117112149942421)) (lf 3293453))) (node (node (node (lf 40134926082057) (lf 3408201) (lf 40134926082057) (lf 40134926082057)) (node (lf 3422871587) (lf 1026906484464451612) (lf 3422871587) (lf 3422871587)) (node (lf 112713432342661) (lf 981896877006602316) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181492323) (lf 7674638250666331865110) (lf 7181492323) (lf 7181492323))) (node (node (lf 1140957193) (lf 3473779) (lf 1140957193) (lf 1140957193)) (node (lf 129204227498147) (lf 125352379449384) (lf 129204227498147) (lf 129204227498147)) (node (lf 15638012041) (lf 127556503167044) (lf 15638012041) (lf 15638012041)) (node (lf 1925227) (lf 828759099465662500) (lf 1925227) (lf 1925227))) (node (node (lf 47832447000599) (lf 13422362635) (lf 47832447000599) (lf 47832447000599)) (node (lf 97318457409680) (lf 963870383869182006) (lf 97318457409680) (lf 97318457409680)) (node (lf 8781650092566125297862) (lf 999900281473581064) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986798679) (lf 936859785516154954) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043618172539944263818) (lf 109961363914776) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911276715) (lf 119860458373196) (lf 105015911276715) (lf 105015911276715)) (node (lf 16577716439) (lf 7305766414088694906892) (lf 16577716439) (lf 16577716439)) (lf 3293463))))) (node (node (node (node (node (lf 286725) (lf 3244315) (lf 286725) (lf 286725)) (node (lf 18143888236557) (lf 125354526933016) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155454618) (lf 13691125836) (lf 104466155454618) (lf 104466155454618)) (node (lf 122609976631495) (lf 8191291194421656813580) (lf 122609976631495) (lf 122609976631495))) (node (node (lf 110511187370117) (lf 3244363) (lf 110511187370117) (lf 110511187370117)) (node (lf 15235063971) (lf 837764092583575592) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289221) (lf 112158240014412) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772459235) (lf 999900282413105174) (lf 15772459235) (lf 15772459235))) (node (node (lf 5435957257) (lf 3424633) (lf 5435957257) (lf 5435957257)) (node (lf 6862972516324592599178) (lf 100067101294636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829979607107) (lf 828739306377019400) (lf 58829979607107) (lf 58829979607107)) (node (lf 13355992209000575549482) (lf 936849888569327652) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 84023517546408279848181766) (lf 13691347020) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691405331) (lf 1035927977370370102) (lf 3691405331) (lf 3691405331)) (node (lf 53331750395977) (lf 7453367386077380771848) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023607) (lf 127558248497246) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1597575) (lf 3227943) (lf 1597575) (lf 1597575)) (node (lf 87971467526284) (lf 83570937692184) (lf 87971467526284) (lf 87971467526284)) (node (lf 12819292335) (lf 14362280022) (lf 12819292335) (lf 12819292335)) (node (lf 14228717720) (lf 7231844334202947633172) (lf 14228717720) (lf 14228717720))) (node (node (lf 42334217805837) (lf 3408215) (lf 42334217805837) (lf 42334217805837)) (node (lf 15369281699) (lf 954865381221548072) (lf 15369281699) (lf 15369281699)) (node (lf 98530627489893313900199942) (lf 1035945570093285462) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 125909316706469) (lf 828750302701420570) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1543675923) (lf 1105931) (lf 1543675923) (lf 1543675923)) (node (lf 11068316686594672508940) (lf 128654404042796) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8634058124478226456714) (lf 8191020976244990836744) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 110620845065368920025317422) (lf 7674728331454972461094) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7896026205551422750854) (lf 15436144742) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11946721428) (lf 8633977048683239768122) (lf 11946721428) (lf 11946721428)) (node (lf 114912791167120) (lf 6124985642184786214924) (lf 114912791167120) (lf 114912791167120)) (node (lf 1958111) (lf 1044957173300052048) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630814725) (lf 3522861) (lf 4630814725) (lf 4630814725)) (node (lf 10671579287) (lf 7527109337371195686940) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 128658296356966) (lf 14161600707) (lf 14161600707)) (node (lf 120410617757850) (lf 7453367392674450538516) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 139275) (lf 3375461) (lf 139275) (lf 139275)) (node (lf 88859811084653856798556166) (lf 15704342568) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489704943750) (lf 125352379547748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608643239) (lf 7305658338692754096160) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 46731190509587) (lf 1026906483658555403) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449485359) (lf 1053936878858616876) (lf 7449485359) (lf 7449485359)) (node (lf 114362968260804) (lf 6125039683181291503624) (lf 114362968260804) (lf 114362968260804)) (node (lf 958563) (lf 7453376411968333201450) (lf 958563) (lf 958563))) (node (node (lf 88520954912905) (lf 116557293027412) (lf 88520954912905) (lf 88520954912905)) (node (lf 101717107957927) (lf 981886979791339578) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134419) (lf 7674521151578461880332) (lf 14430134419) (lf 14430134419)) (lf 3514795))) (node (node (node (lf 581639) (lf 3547567) (lf 581639) (lf 581639)) (node (lf 88521223381137) (lf 8412634117704157593628) (lf 88521223381137) (lf 88521223381137)) (node (lf 55531042021381) (lf 1026930673720262728) (lf 55531042021381) (lf 55531042021381)) (node (lf 14967038159) (lf 7674566193072293806102) (lf 14967038159) (lf 14967038159))) (node (node (lf 1302667) (lf 3285391) (lf 1302667) (lf 1302667)) (node (lf 1333088032240467976) (lf 117655261069352) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 13490512009) (lf 936830094608564244) (lf 13490512009) (lf 13490512009)) (node (lf 8781695141208057757862) (lf 7674728328156437577760) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10268876933) (lf 11543863340) (lf 10268876933) (lf 10268876933)) (node (lf 16040583343) (lf 126456051843126) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 7674611221371986198536) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 7674737344151785357360) (lf 1859795) (lf 1859795))) (node (node (lf 87421711769747) (lf 83570937102360) (lf 87421711769747) (lf 87421711769747)) (node (lf 9076653868811560468630) (lf 116561655005256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232641470487) (lf 7674593209172499939340) (lf 52232641470487) (lf 52232641470487)) (lf 3293455)))) (node (node (node (node (lf 548875) (lf 3391773) (lf 548875) (lf 548875)) (node (lf 18143888187405) (lf 8633995044390051610648) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094124077) (lf 14227865684) (lf 4094124077) (lf 4094124077)) (node (lf 122609976533143) (lf 828744804740546580) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 900799099506311300) (lf 3391821) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12013887651) (lf 954857684640038952) (lf 12013887651) (lf 12013887651)) (node (lf 7822338331541218279556) (lf 8634058127770183745620) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007363) (lf 7305793441184017317910) (lf 15504007363) (lf 15504007363))) (node (node (lf 9731940489) (lf 3187075) (lf 9731940489) (lf 9731940489)) (node (lf 8633913991695749628042) (lf 102266124582956) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99740291233317385788735498) (lf 1044912088490803208) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411765419) (lf 828759099599880230) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 118207768879251) (lf 14228217940) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466515) (lf 112162668904506) (lf 1466515) (lf 1466515)) (node (lf 62127843385361) (lf 1044943974328483848) (lf 62127843385361) (lf 62127843385361)) (node (lf 206716307161204) (lf 7674737355146901635140) (lf 206716307161204) (lf 206716307161204)))) (node (node (node (lf 1335443) (lf 3375401) (lf 1335443) (lf 1335443)) (node (lf 4228128799) (lf 1026906483658653724) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 128657491050586) (lf 4765294659) (lf 4765294659)) (node (lf 12765696389844703002698) (lf 7305649324896429572116) (lf 12765696389844703002698) (lf 12765696389844703002698))) (node (node (lf 112709673787525) (lf 3440987) (lf 112709673787525) (lf 112709673787525)) (node (lf 15369281669) (lf 1035930175722176552) (lf 15369281669) (lf 15369281669)) (node (lf 98531217821735768159698950) (lf 119854821277786) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1044961022799544484) (lf 1044923084815204378) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 5570224147) (lf 83571943735320) (lf 5570224147) (lf 5570224147)) (node (lf 97318390292621) (lf 900814491527741484) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 6124994647185017716744) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943847) (lf 1044943976341749798) (lf 16040943847) (lf 16040943847))) (node (node (lf 18143619768329) (lf 15704342539) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307680279) (lf 918836585008037946) (lf 34638307680279) (lf 34638307680279)) (node (lf 6107603027) (lf 7010429357724455305228) (lf 6107603027) (lf 6107603027)) (lf 16577847487))) (node (node (node (lf 13221568645) (lf 3359031) (lf 13221568645) (lf 13221568645)) (node (lf 14966579351) (lf 109961632350236) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 15704457322) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690034767) (lf 7674737328758622568468) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 253963) (lf 3506533) (lf 253963) (lf 253963)) (node (lf 127005875298467) (lf 981894675969933352) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453641) (lf 666607519896076296) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805324288199) (lf 1044928582776078368) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 83418980732527781374738436) (lf 327687) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243495) (lf 7822257256844736544822) (lf 4228243495) (lf 4228243495)) (node (lf 112713499443340) (lf 7305631303900850290696) (lf 112713499443340) (lf 112713499443340)) (node (lf 974931) (lf 1071984266072408106) (lf 974931) (lf 974931))) (node (node (lf 12416393365) (lf 125353386082400) (lf 12416393365) (lf 12416393365)) (node (lf 101717107859607) (lf 981886981401952314) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 828747003226963980) (lf 1744981) (lf 1744981)) (lf 3260681))) (node (node (node (lf 1630343) (lf 3227973) (lf 1630343) (lf 1630343)) (node (lf 88521290514576) (lf 8412679153700431380508) (lf 88521290514576) (lf 88521290514576)) (node (lf 117111478853827) (lf 8634031101774372962380) (lf 117111478853827) (lf 117111478853827)) (node (lf 193520556818512) (lf 7674584207470803320854) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1433735) (lf 3441009) (lf 1433735) (lf 1433735)) (node (lf 90067113590792198824411146) (lf 119854284357672) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455598217) (lf 792724801734443046) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608659657) (lf 7674755349754201849888) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14295474325) (lf 12483354682) (lf 14295474325) (lf 14295474325)) (node (lf 62125695672361) (lf 900819987475267638) (lf 62125695672361) (lf 62125695672361)) (node (lf 16040730831) (lf 7674638242969750470664) (lf 16040730831) (lf 16040730831)) (node (lf 991349) (lf 999903583229689918) (lf 991349) (lf 991349))) (node (node (lf 120407060603027) (lf 102264782405656) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638710399003) (lf 125357748158536) (lf 34638710399003) (lf 34638710399003)) (node (lf 65426780905495) (lf 1044928581433901068) (lf 65426780905495) (lf 65426780905495)) (lf 3227925)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10478020867438799912972) (lf 8412697165899917639704) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1564735) (lf 14227996756) (lf 1564735) (lf 1564735)) (node (lf 14430150857) (lf 1044917586854330388) (lf 14430150857) (lf 14430150857))) (node (node (lf 221195) (lf 3244369) (lf 221195) (lf 221195)) (node (lf 55528088969251) (lf 837769590141796392) (lf 55528088969251) (lf 55528088969251)) (node (lf 8412670172896167501956) (lf 116556286394452) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8634112179769926238370) (lf 7674737329858134196246) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10805715081) (lf 3416479) (lf 10805715081) (lf 10805715081)) (node (lf 26941055131661) (lf 109962706092076) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206375243971) (lf 6124985639985762959368) (lf 129206375243971) (lf 129206375243971)) (node (lf 130857655943338) (lf 1044931881713664038) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 100615985488019) (lf 14630838362) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550824099) (lf 12483035194) (lf 12550824099) (lf 12550824099)) (node (lf 101553901350691461298487312) (lf 1044949471886704648) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1007723) (lf 1044949475913236548) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1089541) (lf 3162411) (lf 1089541) (lf 1089541)) (node (lf 6375596059) (lf 774704905868115996) (lf 6375596059) (lf 6375596059)) (node (lf 5570617411) (lf 15435874400) (lf 5570617411) (lf 5570617411)) (node (lf 104576584825607806998102042) (lf 1044926382947483668) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 95118293049477) (lf 3277151) (lf 95118293049477) (lf 95118293049477)) (node (lf 56627600613411) (lf 13422362664) (lf 56627600613411) (lf 56627600613411)) (node (lf 127007486189767) (lf 119854821408858) (lf 127007486189767) (lf 127007486189767)) (node (lf 56631493189671) (lf 936849887898239002) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 14161191059) (lf 83571944194072) (lf 14161191059) (lf 14161191059)) (node (lf 96768634470564) (lf 954857687056285740) (lf 96768634470564) (lf 96768634470564)) (node (lf 1495239061920104516) (lf 7305586267904576503816) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16040911055) (lf 1044949473899970598) (lf 16040911055) (lf 16040911055))) (node (node (lf 101715094462613) (lf 1106040) (lf 101715094462613) (lf 101715094462613)) (node (lf 65425170161687) (lf 8043735281518988918842) (lf 65425170161687) (lf 65425170161687)) (node (lf 5839151171) (lf 7674512144379207122956) (lf 5839151171) (lf 5839151171)) (lf 3162371))) (node (node (node (lf 11074183301) (lf 3506491) (lf 11074183301) (lf 11074183301)) (node (lf 53328528793629) (lf 119857237147676) (lf 53328528793629) (lf 53328528793629)) (node (lf 55530505150531) (lf 918844283200045128) (lf 55530505150531) (lf 55530505150531)) (node (lf 12913153249393756454942) (lf 5903651740395191353366) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 647199) (lf 3457383) (lf 647199) (lf 647199)) (node (lf 1035927981061849222) (lf 109959216431144) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614661) (lf 666609718516678668) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143526567) (lf 1044931881311010848) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 86321931657363) (lf 117656804573224) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 837769594302578742) (lf 11879702695) (lf 11879702695)) (node (lf 5436465223) (lf 828752500516749320) (lf 5436465223) (lf 5436465223)) (node (lf 1007667) (lf 936849889374634032) (lf 1007667) (lf 1007667))) (node (node (lf 12416393353) (lf 125352379449351) (lf 12416393353) (lf 12416393353)) (node (lf 105015642841239) (lf 8634103149472806371386) (lf 105015642841239) (lf 105015642841239)) (node (lf 1531287650685190164) (lf 6125039685380314759180) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3195149))) (node (node (node (lf 40134925950981) (lf 3260743) (lf 40134925950981) (lf 40134925950981)) (node (lf 2617548835) (lf 1026906483659112476) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 8486484170782192386124) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 1044926383081701398) (lf 6913040483) (lf 6913040483))) (node (node (lf 1695919) (lf 3359091) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 7516979240) (lf 102816082665643) (lf 102816082665643)) (node (lf 15638077641) (lf 127555160989744) (lf 15638077641) (lf 15638077641)) (node (lf 128108541542600) (lf 7674593222366639472676) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 30238247673875) (lf 1053944576715079738) (lf 30238247673875) (lf 30238247673875)) (node (lf 11216124826914795094032) (lf 954863184614424630) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14966972615) (lf 891813890416492552) (lf 14966972615) (lf 14966972615)) (node (lf 8121147495) (lf 127556503666756) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073868947) (lf 8486340027006813945880) (lf 120409073868947) (lf 120409073868947)) (node (lf 32439015923739) (lf 13422755912) (lf 32439015923739) (lf 32439015923739)) (node (lf 14430134471) (lf 1044931879968833548) (lf 14430134471) (lf 14430134471)) (lf 3211543)))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 1335429) (lf 1335429)) (node (lf 720662262378037388) (lf 8634103130781108699160) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911309471) (lf 125358687682646) (lf 105015911309471) (lf 105015911309471)) (node (lf 14363033800) (lf 7305604288900155785236) (lf 14363033800) (lf 14363033800))) (node (node (lf 1269899) (lf 3424597) (lf 1269899) (lf 1269899)) (node (lf 88255274378863047984037892) (lf 100063611633704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 47834058006599) (lf 116556286525524) (lf 47834058006599) (lf 47834058006599)) (node (lf 13134604253569890156580) (lf 1044949472826228758) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 14027071633) (lf 3539325) (lf 14027071633) (lf 14027071633)) (node (lf 26941055082509) (lf 119858310889516) (lf 26941055082509) (lf 26941055082509)) (node (lf 129207314800843) (lf 7231790284410349322248) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929895) (lf 127555698212902) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 6715326495144419672198) (lf 15301927012) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12013838485) (lf 12483166266) (lf 12013838485) (lf 12013838485)) (node (lf 114912791199944) (lf 5534689831825006821388) (lf 114912791199944) (lf 114912791199944)) (node (lf 208915397509180) (lf 1044957172628963398) (lf 208915397509180) (lf 208915397509180)))) (node (node (node (lf 4630585349) (lf 3309867) (lf 4630585349) (lf 4630585349)) (node (lf 10805829787) (lf 8043600157037493141532) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 126459138850916) (lf 13624713411) (lf 13624713411)) (node (lf 120410684874907) (lf 891813891221798932) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 6346382602072256233604) (lf 3408225) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 30239724199971) (lf 14630469672) (lf 30239724199971) (lf 30239724199971)) (node (lf 7896134315035445444742) (lf 128650914381920) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13208400242012121219110) (lf 7674737332057157451802) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 12013756563) (lf 10470088732) (lf 12013756563) (lf 12013756563)) (node (lf 1433647) (lf 94566053838892) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 8781325793804024987656) (lf 114912724082885) (lf 114912724082885)) (node (lf 202317723713616) (lf 1044931881982099498) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10805780631) (lf 981894679258415176) (lf 10805780631) (lf 10805780631)) (node (lf 11437512784544503578646) (lf 954865383100809274) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295916739) (lf 5682272791614206427148) (lf 14295916739) (lf 14295916739)) (lf 3260675))) (node (node (node (lf 1105927) (lf 3244351) (lf 1105927) (lf 1105927)) (node (lf 10625473221738958618640) (lf 128653330300956) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 55531042054213) (lf 8412697192288196706376) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967070935) (lf 6493974572352735019030) (lf 14967070935) (lf 14967070935))) (node (node (lf 1187975) (lf 3457387) (lf 1187975) (lf 1187975)) (node (lf 22542605918217) (lf 112158239719464) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399367) (lf 891789699885613068) (lf 14027399367) (lf 14027399367)) (node (lf 131407143297191) (lf 999900283084193824) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 117108525670547) (lf 9060679720) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 117659958689846) (lf 12819226795) (lf 12819226795)) (node (lf 6375989323) (lf 7231871349203642138632) (lf 6375989323) (lf 6375989323)) (node (lf 111830139851395718072385586) (lf 1044939578966261808) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738740763) (lf 8412417942723020161048) (lf 50031738740763) (lf 50031738740763)) (node (lf 135801968320663) (lf 1035930176930496570) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295802005) (lf 7674584201973245181964) (lf 14295802005) (lf 14295802005)) (lf 3162383))) (node (node (node (lf 79790579942186610048679940) (lf 3457353) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6644097059) (lf 1026906485001322524) (lf 6644097059) (lf 6644097059)) (node (lf 125908377215173) (lf 1035940071327137868) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913024067) (lf 1044931880639922198) (lf 6913024067) (lf 6913024067))) (node (node (lf 2214731789) (lf 3506547) (lf 2214731789) (lf 2214731789)) (node (lf 129205167038635) (lf 126451354222632) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560226109437932765320) (lf 127557308473424) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 61030076801099) (lf 7305703376888051138596) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 47830836371475) (lf 13422911560) (lf 47830836371475) (lf 47830836371475)) (node (lf 11879694480) (lf 981884782378696758) (lf 11879694480) (lf 11879694480)) (node (lf 1712209) (lf 127555697967112) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 127556906319946) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618171440365453450) (lf 112160387203096) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911276699) (lf 13690994764) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967038103) (lf 7674701295563557027852) (lf 14967038103) (lf 14967038103)) (lf 3326231))))) (node (node (node (node (node (lf 548869) (lf 3277083) (lf 548869) (lf 548869)) (node (lf 33537319477275) (lf 128653061865496) (lf 33537319477275) (lf 33537319477275)) (node (lf 104466155389082) (lf 13691191372) (lf 104466155389082) (lf 104466155389082)) (node (lf 122609976631447) (lf 1044949472155140108) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 110511187435657) (lf 3260747) (lf 110511187435657) (lf 110511187435657)) (node (lf 11476983971) (lf 11543085096) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311429) (lf 963886874932985940) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789635) (lf 127555698081814) (lf 15369789635) (lf 15369789635))) (node (node (lf 3288604689) (lf 3449251) (lf 3288604689) (lf 3288604689)) (node (lf 8633859947400709554314) (lf 8043600165833586163756) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99739700883462732043010058) (lf 7231754255613330292744) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355992207350703931434) (lf 127555698196516) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 84023517546408279781031942) (lf 14227767303) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499315) (lf 1035927977907241014) (lf 1499315) (lf 1499315)) (node (lf 62127843418185) (lf 7674728314962298044424) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577781975) (lf 7453376422963449479230) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1204363) (lf 3260711) (lf 1204363) (lf 1204363)) (node (lf 1302559) (lf 774704900767809564) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 14630518874) (lf 12819292319) (lf 12819292319)) (node (lf 1794139) (lf 7305631310497920057364) (lf 1794139) (lf 1794139))) (node (node (lf 80999653353768227677749252) (lf 3424599) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611185285) (lf 963872580610506792) (lf 11611185285) (lf 11611185285)) (node (lf 98531217785703672605851654) (lf 117655798153302) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474179749) (lf 7010483408616565243930) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1812111379) (lf 112159246352395) (lf 1812111379) (lf 1812111379)) (node (lf 11068316684945203691532) (lf 11543642156) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8634058123378647646346) (lf 1044916486537379848) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13503521126143666798638) (lf 1044942876830105638) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1253401) (lf 15435874315) (lf 1253401) (lf 1253401)) (node (lf 12349374612) (lf 900822187572265018) (lf 12349374612) (lf 12349374612)) (node (lf 114912656949392) (lf 6272559594774731063308) (lf 114912656949392) (lf 114912656949392)) (node (lf 1958079) (lf 1071984268622544976) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9463472261) (lf 3178801) (lf 9463472261) (lf 9463472261)) (node (lf 12819095707) (lf 8633913981795782049820) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 15435956326) (lf 15235342531) (lf 15235342531)) (node (lf 999919527894007962) (lf 7674728321559367811092) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 253969) (lf 3391845) (lf 253969) (lf 253969)) (node (lf 88859811120685952419553286) (lf 917544) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1646665) (lf 1053968764695822438) (lf 1646665) (lf 1646665)) (node (lf 135805726957799) (lf 7674593220167616217120) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 46731190542357) (lf 94567328481320) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154468903) (lf 94566053969964) (lf 3154468903) (lf 3154468903)) (node (lf 936861435992506508) (lf 6493974564656153624584) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 958547) (lf 7674737340853250474026) (lf 958547) (lf 958547))) (node (node (lf 10805780629) (lf 116557561659476) (lf 10805780629) (lf 10805780629)) (node (lf 101717107957911) (lf 8412697184591615311930) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569923) (lf 1044917586317459468) (lf 14698569923) (lf 14698569923)) (lf 3178761))) (node (node (node (lf 1122439) (lf 3457347) (lf 1122439) (lf 1122439)) (node (lf 725166411895472272) (lf 8486421093999130017820) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 97926090784102505085681668) (lf 1026930674257133640) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967038111) (lf 8191075027137100775446) (lf 14967038111) (lf 14967038111))) (node (node (lf 1433739) (lf 3309935) (lf 1433739) (lf 1433739)) (node (lf 1333091880732491784) (lf 117655797940264) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 128106595147913) (lf 936836691678330912) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076843046387410583718) (lf 1044942876427452448) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 117108257235077) (lf 900814492802809900) (lf 117108257235077) (lf 117108257235077)) (node (lf 8781505959783715651750) (lf 128655075131446) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448523) (lf 1044928581165465608) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 7674755358550294872112) (lf 1859763) (lf 1859763))) (node (node (lf 102815008792731) (lf 94568200896536) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416639129) (lf 117661166649416) (lf 12416639129) (lf 12416639129)) (node (lf 47834326425623) (lf 1044926382410612748) (lf 47834326425623) (lf 47834326425623)) (lf 3326223)))) (node (node (node (node (lf 286739) (lf 3440925) (lf 286739) (lf 286739)) (node (lf 33537319477269) (lf 918817894920978456) (lf 33537319477269) (lf 33537319477269)) (node (lf 4094124061) (lf 125358553464916) (lf 4094124061) (lf 4094124061)) (node (lf 135804653068439) (lf 7305586274501646270484) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 900803497552822404) (lf 3457357) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15235113123) (lf 1026915279751708712) (lf 15235113123) (lf 15235113123)) (node (lf 8412634141899923931268) (lf 981901275053113428) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007331) (lf 7453367393773962166294) (lf 15504007331) (lf 15504007331))) (node (node (lf 10805715085) (lf 3219847) (lf 10805715085) (lf 10805715085)) (node (lf 1417261) (lf 8633913990591875072044) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 5534689829625983565832) (lf 120410416455883) (lf 120410416455883)) (node (lf 129207851638955) (lf 7305703377987562766374) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 100615985504407) (lf 14362402902) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550856883) (lf 116560715481146) (lf 12550856883) (lf 12550856883)) (node (lf 62128917192721) (lf 7674755336560062316552) (lf 62128917192721) (lf 62128917192721)) (node (lf 206716307161204) (lf 8191246189211708604484) (lf 206716307161204) (lf 206716307161204)))) (node (node (node (lf 1597587) (lf 3408169) (lf 1597587) (lf 1597587)) (node (lf 6375612447) (lf 85769960357916) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 14630649946) (lf 5033730115) (lf 5033730115)) (node (lf 12765696389844703002650) (lf 7674584206371291693076) (lf 12765696389844703002650) (lf 12765696389844703002650))) (node (node (lf 95118293082253) (lf 3473755) (lf 95118293082253) (lf 95118293082253)) (node (lf 1026915284114751620) (lf 1053944574500093992) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118210990497987) (lf 1026940569861783642) (lf 118210990497987) (lf 118210990497987)) (node (lf 125909249589412) (lf 7305658335394219212826) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 10134659219) (lf 10201653272) (lf 10134659219) (lf 10134659219)) (node (lf 95119232770189) (lf 8633995055385167888428) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 6493929528659879837704) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411994799) (lf 7674755353052736733222) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18143619751945) (lf 15704612970) (lf 18143619751945) (lf 18143619751945)) (node (lf 30239992635415) (lf 8633995063081749282874) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933443) (lf 7231790286609372577804) (lf 5704933443) (lf 5704933443)) (lf 16577716415))) (node (node (node (lf 10000375941) (lf 3408183) (lf 10000375941) (lf 10000375941)) (node (lf 14966841503) (lf 112160655638556) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 983152) (lf 1613893) (lf 1613893)) (node (lf 53332690001999) (lf 1044943975133790228) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 385035) (lf 3539301) (lf 385035) (lf 385035)) (node (lf 127005875364007) (lf 109957605818408) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 101164197519368) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805324288167) (lf 828759099197227040) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10182981044251920580612) (lf 1105960) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7449468967) (lf 8043618185729653817398) (lf 7449468967) (lf 7449468967)) (node (lf 114362968211596) (lf 7674566185375712411656) (lf 114362968211596) (lf 114362968211596)) (node (lf 974899) (lf 855785096081817648) (lf 974899) (lf 974899))) (node (node (lf 101715631349897) (lf 126452897726560) (lf 101715631349897) (lf 101715631349897)) (node (lf 135802102669479) (lf 1026922976333529146) (lf 135802102669479) (lf 135802102669479)) (node (lf 1531287650685304900) (lf 7010456379322219577356) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3293449))) (node (node (node (lf 1122313) (lf 3162439) (lf 1122313) (lf 1122313)) (node (lf 88521290481808) (lf 963856090218020892) (lf 88521290481808) (lf 88521290481808)) (node (lf 125907571876035) (lf 954875279242330188) (lf 125907571876035) (lf 125907571876035)) (node (lf 193520556818464) (lf 828753600967917590) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 1695879) (lf 3457393) (lf 1695879) (lf 1695879)) (node (lf 90068884478223274941366282) (lf 119854821228584) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15638012101) (lf 127554489901094) (lf 15638012101) (lf 15638012101)) (node (lf 128108541542600) (lf 1044949473497317408) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14295408773) (lf 12483387450) (lf 14295408773) (lf 14295408773)) (node (lf 11215841098488869093392) (lf 8486421108292781178934) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 13893198023) (lf 1044931879700398088) (lf 13893198023) (lf 13893198023)) (node (lf 958565) (lf 127556101013566) (lf 958565) (lf 958565))) (node (node (lf 120409073885339) (lf 7527109335172172431384) (lf 120409073885339) (lf 120409073885339)) (node (lf 33539064422427) (lf 126457259802696) (lf 33539064422427) (lf 33539064422427)) (node (lf 12618104422856248672326) (lf 828759097855049740) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3277077)))) (node (node (node (node (lf 1106053) (lf 3244321) (lf 1106053) (lf 1106053)) (node (lf 88521223397525) (lf 8634058094784834912280) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732412989545260630046) (lf 14228062292) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14430150809) (lf 6125012668180596998164) (lf 14430150809) (lf 14430150809))) (node (node (lf 352267) (lf 3342673) (lf 352267) (lf 352267)) (node (lf 55528357437477) (lf 12214255656) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 1026937271326900308) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1044943975268007958) (lf 1876069) (lf 1876069))) (node (node (lf 11879456905) (lf 3441021) (lf 11879456905) (lf 11879456905)) (node (lf 33538124898341) (lf 112161729380396) (lf 33538124898341) (lf 33538124898341)) (node (lf 129207314784459) (lf 6493920521460625080328) (lf 129207314784459) (lf 129207314784459)) (node (lf 129207784521898) (lf 891813892429758502) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 118208171532435) (lf 14630871130) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824083) (lf 125356808634426) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461298454544) (lf 8781587002582412951560) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1007707) (lf 1071984267817238596) (lf 1007707) (lf 1007707)))) (node (node (node (lf 872488965) (lf 3195179) (lf 872488965) (lf 872488965)) (node (lf 4228112407) (lf 100066027552796) (lf 4228112407) (lf 4228112407)) (node (lf 6644359235) (lf 15704342624) (lf 6644359235) (lf 6644359235)) (node (lf 122610245066955) (lf 7305703368091958116372) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 112710479093893) (lf 3318163) (lf 112710479093893) (lf 112710479093893)) (node (lf 30239724216359) (lf 13690830888) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023060679) (lf 125352379449440) (lf 127008023060679) (lf 127008023060679)) (node (lf 61029808136231) (lf 127555698114586) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10403111059) (lf 83571944390680) (lf 10403111059) (lf 10403111059)) (node (lf 96768634470540) (lf 8634058105779951190060) (lf 96768634470540) (lf 96768634470540)) (node (lf 1495239061920104460) (lf 7674521149379438624776) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16040911023) (lf 1071984265803972646) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268893333) (lf 983051) (lf 10268893333) (lf 10268893333)) (node (lf 65424633159703) (lf 8412670162993851039802) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151123) (lf 8191020978444014092300) (lf 5839151123) (lf 5839151123)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 3522875) (lf 13221666949) (lf 13221666949)) (node (lf 53328528777241) (lf 10469769244) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042021443) (lf 8412670170690432434248) (lf 55531042021443) (lf 55531042021443)) (node (lf 12913153249393488019486) (lf 7010456384819777716246) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 647215) (lf 3359083) (lf 647215) (lf 647215)) (node (lf 1035927981531652230) (lf 112156629106728) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490512069) (lf 666609718919331852) (lf 13490512069) (lf 13490512069)) (node (lf 127008828350631) (lf 882806692772347936) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10268876947) (lf 9060483112) (lf 10268876947) (lf 10268876947)) (node (lf 12819243183) (lf 109963377180726) (lf 12819243183) (lf 12819243183)) (node (lf 6376005711) (lf 7674584199774221926408) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 999900284157935664) (lf 811091) (lf 811091))) (node (node (lf 6789122479188201341064) (lf 125352379449355) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 100617327796375) (lf 1026922977138868282) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295916741) (lf 7231844329804901122060) (lf 14295916741) (lf 14295916741)) (lf 3244301))) (node (node (node (lf 22541666230281) (lf 3293511) (lf 22541666230281) (lf 22541666230281)) (node (lf 2885984291) (lf 85769960816668) (lf 2885984291) (lf 2885984291)) (node (lf 117111747322053) (lf 8634058123372137234508) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181475939) (lf 828759098526138390) (lf 7181475939) (lf 7181475939))) (node (node (lf 7600842271574581133446) (lf 3391859) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 129204361732267) (lf 8053850152) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027399305) (lf 15570763893) (lf 14027399305) (lf 14027399305)) (node (lf 15638249672) (lf 1044926384021225508) (lf 15638249672) (lf 15638249672))) (node (node (lf 30238650343447) (lf 13422362631) (lf 30238650343447) (lf 30238650343447)) (node (lf 97318457409680) (lf 8043744286519220420662) (lf 97318457409680) (lf 97318457409680)) (node (lf 16040714439) (lf 909828288926007304) (lf 16040714439) (lf 16040714439)) (node (lf 8121147479) (lf 936857586492899398) (lf 8121147479) (lf 8121147479))) (node (node (lf 6862900449933387776138) (lf 8633913979596758794264) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 94905178124558541550665754) (lf 116561923440716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14430134423) (lf 936849886958714892) (lf 14430134423) (lf 14430134423)) (lf 3227927)))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 1597573) (lf 1597573)) (node (lf 87971467575444) (lf 1026904285978066968) (lf 87971467575444) (lf 87971467575444)) (node (lf 12819325111) (lf 126458199326806) (lf 12819325111) (lf 12819325111)) (node (lf 14363033752) (lf 6125039689778361270292) (lf 14363033752) (lf 14363033752))) (node (node (lf 1400971) (lf 3473749) (lf 1400971) (lf 1400971)) (node (lf 10773348921001831055364) (lf 12482723880) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 56630151028807) (lf 981902374564741206) (lf 56630151028807) (lf 56630151028807)) (node (lf 1603345245796859940) (lf 8781587010278994346006) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 14027202705) (lf 3383707) (lf 14027202705) (lf 14027202705)) (node (lf 33538393350157) (lf 11543511084) (lf 33538393350157) (lf 33538393350157)) (node (lf 129207314768067) (lf 7305577260705321746440) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929871) (lf 7305766428382346068006) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7895918115861830975622) (lf 15301640203) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416491669) (lf 12483231802) (lf 12416491669) (lf 12416491669)) (node (lf 941365585509941392) (lf 5682263784414951669772) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023663) (lf 1071984267951456326) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409392645) (lf 3375405) (lf 1409392645) (lf 1409392645)) (node (lf 10805829783) (lf 8412535038512355262492) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 128658162139236) (lf 14161584323) (lf 14161584323)) (node (lf 122060489244874) (lf 936849887495585812) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 7526974222789667537028) (lf 3440993) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 56628540137507) (lf 786472) (lf 56628540137507) (lf 56628540137507)) (node (lf 8486430125394151096454) (lf 8053981280) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13208400238163494748198) (lf 7305649331493499338784) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 14161240211) (lf 10469212171) (lf 14161240211) (lf 14161240211)) (node (lf 3288719403) (lf 1026915281094344748) (lf 3288719403) (lf 3288719403)) (node (lf 114912724082829) (lf 5903651732698609958920) (lf 114912724082829) (lf 114912724082829)) (node (lf 202317723713584) (lf 936849888971980842) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 101715094462601) (lf 1053952273296474184) (lf 101715094462601) (lf 101715094462601)) (node (lf 11437512780695877238806) (lf 954865383637680186) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14295916691) (lf 7231799293808627335180) (lf 14295916691) (lf 14295916691)) (lf 3318163))) (node (node (node (lf 73735) (lf 3277119) (lf 73735) (lf 73735)) (node (lf 10625756950164884652048) (lf 10469900316) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55531042086981) (lf 981894677446475848) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610245099679) (lf 828750302432985110) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1302673) (lf 3162479) (lf 1302673) (lf 1302673)) (node (lf 26940786663433) (lf 116554675683368) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035271) (lf 891789700288266252) (lf 128107132035271) (lf 128107132035271)) (node (lf 135805189808295) (lf 127555698163744) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14295408787) (lf 11543085063) (lf 14295408787) (lf 14295408787)) (node (lf 16040452267) (lf 119858981978166) (lf 16040452267) (lf 16040452267)) (node (lf 7449731147) (lf 7305658325498614562824) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 7674728336952530599984) (lf 2023651) (lf 2023651))) (node (node (lf 85231410240267290920763402) (lf 10200875032) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651925158) (lf 1053944575440011322) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 117112082825364) (lf 1044925282898968588) (lf 117112082825364) (lf 117112082825364)) (lf 3211535))) (node (node (node (lf 79791760533807327459983364) (lf 3490121) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11208532131) (lf 1035913684256079900) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853765) (lf 112158239883340) (lf 117111478853765) (lf 117111478853765)) (node (lf 6913024035) (lf 882806692101259286) (lf 6913024035) (lf 6913024035))) (node (node (lf 3288473613) (lf 3252619) (lf 3288473613) (lf 3288473613)) (node (lf 129204361715875) (lf 126451891093544) (lf 129204361715875) (lf 129204361715875)) (node (lf 1663051) (lf 5460866824533992112136) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 7674638258362913259556) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 47832447049751) (lf 13690830855) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879678096) (lf 100063611977782) (lf 11879678096) (lf 11879678096)) (node (lf 53331750412361) (lf 1071957875511640072) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986667575) (lf 999913478834339920) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618172539877081226) (lf 116558433779736) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911211163) (lf 125358016593996) (lf 105015911211163) (lf 105015911211163)) (node (lf 16577650887) (lf 7674728317161321299980) (lf 16577650887) (lf 16577650887)) (lf 3490073))))))
set_option maxRecDepth 524288 in
private def p43136 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43da84ac0d9212a060a439c0d90fba1f8448688ff0f8e21cc03f8007094914a60508528a22b01ac1aa80f6a22308cc04a9110a2270ec441451118252443e1d890b6a21b00dc055510b8f9620e2883c55300be10cc883510980be441e26684a6a207440c06c51059126164a881c7e10f9602023f3c7e701b144061cf83e0a1ff017c0d68182a1fb1bfc28643b587520b421d6c3b5075a3f2a87dc4730d5d435e0d690d6a1f31f7406c50f7a0ca0b1287ac16d0bbd23de48a88f70eb943ce02f82dd007601f2878c1ad02020b7c1a08828a1df0f9c1f0505d81e203ac82e507381be03c41be482980be428445b88290586003c0029072a143017c3e787fb2141424e84982c690bf239442f50ed861e0dda83dc01501b241ec3dc483d916e20f2875c069049a17f40cf486d91fe21b2874c12f218521e64318878a11f423c06c47df8fbe036283ec3f301b241f40ef50e78072017c080820300fe43963f5814aa1c742ec12e508984fe4222870c05f01f6029c03f90df8f961f5a86ec12903010bb61f982eca1b716cc325862ea19701ac86550d9812e0bb2428c91510a1435e02f8101045609740c090d5a12e205a869c8e510751f6e41e88b70fb54346088833106ed42c604d8111066242c23dfc7bf112d433e14983a4a19b0d54168478f8f1e1e744818915122520c64788830a13b037c075909c8f231db42d687908f8b1f1445050cb86aa4172864c5a70cdd22ae48a88aa920b241c48247e58fca036244dc9151135431e0b083a28fd71fac48787c8811304540dc8088a18b15b407b4821821a2082861c06904960f2c0ce50c1822a099a85fc2ef106f036483d8836906b243441a50138096404a85ec2790d6e0b22412c8ff104942ee40b87cb91fe1f2a859c06305be42ca85cc1ad04b942de03080d9212a061a85ac11d04dd42ce01c807c8fab243c3ea4847908e0dc27e5c75d0f3a3f2c47a50698eba41a446250b180a202f2857c823215b243c41b5093a1262092852c0632149423e3ee890d0fa5208604d804701791f0643c87bf81b21f043f347b7904220a43db87bf0f8e21dc84750ab8fc20362847d08f010142a647f8872a14f20a445b8876a14b09e416250a3886617ac25650a180fa000c0c0509f80963f9a1b9c37301b142760248088a13702842b380f6a133425406c5091a122036284bc8ff0fed42563fb909391fe1f82848c7e3201206021b9c7e506e6212e3df884aa11f001c25347f3921a1fca846c061007604040d6908b80fa418606c90610f8d42261b0806b07920b42843c8e5100d41be8378820a10b08c40c05083921a2082840c0670111200e487880290df2434437507f81b241f6401907b921e1f7a83cc10720ef097406c9061102507ee04e81faa0eb037c1bb47f98ff223944135073830201f4838c7f320df24343e3506d84ba052c40a906b921e1faa834c91f11e90c2604f83089fef02847fb50678f7e20a246cc91511b1419641480d90f7e1f92184c35d061107fe04e81fea0c709e416141ff826e07fa423c0d9108e418648687dca0bf01ac1b0905d84fe0b42047c067011d23be035836104fe0b4a3e1c7c311dd3f660268fd8a0b715f42a25059813a07fa82bc58b20494156144828b0ed51e462e888a10f221f163e2890aa0a7095c337505183260f8a827c0b10a9d41363ba878ca097076c109504984ca0892823c387074541167fd8032a08719bc3b885ab117e22742e8504185020144157484d923e213281fc26502c6087a81ec38902d20e8a81dc17b077923e647c875c901f203c44ec90711391ffe3e287fe90ab22c44618854a0732264454c91f115140de317875d115a241c47c48a3923e228a81ac76b206700b40178694a0630a3c1af8306a05f1dfc0bd85f0a05b0d74182502b86b60c1a814c4830a89409e28b8544a04b1e34811c66d0b4f241448388be8b3b167407185a6a0431dc42d585cea03f006c017848ca03b0a0c1408408a03710142049019813e0a041ae8306a02f18343028140a02b019c08b8088a027019c27d808e9fb7110c7ed5011814215bc2218528a01f2084486884690b7243442d426981c603cc134500d80da12fc3c384bca01721d4804c8e50ff1401e25f90058d861b343b5500387120e82800c0e901de00ca7ffc76f0d3e3ff63ce88c9120e245a7fdc283050a1daa7fcc06d0ade12f27fbc5710a513fd60e986249fe715e407b4ff1826a172a7f7c2430cd1073e08a8067039e02227f6c11500ce0744278808a9fd7071c31248b3921a22ca7f4c12f02e109c606e80eb04d909ae13880df04d53f9e03384f901193f962b585a49fc7019c08b808c9fc3019c279808c9fbf046c1be4fdd82ae0a840194fdb814215bc2904fd5814210f47ea44d58ad201b426a843b097d3f66033811909da02327ebc0670ad2138425f4fd58a7a159c2904fd38ad2138425e4fd18b8617143b483a11f9f0ab415280329f9b1e744548fcb923e24427e4c35f06113f1e14383049f8b1db43c7869b1f87240c463c915118d210e3ce884311e224627e0c7970a0218ca7dfc76d0eee1e427dec13f03f13eee3b287610dce1b841b182d08f271db43c94fb98eda1de43c84fb794be103c5ce4fb588222c9a7d9c5bd0b7e00ca7d8c28706b60b627d7c7970c9616cc3164fad85760b8a3c6c76d0f193eae2c3858b18fd) (q (ReplayFast.packedGroup 6 0x47c1be51a98aea13128d3c4d9097d4696034824b01ed45ae08b916aa34706fc861801b2101468634286a8a33f092c1ab83cb085145ae024916aa33b0d641bd513b80d244ea8cdc839212e09828ccc62703c5465e1f9823303bd46561ab824f211d3fce1278ff2a32705c409983a0a3231a2c38b518f90c620aa8a8c24b00d2454240ac7d5102946362208490887310e442c4ff386ca3fca8c5c6850e2d46263f687d6a30f1a8c3b5516fa2de052a8c2c4f1011d3f9e08c8fe6a30722a445d866ca30315a425e517f89b212f28bed009002945ee08785a4a2f317e425e51778062123a8b9c8c30fce1f1c43c9172a2eb3fec1575173810245c600384a4a2df1fcc3f4516d8bd6061a882c8c3220945ae0e49080a2d3178433451678bfa068a8b2c43b0989458e1c48408a2c30c3c060515f8bc21acc262515d8f9602028adc04b2101456621684a6a287092c899c12f033944c621d84d90921447e3538490a2230fac214510d814e1f5c3f6814aa213044c2a180c08883110421f876aa1ff01f48389084838b04540e28049210143f648888c10cd943e64488910a1ef1804878c4e30985439e0d69084a1c3180425e50bda14e129a1dac06b0769036608580d88fdf024c3f750a380c643da849c0632125401e03690068f83156c3e047b780ca1eda846c22b21193f760b28fdc85db025c1764fb586860dd248fc09921f9247604c911e92370d34888491980ca42f248bc55d2145245609390e69227024c870490f8456450a486c06d2265241e036913091ff08ac87f48fd845643c247cc555221123c6049910c8103017c040407d80be01f203fc05f00fd020e02f80828e0f1e5438347058f2a1c12381c7950e0518d63cb86348c631e5c318462d8f2e18b234ec76f0d39077e04a81de8587018c16140ab812602aa177c09705dd078604a81e083c702540f144a980ca12a2253c065094d029e04980a68a13026428444a580ca1292256c065095912ae03284aa8593018c16442c580c60b12163c063058d061e0308186830701840c1418580c206120c0c0610301141e04c85068a17026428540a9812602a2474c5890a6917563b885d48ba71dc42e945d18ee21742179c09705e5143604c850c8c671e5c319462f8f2e18ba1fcc79907f10fde3cc83f68b9f1dc42e742f1812e0bc2473cfb514bd1a7e3b7869e8d331dbc34c469b8ede1a6a472c90711f1234e48388d2914f241c45348c9920e232246fc91511f9223648a888c90832454420480d922a20323ddc8ff0f75207647f881c8fdb23fc3f648c3921a43e23dac90d0f69220648688de90cb2434440485790ca215a422c865108920ce43288329183230c46048b1918622c2450c8c311412246461889090ff230c43f48119186204221cc8f10871237647888dc91ab23c446a488f91e2223a43ec8f110f9232e47888ca8f7b247c3de48d7923e235a431c86311d122e643188b8912f218c44b48b7916e239a40fc8b7103d22d647288b49033239440c47b9921e1ee2435c90f10d5206e487881a8f3b24743ce491192361e7247ec9130f3923ee488879c91eb24643ce4867922e1e723aec8fd0eb9216647d875c8f7b23d43ae443990ce10e2209c859082500563de80148f771eec00a47b98f7200523dac7b50029438e080805f21c5455e1f982330692105a831c06320c542160948061210945560868047210144862b49120a19b01ac86650db8f2e436a818c09f206140ae04f902aa05b027c8164fd380da3f4a8a9c11d1fc9148605085208187026c06140c181360302168c06b05a1148e05085228a4f028429342d980d60b6216ac06b05a90b4e03582d285af01ac16b430d813e0c32182c09f06090c1e04f83069f8f027c7e3430b813e0c2a25fc06d097d0676034819c834701a40d141a580d20692045c067011502460338090817f026c05f40bd813602f20d0c0690341067e034819e811b019c0464fbd813a3ef20fcc09d03f107de04e81f683fb02740fe44c180da1302261c06d098512f603684bca1d306d48744ff988863fe27f1c04b1fc5427e08c909e9fdb01347f64fb180d63ec28a8c3652189453e40b825ca29b01a411f81bb0339438e871807ca2971a4401943678e660d9a859c0390206439485950dd820642ca0dcc069047e06e40ce47dd8686041c1b7408980d208fc0dc808884c308cc03183b121b9036606c866b0fba24344098260900f0254403514986220a6a262c06d0989434e84b885c900f078c17990d3100d218645b8860a28f08dc414488990c6222280ac04b202920064868800a28b41941645143824a06a40c05141805e124a89fc09d0492423a89ec4e50dc144ee11f80f6a273062c0a0513784fe0aba41bc83705e53f2604f8fc8a26b019c025808c8c5718ac7e540d98216155c06c47e38fc603620e7c04b039d44ce273808ca263047c2b480f6a25f16ac7e5508f823e1fde2b580f68fdf423c0554089833a006c04447e191ca1fba1dac05f01b2017c3f088ff0fee0ed40c0512d8e76164a895c097216d44a62f491278bc63f2a892c86f0f8d1f0602f80990f82441a891c80310e1448603584df0da2130a86ad0d504c1447e21990fca127424c06c5063868e418a88ec11f2231446e4388883921e220a88cc09f06a603da292c0a10a49445e02f80d90fba24343e38081000a) (ReplayFast.packedGroup 6 0x148a9b7c8dd115d4db60cf83e4a6d701ac169802901ed4da648188c70d3140de3cb838303b640da9b3c5b926cb1e2c3b553638092023a9b0c45d26bf19dc34c535d87ce411a9adc5c10c7e236c309535988b61a629abc45d24b54d4e2089352a6ab145c2a653418d064d02448c8911199498635586a900b249829a9c0a526a323d4447853aa69f0e340af83a4a69b1c7433d8702a69702ec19b534988de12040195141803645029a3c05301854646050809f23214d1615d8f1ca37b46f40404f4f9cee3c341d88f4ea687051c93753418dda1aa299fc6ab0ece0e8299ec2970d3d4cee2c3873ca67319d43b78fcaa66f028404e86429b7f4cdc6e2852d1b7d4cde29785311d214cd6219907aa667162487e53318ed20e8a997d29f0cdd4cb63ae932b9142173a994c8a10eb94c9e46f932592061e4a97fc09b013e4bfa991c7791f894c8604d809d02da088a6e7c729116e1f926decdbd1b920ec46e7531f8ef24c763b6878ea6371de43c853198a0218b298bc0a1013a4c4281dc77f20754c562d685d0a6271e6492e53118b761912987c6c10ed54c3647a87c30e794c2e47a88cb0d314c2604f930781360cdc06d837ca5ff0aa419c4ea58ece0e9270cc6770d3537364b780e5004e067470c81c3037a06dc97f8dcd1281386601380e5034a4bd44cb4dcd83b6026c04e8ea51b9a083470c530584f21ed2981c5a50a954bd6050809d25e94bfe01380e525fe0672980c7c50ba14bfe04d809d036e06f410e5231a462219a97ed25d0b9d4bee3b6878d12064be646388df0ea21a6a97bc1c303394bd62e0865d0c8d4bce07280db04d94bc61ad828705a54bbe8388180a5db0d5497052eb80a60302974c74b0eae17ba146c28d051e1daa973c76b051e1022972cfaf0c9622ac45e866ea5c7025c19f87e4a5c309fc16952df8ab610cc256911b0a194b7621f85b909261bb424652db80c609d43da51a78876469a96cc55f08661adc25652d78d6e12aa96ac12921294b4e9368528a5a302642ae88c2a59f0d3411d90aa85370b7413a829aa59b091c1ff81f6a597046c12080f6a593046c12180f6a58f15dc26152c58ad21682961c35306564b061408304a547090495152bf805e4a2c7d98170a2b704548ad52bd8096022a95dc6771f894ae67e1878ca56f170c30584470ed54ad62e09238a56719dc34e52b1a53a03dc04e8408a55f14bc2968daea55b1cfc8f5c7c312111fae8f584a48e9f052c3f5807e878304740878db487730ee43a783c0a54b0ea40e9838925494aae26684aaa55318a428347db862a029c3ed90d8a54f1b7416c52a5848210a4070826ea5470d5c21452a1a1be029a94fc8c112214a7604f835d01ed4a6e09e83fd0cba416294cc1250252367a94bc13d20b14a563dc87c8a5270e24214509580c24252885d10b21b14a4618a928f84f24362946c05900654a2e34692898f121daa943c33f04ee0c44177528581ea038c169801d01190dd639d8374a5071804940c245026e069293fc5f924fb15d426148db8ade236a84cc22b2132061293dc24707fe49e61ae8428a4ef0ffc816437f822203021bcc37f01c20de293ac0bb044949ce46592718cea1a6a937c5ab0ba149b62e08640a4d704c40fb48db888612fa24ac8c911b5122e245801f092949a647a92678f861d02932c1130181498e029854124c310f4246525f8ece1aba92ec8a11221496e44d88c70d321d5c2e752598b76177a92bc2a9074949561c483a4a4a702ec928c1ef0445493e24185dea49b1e2c309524b8f160f82924c8f511ba1c1a923c4830d5d49163c5819307c1490e1c4924185fa102291fc6850e2148f628b863e90232044488523b917a19b291cc1ef0c8148de2d3878ca46b1a2401952339142242c3c65231913a1742917c9030f1948b63448687006548ae3b688dea45317442e78143089e08942a7922784a615f433852258b7618fa911c16d0749488617e8712a43f073410f521d911e22ba90dc389080548661408306a42f026404b9208a42b1e34909c90511b548462c48536a41f436c906c8ad241724143c652098cee1c1a903c5ad0c6548163c187b2a407018c43b90a920ce4806855800b058947fe04c855f118547f621d84d70979216635e88d510b1205612e8815014d47ee2539125010147e62ba823d0c0a18e433451f7848604743fb51f580c217ac48b900b030d1f4e01f806101fa47cc48787f30fa547ce10680a6882f0d0c20b51f18d161c428f7c3430fca218420b51ed807a132c25391eba24a01fa8f4c3572355479e02380bea3cb04dc0dc465b8cb6478e2e0863ea3c3091409b81f6a3bf18e47de51dd827a0e240fb51db822e3f860268fe0a3b306948ea85f70c7d214e11690e28b5f08dc1d8818087ef0b7c1a3827900be025c01c90dd024a1f1c3e487b5210620d48359063214a0bbc179877d075e0ec433e831307ee053c42985af11c9475e35384ef091d47562fe81a4a3a70abc1c583a2a3a307dc0fd813f0c7d473e02591cd89f602328e5c4f50ded452e349914aa3931b4c36c876aa38f1a543b551c58136088a8e1c4f70121470622384450ed546fe43c84a4a0fb025c1a4907c906f025c1a483f3106d46f683782c4a37722d432b51b9888212328dbc569097d46d60e190eaa36709d487991b1a0de0b0a8d7c387074146b627d8090a357))) (q (ReplayFast.packedGroup 6 0x179c03680671a3e24b4666892d0bce01b40338d1f27be39344e9892b099e041468e806b1c6201740d38d150c2e120c4e48ccb1399345603680671a3e393c68e806b1c62131c88f85fb8bf638b2665c7770f1a240c48088c711464ba42f7869d0b6a16dc01d8275252a43ca2f3c4c701de03742f384cd0dd2179c49684c72756131c26584cd1996391a666c93500f6255a665cccb1d5638ba665c06b1c6617ee16e89568bcf24b40338d250bce17ec4e9892b034e1784666806b1a2a01a46878ccb1a32131c02e93ab1a46155430b8ff51a2608ac08493d1228a346a2fdc5e10be617ec03384c713a64f7c69193c50aaa500ca0093cd125634a44e7540181d6037403381092801500e03480671a1e03ac06e822b280309bc6894d2980ce09f4666806b1a2a01a46878ccb00ba4514a008d2907024c3a2f3c4c70bce188a13ec06700d6345407680dd06820df468b427b84fa09ec3de4d1b9a3634a2a00d0ab215212b40088437086a42dc1db8d56a28b1adc1a790ab215212b40088437086a42dc1db83af1aaf1e343de89008bcf019c68c85e703a6344a68dc7b11a35179e03480671a1e08ac666806b1a2a3494665892d098e03bc075806d00ba24ac4e4866913a6187425085e70bda12742dd89cf0bbe1e049d58d23278a04243c68903118e355c3b586eb07021ec447b8d1b04fa0d341d891449aaf113c33986a10d322732496c4c701de037403393c9125a355c2d28d22a7ff21d48549009215600240c14e7f898e16926abd3ff279224b473f84c701de037403385a5073e355a9ffd3c9125a131c07780dd00ce4ff62d28d78a7f722dc39453f98f2624da73fc92d098e03bc06e85a51cfd4fde34186aaa77b01ac0338d5b27963572784d3bd1ac53ba63c984d310fe242a73fc067279235e414984c7279636544aec6f90dee1a0c357412b868201743ef87e5274a1ee483386b90d6a04ac09682c30f7a05d4480878d126d24b69e484c700d601a473f895d279607347848ee909964fdc9d58f25125a3a429fbd3cb27eb03bc06e85a520463b92774c1cd01de037403693f50b4a408c77453f581de0374036806b00d216947958e95125b0b740d6892c9e1325742638e7f27923c24265839f01de037403685a51e153c264ae84c71cfe4f2c9e48f0912ba0e7c73f4f0981de03742d28f08a7e7220c41153f18cea1a629f7c34d22254fb626380ef01ba4f2c9f784cb27d94fbe03693ab1f354fb62d28f94a7d7131c9e5495da792131c07780dd12ba1ba62d28e528dcb1ba43af86e492bb4f2426380ef01ba01b44ae85a51c9925769e484c709964eac723895d0df1408e07580dd25a925760358e330d4e38bc16e902312b939fe9e484c701de037473f85a51c7d39fe9e48e7f038e4fa6263806d0c4a17749ebd3ab27c139fe263806927ae069c74084cb0c4a177473f81ad1dad4f5e9e493e927ae24dc811d0230f254fa6263861d0bba4f929f3cf7509963de29f2c0ef01ba131c03693c927c716949f0cf7709963dca9ebd3c9098e01ac01280170c2e4f5426593df1e323b6c7b98f810202124488f86971e0a00ec9eb53df898e4eaa88fc025002e447a9eac0ef01ba01b42d28f769e074eb4781803b21e609d49ea4eab8d4e1be26e9cdd31d5608246ec4dd3841a080c6e953dd8fe606029edc0eb01ba09ba9ecc06d00d2398c0d58e26a7af09d416e90f327ab1f2440d829ea49f16e492753d38a2e1c429e8c3b1069a42629e7c0bb0a9d4f3635986f6a79707342ee8624a5ab074c1374e0d8bae18726bbc4330a0d344611892d49a0334046898cff040a3442680cd011a06082469f4d01841a080c6804d0581d603740d3826f1c19249e03380930132249c68285411aed24a684a89290c2e24829e4c9990b1626c29e3d29500fd4f160338d26a787004c00291faa78300f403f846910d61f22939c29724e534760368d1d099a133c7214d1d80da019c68f84c91a39383603480671c1905d60bb817520f547b626684cf1ee136662668d989e2343cc3e382c111853bd621691ec9abf01b403580671abe3bcc1708f0e9c4701ac0338d611dea0b847884e0d9c1a388c68c806900ce06a46984e2380d238340338d489c1b388c0d681af1c19388e71181ab1cbd4efe16487f9030d34e603480671a7235440d48d24a77b0b6c6b753bb83de087a9dcc0671aa538560d681af1c294ede76a8d52a76b01ac034841f071e0f92740c06d00d2019c7408d75035a3b6277dc2df05ba3bea92fc2a924be0e829d9c06b00d20e1c1f153b180d2019c7418d79035a3b6a9d7c6830dcd4eb603680671aea0b74781523ba6ae48ea9d5c0ef01ba16929d4c7cd10ea1334252800700fd4e9e386870f0dc1105e1168416a74b0d0485147b78f6e0b129d1c7650ed20a429d0c30d273f0e3c202539d84ea4e6e1a782c4a2bb457444a5185809a46129ccc86d11094e5e80084bea72b15dc25f53938d161c629c8c6d125c13b5676a82df1d914e3e2a0938d887a14829c5c63920b11f6e82a82d08fb30fcc18a87d903be000c00787da8fb32024843883d0fb20bb400280a6a71318a40f147db867e1f6a9c3c2310252061a9c2c06104721f929c1c5c32703112c3b5537f8c763f6a9bec34705914dee09d860903494de610d926aa6ef08dc0c353758a1e196a9b9c10d01194dc62b987090896) (q (ReplayFast.packedGroup 6 0x17400b8dd31d5e396475c80bf0456150475d8ccb0132154c75990dd06824182689d0df21b93396692806d1abe0b7477e4ce381da03741bb4957841a255a667c0dd002e0cbc05e49cd812e09e43dc49c9807e255e07e80a88dd3131c07780dd0b4a1ba24aac7650bbd1ba6033806d2792362a2f3c72d0dd51636311829f8b72177a06cc0ef01ba131c2d2858d01b201b4033829f1aea35cc2648d78853f03642c686e90bce1924263806d00d2073414f493380da019c6a58d4f09923532498c4c91ac1249e6b584c91ad9207603480671a66132469b46e980ce3474691458da7be1ba4267858d01b2131c0368f771c9a27347cd47bf876223f214fc625053e188a374c58d01b2179c0368f711c864f7c0368f8d039a01a474693db0bf619ac0d689348d4324243c9458d8b1a133426580d9098e01a435093f5035a4eac74846a1898e01b49eb458d899a036426380ef01ba01b49f184c701b2132c26686a1039a1632350c4c701b2132c26680ef01ba169472380d90996133407780dd098e179c37485eb0b4a3e54324893312ae01b403487870c2617643508cd1126d1ba607780dd00d2169474846a1839a1884498839b13a61e1c2e985a90ed516369d58e46853f1764493412b81de03742cf40d9898e03bc06e8025002e0364095848d0bba0a7c2c684cd0b3e394a2c6c067098e009400b848d0bba349a14fc4c7004a005c095848d0bba123c06c86a10bce03bc06e806900ce1a9c14f861703a6167c2c68d0f1a262724691458d80d601a42668e111c6638bc2f58954853f131c31185e70c9201b403484c7004a005c095848d0bae184c3b185dd091e1a9c1d2412b898e1a849e5812a84fb46ec43a412b84fa036426385e700d204ac2f593ab1c2104ae13e85e701b21584263806b00d20a7c2c693ab1c2238cc6728ce304721ba46da85411ca210cc6658e3901320d0416f810300ba3c0c85581a700e642a409584ad001e0afc85b46e9898e4eac29586e9199638e2374c0fb006e01ac719805d002e008c16f83411a361fbc717830f0d4e0aba2c6c0ef01ba1ba214fc0672756348a13ec5e701b2158435084c700d2019c2668d0f0bd60a7c241827d0cd61efa13ec067199e120c13e80691a1e08e429584c700ba16342ca81090f7f3fd468945958f7e16522c6c58d1039333e049809919fe1504690481d80ce09f40348d0f0472017466787e6853f036426680671a2a349a06cc6a10bce03ac06e806d27be346472680d90cd64b5471340d980da019c68f8e4f1afe01a470782390aae04140358e31098e017406c8d312156207437c86970d4e38b401d82dd04ea0a7a06cc06d00ce347c7278d7f0aae01a4707806b1c62131c01280171c6e389c06c848f0d4e24ac71682dd2119036603680691c1e019c68f81ad1afe08e4082806b1c62192402e80d91b621504725863f25a216ec3e3911f21e638b206cc06d00d2383c0338d1f035a35fc11c805d012603646b84e378c4e01b40338d1f1afe01a470782390aae0414263805d03a638dc3f388b90ca617843114e3781ba01b400b8093013202546d88e4b1c3a08642a080be9aff01ac0368e31068235c66658e369a6303bc0368093013236c49c78e4a9a334fac3504cd18f8a1e4a4e9c06d00d21d943af8612924f1e0c30946a1a7be01b403386a10bba346471e84cd1c7d1a8603385e7098e01ac034805d0d4215844938e3f1af23a0c78c82390bd63e0488f8feb1e0a4ec476d803b05ba040403e87c710de1fcc0c288ff0012004478884ac924f179c35084c700ce133468c8feb1a92042433580671fd635240348d310bd608e40128017091a14ac493856113a5333e45c865693a7019c0348d3119a2333c0358d5b00ba18944e981a7228a4f446bf87a71ae11a86263806d1c7a3ddc7f5806700da35d474086a11db1255616e89549e07040c16f8341118642543e3800300f9272633585eb13913b9613c90a29dc70d1c8524d2985ba46ca692c36905be357a68dc34104ea0c743f780ab093e1f5c41282c4999b0b6c9d24ccb81da03741be49cf9b1e14c468549c583de4e7a496c78527691a860128017098e124434b810100da01ac2668f791e2e447c78145fb9dc6133477245e78bce24b44e985fb0d42273c250877513921e34481889b199a13342658ccb27d2185c2ea89c4999b17ec2f384c701de03740338ccd0d42255e26386f68d4317ec496892b0bce131c07780dd00da01ac034806700ba009400b89571a36349422793cb0bba4ef46bd8d310c3a3fac31284910bc21e1c6a481a70d4216944e886eb1af216342aa93d10f6235c2692c92d0bce17ec4ab84c701de03740338d251ae613249fe4d25925a179c2fd8d1b098e273268dc957098e03bc06e8067199b33346c484c90b4a3652666c4c700ce4f2c6be4957898e03bc06e84cd12ae4fb42d28f8092af133426380ef01ba01ac66693cb0bba447c2d289571e320b747824ccd899a131c07780dd00da16949f08ccb839a33322fdc5e70bf6332c263806d00ce18940e68d7523da4f52665cccb0bce24b40b48ccc9997179c2fd8cca9a2b131c37c4ccb80da019c2638d751b1a27361cf895c8bf724b42f385dd098e01b403593cb1e2e3de488f93ad12ad179e49684c700da01ac0338025002e179c7188d1f27be393468e8e4f139a123c35385fa939b) (ReplayFast.packedGroup 6 0x4940758067004216d42d783b10ff6425c4308817082e09741f58201040607dc6a045b580ce361c021842d03a624cc24c81a71b0208ac092806700ba24942da825d102a17ec6b289cd0fbd248686c883d25c523c61d4927a902b019c010820104064b346a045fb80ce158c2b08d970f62364a2dac8171026425c461849d893a060a2a1c0fd1029126e80584ac893301ac03389311ab910e69ef83b7099a132c06c80390156074c0d384c700d6150c080843909363cd4792849900fa332c7558e2289331334265806b1e4a00e409284c701de03ac3e387c90fe621948358cdd11fe16d479985e10932127429585410cd23cbc31385068937040426584cd00ba17ec24d892111e2332c7af4921a1e62482478c05d0bf6131c2668039024a1f1c3e487f320d623fc2da84990a82332c7b38eff01324b6a24dc05d0bf6133424d8f690662338a2fdc22b0202049486e82df06821f1c3e587f3210623fc250849d2401126e115810109961334092805d0936332c7af90dd05be0d043e387cb124642ac3f9849d11fd126e08084c7099a00e4092805d004a005c66786a70fd21f84665848f0fe61f342a0807d21ba3d9c04c849a8873131c26584cd0072049403584390bf637fc6f28e07199e1f843e68ccb21ba37ca2fdc4cd09960494263806b0bf63cd44788f248bf7083404981010072049402e85fb00fa45bc24dc22b020200e4092890f11fe0adc1598499093a41ea21cc12508720404266806b1bca377416e90f30f8e1fcc8418cdd11fe16bc70284a11bfa4e743d88e088873040426384cd00720494106849b13a210e403e49d19996388a24dc101099a00e4092805d093617ec86e892199963bfa2fdc20d00720494872449b8126126a2a1c4c70996133401c812500da01ac02e85fb1d8e3bbc2a18ddb012603ec4788ec1093709d424d90f309324a52478c0fb0072009400b80230d4e333c24782af0fda14ac18787d711e1150e0358ec70072150c7608ccf0fc2332c3e690dd1da5150e0358ec70072017416e82750a8615046658eed1da60264219929521b9126e13a82dd012603ec87987c70fe6420c96d81830936034c162481f9136173a3f8c5cb0ed502ae05580d902863412055c0ab00ce4f7c9e48d78815702ac080810301f60edc26684c719963d546f789d11d9d150e06e8025002e123c06085b50d2e0c3c3f8881f053902ae1db84cd098e01b403580ab27be4f8478c8f8121e63aac78242bd8a7a167a138c32b06ed02ae1db84cd01b200e426380ef01da0374036806b00d2017401187c70f9221943ea827127ce3c747438f81024a167c295853d0a863df46fc855b0866142405589cd0df60c3c1838f4084e31f249f282bd27be248406c83b7099a01a47418125098e41ac3ea8039004a005c66f848d0b9a09c40a64cdf8a5615046fb80a904e30804138492181b20edc26680691d0604940358f190f9241ac3e38039098e3dec04c843325b6333c78242bda7be019c06c814300d2075c49087c70fe61f241db84cd007201ac02e8edb1d063c64487822b024a060c24c849d057a1ee266ec2390bd6060a15ec2bd11850ede03683b7098e4eac9e48f768b6b03740128017017e123410085b4999f447c2e6814e93a303bc8bd492b863a029a374d25508510ede81183b68b1b074c2c68ff48d030ea41f445039f22133c7cd43b780da0edc2818ccb1da1140e06c806d00d20edc731812500d63b140a186e927b203ac01090dd06821f1c41a87f30b5e3b8428182010d0237646e992cd03ee3b2c1f592908d03036437483b700da140c100814327b201ac76290dd0f8e1f2440d908306820b7c01c84c701ba005c05e8eeb00d601b476286811d7e0cbc76593cd21491a061878275053a0b1434b86b30ddd140e03680691cc604940a193d900d642cc76243b7a7be0edc66586e901b206bc263806d00d601a49e48f2b1d2a3d9428190dc8b6b17340a64503824a06bc01c84398f8e1f243f9906b11fe05342f085cd0c390ede9ef86e901b206bc08080eb01ba01b403580690042005c100820d04060edc7958e951c063af411580bd03ee0c3c1f5843921620cb47858f4721e609d41a3910a8873008407581f707d601a40368e9500d63cac7b28d1b21ba0b7c88987c71f1220d4966928f1e8d0ede06c820d04021ba40d7810100da03740358069002e133c68a83b71ce2370405e830f199639e468d83f7a1ba0b7c1b7c7cf10960dba1dbc021040203ac06c86e9099e34540fb820d00da131c06e806b002e0edc6f18f231e5a02fc05e8ccb0a823c3c79480990aa60fdc66783ff19ca3bcc78f834321190fde6658eab06690ede11580d9024a080401086e9099e3454101820d035e040401c806d00ba24ac66f8cdd199637c468d90dd05be23f488987c70f920edc1d78dfb0fe64b3447f8de9012e0fdc4e688c30b6a140c340843892571ba406c8ccb13a2346c06e8017017e03ac01081f903ee0fac267806d0a8218ec7c7866b0aae24ac68c49d19a3603ac010822b03ee0fac0d7810100da347468c857f0b02274268ec09701323d147b183ff05be444c7c34d1b80da00841a0834d068e3d6c9668f3a9a33037400b80bd061e08ac09281af020200e4036805d11861f7c84887c7215a01f486e8ce50566333c86c8f3a9a2b080c10081af020201b406e806b00d2)))) (q (q (ReplayFast.packedGroup 6 0x3b827b8c7870dd53d9629485670a9d3d8e0ac91389cc7398c52c4f5fa46e19ba7adc58b0ce125e6055897890ab21541fc4f4781e606727a2c7770f1d3cee1a9830c9e6700b4017830d01ea14a2797c11901193cae78287929e5300b482c4f258b161cf2791c479279d166e2cd80f69e1f00947874f1f8b8600ca78bc26301ed3c3e07785289e17112c2944ef3883e3bca782c9031216226c46092289dff1e5477ec67b0eea355a779c7850f653bb63c086830dd539c62e98d93914223323a3cd930e8a1d1c383936f0c65364e47d8e711152364a774c7810dd53b8618680310a513b4e3ba921526993b4623c93409d970f84763c245026e07e2762c44f0d5d3b0608e85a49d7f4e0c29442159022085275ec67526151fbe03287ee9d7700cc1cb8eb98b8a1daa759c5ad240e40e42e74eaf8b8a06649264e9ba4b6240a45dc8a911753a5691985d49d23008c076830c8b4f169c3c94e8d8b4e19c2745c4a10d753a06919926e9cf70a043574e798b3611ec2a742ab890e0aac3574e7380c24262738c795249139b624a869a9ccb0d4c1be4e6384ae2812719c76f1c6539663bb920a9c8713d47214e4b850e0d6c1864e4389ba1b9271ec4df0dd61bc271cc0f103ed38de11e826c9c671e5433b92488fb30d0c3ec4e3180b2475a717c24d23a938b6119907c906f08cc41b4e23820a4ea21bac10b06e9384603192ce9c1f08e48fa47c1820a1f02281c57d0a053826207904a939b018c4e64e05846a4e2214dc03b053538062b192d69bff047c9624dfd86ae4b2a6fdc03f23e50bb61a482ec9bf3041c7da491f8abe247a48ec55b123924661a58918922f019448b4915835e2452489c037122535861448d609a27016468945078aa6141a4abc1d112ad205612488149be70d647ef4df186c64a9a6f4c1172345243e030890e9bcb045c4864d1b8492346a493c6c5124d378e0b0935c9bbb011c9b94ddb8492477a6ecc70b206137161ad8fc69b83149429185bb087a177a134c1bd04d1365e35b87b69b271d5c3194d8f83de190a6c5c1ef0c821da42044d818aea17e48fe4d7f8b1219b26bac27f05a135ce1c783de9ae348347d74d6d8e961c1a6b5c29724e135961aa82d690e721cc000800d0fd535861e282d49abb09fc16a4d51918600342524d4f8d0a1aaa6a6c74123d61e4a6a5c76907c53516838807e9a870e242024d41885a12a23eec3110fb934fe2b9835f0e1a1ce23dbd3c30f6d34de13c937c9a6719749364d31971e103c5284d2b881e294a692c45f2565140e26685029a471e2434186e09a43045c1be4d1f88120cac80d4d1d9932117c64149c99c02362401b89c89a3704fc9c54d1984ea0d341614d15821a479a689c32b0d4e342e14082ae9a0b16ec3204d03849249aa672c76b0882338e347803299bf10ec8c04507885e14b42834ccf8d924e52666c11909f2022a4e8c2872055272607d92a100f9255e08a91ac926f1a4428a8710926b046c13749338072040c03e4931814201a41ee83d720aa1dac225803292570bf419a49278ebe1d9482a87d586aa0b4a2fdc04d09e6022a2cfc11723590ede048808f01c60a7600f84bc82571dd433a93690f19036635b939a815701a4033812b01560edc06c829d204634aa14ec4c701de03742d284cd00d2408c73240d980d204ac1db80d9098e01ac4958039099a06bc14e852b0b3e4eac7398dc51996255c6898e7a8b3f0a7426380ef01ba16940d78101099a01a4035805d0bf639cc2a08ccb1d3239ec04c855b068243743e388c3045a08bc74587a91d350a7626381af0202133401c806901de03740358025002e167c2fd8e731d3a123c34b86a7199639b473d82dd04ea43cc3e487d51036249c14e91611b8924ae033812b00d24f7c9e48d36924f0834495481d870e0e922fdc069103a132c2668e90825717ec09580d9098e188c3128143053d17ee09580d9089e4f242fd81a9126e3ba409580d90bf606a41158125098e00e431186250bc217340c187f520d6053a2fdc0d902564f2449885fb124e169c9fc4931a04602aa494c5ad0b9d249e33889348bf7131c07780dd00ce06ac2fd4439920616b440f414d84ea3332095c0d9076e02ac21c812b279205322fdc5a51a9d127694f8670829b4f7c0a644998c4e19a20a6c1d300ce353c0a68ccb1ad9053611580671b1e156c04c806b1ac2069c092805d020e0d042da90910bd60ec46c987a91b0104ae24c84390156074c0d380d9024a0edc0a184c701de03740358067004a005c095849d091a14842e693c91ac2353c1158ccb1ada05341a081071a1602fc10f863b1b2615842f58928829b00fc31381251a9e08ac106814d0fd21fcc4008cdd03c2364c31d8d40893b332c24c8541098e04ac21c8067093a024c493449d8932150429584c7025610e405581d3034e0edc06c814301d6019c01085fb1a9e351c68185552772042c24e82390462354469f863b044a07e224ec03f00ce01ac6a28341024a131c02e849d0fde41ac18e8ccf1a8517ee24c85410a56131c095843900ce17ec493d3c91a15205631d81f88bf708ac21c81a701b204941db806b00ce017410680fd13921f549e4849d1ac20d046b6412b8a7a04aa2dac22b020e425224cd3df093112763fa849d0fbd12661db843900ce332c49380ab01b24f2424c834103a624cc083822b034e) (q (ReplayFast.packedGroup 6 0x30e41c4942d27ea2664a058389114d35b62e18fce914f14043c98ed3120630d444d88ab0f0224a4a07876b089e076497447c58b5a35b221cc4e90872312c5928c0328662b1221cc4e9114e10e43e28bfaa3073df460c47c5963a181ea198abc8873229c274902908722fdc8148b1928662ae221cc8a709d210e458b85010b5a16248c186490c0e4e2c7698389285a4fd458d8961160a2c8ca058fb90f8a50ea303d32b27564e7c0ec844f1d6510e627488a724ce0e24a1693f5156e26041b6940b25b62d646f193ad083e4f6c7be860723ae1e4c2278438a5b70e249fa942d1302502c3bc8fb92416240c45688ed11361cfc494871d089e300496d943b03b2436c5fc52678a0213a4453858927163b4c1c4942d24ce4ff41c493f502c20e9480d943303d62b0c55d894f1f9e1a0ca2253fda866277a933c5011da60e249fa81a72866512ca248ac3129e1e0c34186ed27f9229e6179029182a301428088a709d20e2450481611bc60e945b4901b0ef2076490588ad281d229e1c4942d27ea069c4d8940b114e4cac9d693db03b23df43038eb3089e4e7a453c1a707120fa44538fd11ef913a661d8c3109d2313273dc8f30cd913a62749029182d22be1b68ab889d32ca42748c4f180e0e242c48a0b02c20e94564901b06da0764a079267115d13a66278b291592069c1c4942d27ea0db41bc8c07136a1404a0a858928162fd49c58c251efa170c7e8852727c20fa4a2384e91cf5512e280858927162aeaa24d4151569511e28085891ecd51162e18f7c914f30142d6850116d2308c32588a6a88713fc82d54418eea1c7490588ed0e7950fe8f58740a87b050c3c853fd896e1dac37385c31fa24ff41f4543b8f0e1dac2d485c50b8617447e78143074950e61b68abca307460c31645258ae21492a1bc5ad0f2635344818909113620c42e889290286133c1d2829305cd50d62e1876aa8671624a18c36d1a9950361c4940d03d650b49fa940b0d521aac2398fcea85f22a4317542d82d60ab41d248a7914e3eba479c8c111e550ae2c4858517e540be2d9864b205d50a69a486a8a84f1204356521f83a6487aa12c36d157d174e22785d2a84715c4291542188b24082a0fc5c1270150762be86490cd9505e34194169f6b3ed4a0dc36305a150663da886908d135b62808fc1115a22bc90588dd1ad9505e25b8fb4a82b16b4280940388b216142e78535111e227a96dd40325b5504e2d6862ea823087c111810f0181503e2d68fc0a81b500c80d86aaa5131a0c944540b8d121a1c9f052b58cba4ad240fc81f0f2550263bc877516c93bf63b68efc96e71de43ba8b72a80f007c05b84871ec950161b6926899a30db419045d399a2174aa01c7670d124a3a40fc81f1205500665685ad19294ff61e493fca607026c05080db01d24c0a9c7c02d0b964e3a9fec06b13a24fe69ea8402a7d74fac9f053f5813a00a494753d7823a413a8a3c34d076206ac0819146a05340a4244847509060e240b683a3238a0e9415293d720464f8281fc163207e4bac11153b1a1b6192c8c15029871205b41d185df238a0e942de85bf0b760a94156901b006640049d883e91f0e0374811861b0b4a089481480c0a7db19ec38e8704917719b445d8630a7d703b418353e9a77a10149f3c241043d101e2028407013e4f529f2c09d013e101a9f1c5b91ef94f869ea803327bf07ac94753dba65607ac99593ad03ce067a9ecc0e30cd14f5e8e28225043e4bac0f580dd00654f561ca83970065471604e91c4a79b1e349e4c7790eee2d729e2c26f04414f0e07a80e306f53d1e80885251e8e184a9dec21f0446043c13751d78ed21d848eb53b98f2e1e5465953b58f2e1e546164f659eca15329d8c38f083e1e14995840303ce4ec41838e7b05194ec620f838f08064eb407a835f1de617f433451d7a3ae1eca9d6c38f083e1e1494883e4a7570e3c779841f0f0a4ea62018dd90ed54e7e3b48ef3083e475e201835f23ad39ee3b48765083e39ec20151d78ed2475c201539b887a148a9c7c3950d121daa9c5c64b23063eba62fc5890b0a317a9c4c6890d064e5a9c0c6e70dc64df62bb84bca6e70764319536f84a6087a995c38f083e1012985c38f083e100a97ec589014a14da974c7650ed24b6e80d86aea5af1e0467248a7915a229c81752cf887a149a965c8a711594b1602780bca54f067430952a1a10213f294fc789252b1a3c3b5529193a2100a947c409080a0d74183525d963e2c747d78b1aa49316143365237889e177a91ac7870ed548a650f8617194548562dd805900aa177a8ebd1d7060d48361c7840aa4134ae49af520185263f128f9d1f326bd47d622e936123e74cac46651ed8b5a327e2d58c9ea3cf117c75951df8bd642528ebc6891cf5475622f90b2a377016424851b383b20ba420451a388be496a8bdc2971f8945866d885eb1b6d45161749208a27305346d2511f8b561ef281cd0391199444e33a87751f89442e35886ab090e48d2872c78907c5437e31e876aa1671dc497e478f8efa1dbc3c750a580a2030a84cc449270141f62d485d0a0c3210c193504b80a202fa81cc8a10ba940c62258694a057345419d500b8b9207d43204feb88be04aa7e3d25d0ba93ed63c386e09f1f110c2b785229f1b1e5433b8f899ffa1a6a7c3c449027e40042944f7d8f061daa770c0e101c6) (ReplayFast.packedGroup 6 0x503c319850518820e245b187790b5a482c453829311da1e344818909113620c42e885cf02860e8c1f481a715820db43a0943705ce163c9e048a7871250f41d2489f871207bc95a901b183a0e940a18e808c0f0c6c2bdc02518850c6e303857b15be0c6c44f921b05d2350c0ec92b50f0630dc61385ad19124c9244fc41f256a30dc6138b610cee1de49008389074a050c4534607863630322bdcc3b06372b7c18d938e8a8f22a4a09431b8636151c2bd92b50c0e2c722bdc31b0a8e15ec95a8607185d15ee30392b50af630b2303cd4303b2486c2d6883305260a04183835f240a1924a0988ad1192482c3a5869a8af74ad49da8d4303b2486c1c48783062e1c6c38e92050c92199491d8ebf0af616b4a098833115a0a4c974457ba56a27441c493f5132a30ac5f484b71dd20a3c346860727c22fec05b847b0a99151e2a3841f0842108c1c493f5256a227c59b8b0912d216b43bc8fb91066482c4818293203622b4463935724b62cec93881d9240e18bc595844f165e2d0427f86490b3615ea44fc89f0b5a20cc1498b328d43232c350489f87122c1c3bc92bb052651022a3c5471896151c20f92b5185e16b4419829325761de45b44547883e108421192b50a8e107c210842307124fd495a8c2d16ce26ac2d6877910661e3490582932036240c4568b3b03b2231c92d93570c5e481c6019271089e2fc432484ff0b3631142bdc4b7241e1cd42bd454787124fd43ca83170e361c742a385ad113e47d48f9844f10660a4c80d92bb1c3207643bc88c512d62d5c5b28b59115212dc2cd862f240e192427f857b241d20ce1c483a502864c043c9454796be1de481492ba86372ca462692b527721e0c6188c4f06360c5e3b7831711be23ec7c688eb11ae1cfc188931a863716b48fa8bf5136a0e249ef93f50e361c7462484b715920a5c1b68e19118a233c46388a9106623ac1718741056215f42c48f71180e1d94347868d25ce00cc0ec80b708f6151c9034317863623ac46388d91c320c5c98d538f982e304c58c8ab91f870a5c599cb330f25322645588d90c5e4c6c324871b0f65248619f892090a70b7c4294b339f86386256fcadf19120e245998c3718361ddc2d5878d1e6f240c643c8c7113638649c785d09667322461d4adf991232546438777192619dc599917b15bd32360e98224991310e41c48c890c3e378c0b083a50526406c0ec8f37191a512279bcc31184a3cdc6264c8d8ef24f3464689030286231c1d28293288d499e3bf817b24cd51265af83af16b9511ea2383af1c323082a23ce19185932363c68903113649bc2e885ad1831322621c83890c3e378c0b083a50526406c0ec8c1716b61de491788c711563f1470c8757191a3224325862ea4cf192c9335441a0060e94a1dc16107d150364508928a4cf499c317521da43a14d2a05c07b05cd4a461c792911ae546ce8d98632a7bf00b49ef5407816e08929fec8c924e14fae0ec821ea763232445f454789fe151a9cfc67511ed4e3e0a190ce9cdb162424e431b8cee1cfc189831b1cda4c6e33b8704a5cf4b9c94753118f2a3ff49af52e99192386291dc58b24754b6e33d877d0e3a4b2e15d86bca41f079c04e859b241e4ac20dac1b50376087a933d2cb0be1483e0588546a3af15c433451838ae64264294459b8b32166a8a2c1d921b53ace0f79310913f140422f89291d66227c0ec88dd228a102282dc441091d40a658e829715793cde33b869b21b622a44624f0fa382131277ec76f1f192cee22f89291b261a7a496c45f23e522be018938e903f0d8c3ed4025804a10e60f783892036400c1d2816126560fa2012d029004a10e460945d38eda4c9a21cc025185a009421c881f167510e621c8025189910e601289ab0b5a009421c838927ea501ca0585d320360a940ec93e1075e51146104025a052009449688af181524b68148025181922be01284392052501c60b898916320e249fa940b182a24b4357847917ca162c4578d4c925b0e249fa940b20360a940ec93e1288a0ebc6044025887200946138b1d132a0e249fa9407281630c449685d30b5216ac8c1492da80e30bc618838927ea502c15293e12872511460c8777241623b439f87410e3a162c6158ed117d100960128b1f103f266421c940d07124fd4a03940b0b5a30e461d85d3203607640f5881e8ba70e241d286af0286174a40fc6a71f9e5094a228c1b0eee482c45688ed240e510c3a044e987d20e8a012c0250b5a10e41c493f5280e2ca44b0940b09d2406c357844f103d13a64b08b290b5a0e240ec81eb075e2c6ca228fcf074a086c79543af8eee483a012c43907124fd4a0383af00460094035806d125a3c3c4d889b512d64fac3bc921b0f1a1e9c4818eed113626944949441089e416a1d7c439075e0e249fa9407281613a480d9003074a1abc23c93ca89d30e240f584e903b216b43c98f2b1206086c45583a5240e436c3538fcf09fe15142be9445184650c455d44e983b2313c27484791da21abc6248ac91f9e1c741b6873f11d622ac86d9445184913a60ec8bf50b164ec46128f7d1fa2170c7e783a527961aba1d7c5ad0f2a0e249fa9407281a008c012806900d601b449693eb24361e9c37289b1136a26944b5871d1dfa3a841d78f36887310e461b84392052303421c8c27087213a45fe48a7a6362d82274c4e90872))) (q (ReplayFast.packedGroup 6 0x384a733c1ab035e399aa76d009030553ae1be8d54a9d304942db85f0a9cf076c86d54e5825a04942e854e387060eea85dc10104ba42ec03f54e189963e52a6fc78300da01a42e0865d0c2553760d581a91aa5536e1c087bca6034c043c654d98712400c1d294d7839a0fa2a6ac5eb0fd5534e46388d924e2534698d829305d20cd29d9c7892765357e1b4829305b6357aa67c1cd0749533623e9340a9971b749c754c987ce0e8a1bac34506e951ce0d49472a98f02ec2a64dff89be37fa6fdc0fd1bf54afe01892be9e23018c788417580c205d2315c7970c5553161ca8402a9871dbc99753d180c64f42848c061212147be11691eea7ff01849ff50a78d6e4b6485382c6a9831adc85e80d8a8e708aca3954bf899e00f403f4e23904e1f3403e800505891fae0d68e23099a402447f801100061faa688c0951a2152f60259044a9771dbc46f52f98ede4be280fc057203e05c2a5cc049011550fea1f878c891b015c24654b7823a4312a5ac2930d3d203e2d681470ba2203c70454b386b24b22a58c04d011d52be3898dc50dd54f1604e809b278952b604d80a10a9952ae04e80a10c8952a646d91b70a89529e1c8944ea92f4f54019815503d61714a4b54a5821a0302a51c68708ea1aa2a47c0df04ca523a3ecc0ff0fb134be0d781a91a5d528640187c88db71b6c3b5415da7aa05727b6c4891ed9527e2dd85bf20b105767d9815d00650a8e34482a30d55527611e9058a9370e4c82c5499806607ac2035497831a0502a1ac78b28693bee1568efaa92b2fe422c8be6a8070894110815b28054a2e1c3928aa9270bac1904b098b722c22a48c4750b7a177a74fc2811d3d3ae63c38eb8a807027401950f98b0a500c29a875321f13ca67948304a78b036c07293c4a91f41641105475814251d2824c161209152361278404a91707ac0ad8222a9130584137548781b6039c1bb548582b607b4111541f8ec2507a991c1ed26454d962e09364a9070d4c1ac8712a90309140cf507581e241d2a3fc281061551f61c483a2a8f7103498e5479848a04dc0ce5477848e4162a3ac43d00653a7e07a83049cd73a7c3358e6aa8e704940c1547186ba0c32a37c6ff05dd51b62248520a8d70f8c1ef824b033d51a6a2e8d6da89e35b2a33c36105a551962ba84bea8c7079410f823f028151862f58d10a8bf133c173545d870e4d92a2dc5130a8951662e481ed193e515ea118644993f18fc320852303da400218dc31b193e323a9f4c1e90c8105760ae81eb0282087c0de93e89df73f3ca208efaa8ab1e241c8876aa8a751043b54efb82b60e8a778c8d70e0935a621d94409aab35a46aa8efb1de151461f18f9d82761daa6cccf9d1b323e92a27c78b1d71513635587670d0e1a241d2944b82b600caa20c38b071a00ca7b6c4751ed90e461c89440a213014c8845449878e1daaa23c603286f17dc3b54eff8eda3bfa6b4d4371ad151061c980329ebb3d746c182df1e4150f669d85eb1b194e3e1b182d29e07018c7814f6d82da3a127abd38f27793c6e2c286709dbb0e9c1d2838707d13a169a783a5071600ca6bdce851e363d5c6bd8f6d0f7e3b72a1bc2e105b6356aa17c16d074d098e0f48263043d4fd66be8f5905be3c729f5c78b0b8a0e4c3b553e19dbe35f47438f6f1eb21efc78e53df844a088c1319058a7b70aa419d50518f1641429e6c0bb0a954f060b083a69ad33c3477d8d6890e7019443953b580ae12341c38440a75b066c9264133826604d43b553ab81c603cc1374f1784ca3c5a9c7c243043d071e11081c7044520de13c883699e733cc93453238b921902974c35906f94a7e2c58c5f18a14a4615486aea4cf16b475f523b8f0e1b8a907c67726b144be174912ea2f707bc322512f89fe1c1a88fc43b09813e3633b87029e8f0e94a1d83a0983316b42d58c189e8b1dbc9934c8988be3222745c71d1d153afea1788fa9d0341a49384ce38846079c2024c8988ba3152453d2711891227e3bf912e863716b42d98c8a862f1c7418b4025914e009418d8c328af7184c25b862486370e2418d44398eda3d1218dc31b0872227c6f193da887310e418d857b114e00940b683a3074a406c0ec8c8919c53496051822499c730a41d78c1c9913185c1f4457b8af6229e1c488a68a4b14947a34c2b8f0e1dac5bbc68d19c52d7e94f803296bb07bc2024b2b8ef22b7a453c8a7186e0c6c595867702da0e9414986a0968311c42ef4b378b72177c30a8b2f80b2123c01882ae9657229c61d4b098f0e3392583d3eb21b52b7e33b917a8d431a8434d489f8c2e227a453c31b114e05b41d2901b03b22c1c1d78adf1bc6185c61082930cee4c8c5ae4b07914e05b41d2901b03de0a4c56f8de3185a185c95d87770ef22dda56fc89f12d305b427448cfa566140446288a90c6123262d99266914f313433b816d074a406c0f781d905260e8c012869b118a22a461890db184a185c2dc83e90bbe1e2c02c9174913f4eb49ed85b90bfa4eaa419c1a707d11f1688f88c48c0f170c34692348b1f117c81c8d248a0b170c945431b863614140128c328a0b0c6c28280251641141630380250636303c0128c3f004a141420f878526564c2c6f1929103b207bc0f382e9185216b43e28bff10660e7c1408307055e038405b826f044914161c48b630ef2227c61485ad241622b4453901b03b2) (q (ReplayFast.packedGroup 6 0x1ca2718cdb9068a1cec2aa9547284618ec37d8d9f1c6208cc1188da31b5a36748828da50d6e0b6c392918f058944161ec888fabb236aa1b9c00d068a1cec085855500ca1f9c882886306e61c9a445d2f11b4d14e61708da286e710cc2168437001a042c2aa806519aa335c29c888b111e235c47a870706260dcaaefc24b22cf459caeec1c31b55576611395d91b4245340dd81370346367c11a95db8bfa36daaecc2291b3e070ca3c50bd8f6236ea701c441006537a66dc95d9098e476c6d784e709f236c470186b7085a42f46f455d9822e568eaea80909bd3476c6d78117012e0d3c03186b71232158c21683a9011236846d58de9037e36b404884c709f2129cad18db4abaf007c7f355d5837e36aaae9c6b7085a158c256514984ee4522ae8c1d520254c3e363930e92bb1bb44ae55cf89b2333aae6c0af04492f263ca8bc8ab970e8482395c980aa05c2ae3c5ff0bea1daaae2c6050c16415285cc1012171570e308876a97931e5c3cc8bc8ab834abc7234e51ab8239442988db4ab8314cc2968db2aa2b0d0c881515d820a4574a8a55bf835a0612adec57729961b7401884c49a3b34746605493812e524aaddc059092554562969514831306240a055b983e6350aadbd09527fe00442524f079e0e3c7416e8d7cab6b10241238402aaaf37d4aab8d0c93bf277c55f8257145538ee0ea91c29c6b38ec69382df1c6956ce09e81f6a9730464a5c55b1899a13246c455af822e56b60ea8090a46b01340464f398b7248d24a0c94112c937ae0b091c4932f0bac79c49758f321e544ba49858b1219c24b7c5ad028e17424a0c941135e265c4c2896f1b970bac050809b013e02740528deb1b9614040ed8974ab57120ca5649738f2e1e644b955a98136027c19b55a78136027c19c5493869242429c9c0a1013e4e4a778c7630ece1b8241fd49305d63bc441f53358ab64cd270ed30308f252b26eac2091ba9374e6e98e1cab4b42a425355a390f2556a8b1c09f013a458a891c91722463812ab5c7810d1655aaad0c8db236e152aabdc6832af525562418955248d4a563c092949d230ce419d8e9122314fe601785c71c171914705863e880f101c17c93f8880f00cc0fa8406ab3f11c4289854cab3b027c050918a92570bf4495959b8672044405f55998f2a4c72acbd00328fa0154ac055958822237aac9c45f26bd564631d8fee87db0fb43175069a0d21a62ac7c013058956363e3807cab1721bc4345589820a52faac3c2812a0156160ce802d05b148ee91d8f71096e1be2ac1c68b0e25560617e8303055d4b2e3be92caaaff1a2cabec72d0e2523761b488dcaaf754cc3755579852e3862abbc4490c6e14a2abac133006555ce14990029a071914681863ea9271034a495571851a0c1a917d25b245d0f4e3b586eb20aa0f4aab7c7992adb103c98e556b8e5a1b828bbc01d22ed0f4e1b083d305a155a602780c2aacf17e47fc556587160e82ab1c2a927ed529ea538032a96715e4a594d8f8a2e363aa46c2492919538e3c0872d0dc53c262e0946c9def0aeca714d599dee3c246ac4ef79dee0b7c16e8f009def3bdc1708f149a6b017c03080651a69558616d8d62a79713bc9e5555f80be040c19f87e2a94b54f4170836e9ec716ec1c781f51ec54e663bb864b20494d862178509273211a2023c047294949960289264a5734ae49b053198b664c6286fd0df0811372610682031b915576289844c9d63025c04a8eb09b2f158c6cb555b845a04243f3555986be0c327d1c56909853cc67838ea99eb20b6c78e4e1f8ee2237a6ebcf311f321adc7d14dd19ba208241018dd69ba337441068ea89c3b38746d84e179c2e369270ece27040a387270bce17040a387aaabc2df1bcd54f601d953caaab00ec03f555385be388aaa8c2d705a60f3c82a554f8dce207c370554d851a0c12aa5c24707fe4742aa4c7ed02a5393e72984cd1c9d551e2b8938caa8b0a1c36582d2aa8718a432a5541851a40b2a9fc6c50ed5395e1168e56aa7b0b8403e553b806e01faa9cc13b03494e6e2b3939aaa6f07dca9ac01b2a69382e12481f69a5f09340d14d179c1634bc68b4e038ab2158c7014b71941e31c40bd8b70aa6b00bc24750d5845643540c051c38232470aa99c28706b60b42a98cd7500960384840552f86aa0df2a96d3bd047e087aa40c137290154ae08a826eaa5315bc22184c4aa4f003400990a2aa4b13bc37b4cb9887a508a655c5650ab219b263ecc7d1956548465c55238aca1caaa84c06100c60efa8bec3bf2a1201848be55218a2e1912a8fc12f034154761b182d6aa37092c0d1551982d20e9aa8bc64b0cdd54562a98592aa2751040198157074554463b792fb0e961d247c4550f82da411aa86d4790c25542e3b286410c8a112ca11550987760efc11b8182aa0f15c429055058a221532a81c51f0c7d534620788de91bb19dc46588dd29a21a6aa80c05928e9478e32e91e2893b1e6412b840f093953fe18082f5004953f611e81f6a25b042c89654fb8c161814146510380be440aa7cd05505a9251e04f809b0666251aa7bc6d1234d53d6a3e902ca9e735842628f0f00620f3c16a47f78232019c12787f6a9e3027c1ad80f6a9df156c21984a4902b04dc40a516d847245b2705c1af035a382a733c6850e2538a608180809c271a2c9104d3980d234e47338e29035a) (ReplayFast.packedGroup 6 0x1fdc6d7801d1b6e10b416985eb0d66126c0c2565d8d66373c6da835b1b4e0d546d483631b76018419e80f501c24b8cb1488b721521cac37f8db91b661b446d884ab095a131c21695e3abc616826e7c35b1b4e025c1aa8da906c636ec030833d0216156439d8dcea7f70fcc0f150e19b761cec2ac810b0d660cf407a85e1096e43846ce8061046e596c6d2835b1b4e4fec971565b846e01841d893bf215642dc412800f05914efe004800b277d403e39d810b067a0d841ae8da51b4e57b4af78da31dc6403c47050e189724382b2cc09704f205349d28da305be44d467f5657867a0d541ab8da51b5a09e41d8938785921fe49c356559b76158c2b2855f1b6236dc6d995830cba4042b29d0071b712a26199831105c22a22b28c8c310261f9443083a9079a105c8ab8d9d07d6367c0d690912172048cb16564f845608b4b26cd9d2c970f646d656498bd644163d88db69f3b04e47ce506f822e33fc01d811f1b6a03e406f80d70aa615542ab85591b6636c46db8dbb088618349be9529098e441436e83a92c3e3694161906f0101591608b8cff0236368408f8db501f20384b228da52c92591c169564981f2045c67f811f1b6a046c6d096451b4a0384b258db12c920b4ab25c11b1b42045c67f81ad0456025c02f811f1b6a03e426687eb0bd655546db87c70f96230cb14834b217a36b2b24c0f9022e33fc08f8db502363684b228da505120a2c01880e32b8e1312b23c5530aaa155c6d98db11b6e5714a945645812e06b4115834705ba42349f785570ab236b485e8db6ac87069c0d69641833a3672b1fc33f0622444486c563d8bc217acb0351e5847208d41178d9d1b3e36848f2859719fd58eeafb8fb12c731b2c6dc55d78c1a36daa76d6211b6953062ac8db4a293139c6dc4fd78df60c32270c5e102321384a608db10ad24524a7686b31fae575c6dc514980ce208c413881b201206140c183b100064a646d6809d226a091c94e8da301ee369c1ab91491b5153b69ce91351b4553062f084e102320d3c35b94c125b2574c6d98daf0ace0af2a60c87510ee4024833818309db003c16244e1898e13842768db11b5e10b42b195d3298221d400794ecac6f58dc27c8db8ac6f0464046804b1b460b6cac2d5851b5158d627386d1250a12fab19c0190142036c6d98db9011a13e46da84e72a8636c2b18c067022e03dab17c3eb2c5b08040fb562b9b3e0fac0fb5629812e0d24855511d86820d1c6d4911d1b4d589e1e096258aaa154c2ac8db11b6636ec8c79528ac474604b10c4df1b71587e16e961d9b560f346d2561b837a43aa946c44125195866035953d00fa368c01a827f007a00cc2208daeac2f08dcb0acdab079a3672aa1d5152a85583e113822b045236746cf81c10bfa04dc0cf5543821201942a980992c1e36a4aa29543215608bc11582291b6e36746cf81372c27070487556118e7642f2b07c4fb2b0b56bc6d555438aa642a4a7785e10212019404c95452b0a36dc117866b0bd61f8c6ce88b503825204aa18d9eab0b42a4a7785e12b0a08ac1148d9d1b3e5754a405585aa8a019404c855302121f7c44190a92bd2154c04c84fb2026368c89c8db1230a02446d780df01c6132428394ef0c4e45a289cd27f0d661b4489c5545867a0cfc1a083451b4e3694aa28dbaaa2b13246d7804d098e4b46af4808e8bf70d042aa80650216038c2bc85731b6e36cc04c89571b4208bc33588c32156224c8548db925a213246d795e90bf54b462aa859129de4abc2f585fb038236722cbcfed00ca36a408582e1007602043e3886f2106165c6d2834104ea579c1618dbb075215e42b98db71b664b44a778239046a17846ce92811b3d165e7f68da902160b8401d80810fa2225c3e7884b0f8e21bc2a885970d6658346dd85790ae636dc6d9809929de17842f58d9d037a5614a4083d91b3e36b41199514ac1b36a4170810b068a1cec97883712c170c446d345978aa2042c8838db30ae636ec39d837386e6165ab04c115078233fc7f682e1007657f2b03c1a51b39581613f8289074957962b095e51b6d580e1208934ac03019c88a91191b4a37a46d355ff885a36baafec1050101255e4ab8db89fdb13342648cff1fda36ba470c31105b60dc2440d5ed1b4a09fc08588811126238485488b70ac60194266859706e61acc97892e11b4e0d849718dad046e367416a8e31879a36aa1b9c4cd0ac623e488384ab06e636cc3288e311b6d57ee6ba8da2831f063c1f055f9aa6657de1e48daa89b710cc2178db11b5e136c91a55f581c60d741384ee5812e3b92af9c3a92be3369c701d27b1b3d1ebe02c8227045e08b411582291b6e36b46ce8d9f0ad617f4034809d026e19a494087af0c720f547fd8e02ab1b0b1c84990830002563284fd09f1b7157be16d82df1b72368c67f95ed213e36d2af6cdb92bce33fcaf5d5d11b5557a60ea8daaabcf042c1a782df099a365a9cdc53d273557962ad85551b6636d405087f6abc714f46d755e18c764042aa3c34100c6428c3f2884704e609e445b830f1b4e1c9493b902d0df60fec94754238e4a14ac37d8522a6f708ec1198db70c76367a8dec001001646f28c7c6c91b7144160d2937b0272472240ac253045608a46ce8d9f044a2052718c555220a238444090a91126129c896842b002610b42958e311b5d44161a2873b0aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x6b46ce519d851a0c328ccc68b0e1a1b8a87bc30d0a520fac8cc50f1820e040c7f0cda112ae33fa094c2410496091c6d0966f1b3901e603c8e312aa901e609480df1b723f8403c449babee36b203cd55500f236ec6ce80df01e243c46d8849b0d660b4c00e91cca1e303c4b02841d8da20b4a094c0791b76367467f81a1083a04a203cd5c501be0074b358079083a367203cc27f050e369c14480791b4208f41208d9f081636b41f9919d20e7369c6d18da906660c4454241299b4209046d682431b6e08f46cf90f12b8a36ec2b283510252040c83950f19b4209046d6823d1b3e01e414482871b4e102c1f98a9e883b33fc03c8101035a10746dd95c504fe0a1c6d18da7007601f43e387cf0fe6212c87b90f11b5943de11382472cd24a640c1441d99fe06b408082272d0a59dc87b8001000600ec8488da3068a0d2cb388da9083a369a87bc1ad00f259dc080822721ee01f400492eea1ef068402f8079044e0404b3b90ff2116367c1a882471b590a7607980df09ca0a74046407981be03c48d68d9d21ee01e4aff82d1003a587eaea9080abff46b4b0a50f7a35a367406f80f1034e43dc67f9081003a38c416854cb9b72167c6d450f7a35a367407881a11b7636ac87b83cd1ae946b607895ff075246b467f8079034206b403d8dbb1b4243dc11e824304fe4b8494c8db729961acc6d8916d0bd615843fe8879095557fe06f80f105a2007413f95ff034e420467f81a121ee36eaaffc0f105a200c403c95ff2c6a36e2affc0f105ae58e407882d1003a037c03c808d05160b5c27d87810dc146b6aff86b301be36e436586d11b7636c424d8fe1834e46b224dc56301be3f846d783a912ae3684078961f1b6a13e424d8dad2cea041c8d58da8ac3f158c2168109099259d42538dad10ea091c1279009253245b46db55ff81be03c4169801d2cd557e627d8db8a9e7158c6dd4079844e03c467f807925c20b4c97882d71b4643dc6d383a905c2587c6dd8097069636a46ce8dab079246aca798db51b42591c082823d2532424203ccdb919fe017c11380df01e21acc36586d10d9e36ec6d8856300f236741258245047e36b46cf8da106a202540808ef50fbe1f946d790ad116e1ca4afc82d12a6609cc6d382ed061e0db41bd8da8abf303ac07282cd2c3e0f5c0ca928d1b4501e66dc86cb1b761b446d8856319fe57fc03c8db7049e090cafc55ff99fe037c07882d104fe368c1709682abf353cc6d040799b6217ac6dd86b3044e0ea40c287fd10f25a042568079001a00448488351069657e46d655c581e2563eb1c82d2a1e31f74878519da33a36e287bcda305c243c66dc919d1b5106860d090f11b4106866dc81a701e206b46ce8dab21ee36941e682d703420b4436785f720a943de07981a72d0a36e40d68d9d2b8a36c4080822700be092c6d68351048a367c04a90ab104a42a487b958f0bc2188c26384ef2bfe129aac7ce01095a01ecac755c589c6180431150f78d661adc87b8db0a1e35a146dc805f01e208fc11e8243048236746cf8db71b5a59fc6d2967b21e2040c08295c51b5143c61a88095044e03cc3f3891b10c617842f587291b621acc87856858ac615942ac855f1b6236dc6da8db309ba559a839d0731b5159fe0d68da100c2037c078967f02065a0e1be8da8ad0317ac255567f848236b41a882431b6e159411e8d9f012a089c07887e30fce217c4318db92cf61ca435982d725e20ea4b3ed1571b4d59ee07980df01e23f7c6d4873b1b6a59e627a85a4acef0ea4aaac0f12c0a0b42a79cdb919fe04046d6822701e2017ca7983a91aea54cc16b8da31b4e1b4436582e11b6236ec6d485632c521f2caaa84cd2b8b46ac6da54f39b7233fc0808dad01e603c4b388da305c236a46d5919d1b760d44b3a8db10da20b4c97894f31b4e1784ae280971b6e1594739519d81be1b2c8ce92f1067159d611383510ac659d42f58db70492367c94c8095212159d69ff8e73012e59ce0068da7095a1acc97856719b7233fc0808dad01e209fc6ba939125c236c43c486cb1b760d442b181291b3e09243d9566fa1ce367ab33d53d1b450ed6a9980971b4d04a60948095044e03c41da508d87520b4220ed0cb083a4b0a0bec6d11b71008e1438da7012e09fc6d18d9d2cce0d842f58db7049e09cc35996691b76158c011966f1b6605f46da83c1023e36846d482e1211959be071828705121a3c94a966d8e2655da011cda31b3a17ac6db82730052008c00e80f70ad615c46da8db302fa33fcb35d5e9210105f621980650076441c3e0887102fa1ee2b34d6390bc200c4b3296491b61599e1438da704fe368c2f080310052008c1a58dbb2cc63fcc6db85eb1b621b74b32c5770989598e1a58dbb067e36a4b1c9644acc3092c0d255f9abf2369ab2fc34306a236a46dd811f0ada4452a62c3e721953f66a998da68c73069c0c0822b03a636821ecc9270aaa0d5408284cd07b2597c01d8fd887b301943e387cb10de129c35992f105a60b5c6d3802d05120f641ee876b1b5a58a4113823b046636dc6cf8639298a4162b2fc4cd020a155403283552bfa01fc0d394811b3e025489d86b30d96129c6dd90a903420f646d68351046642aa0d0c2d1005a068289dc35525da0b5cb0f8da29fb3368c6d583cd21951fde08d913a89370d8408c89571b4208acb198fd9011a) (q (ReplayFast.packedGroup 6 0x6b486a89270f8e1f2c43787f32b7e06042f0800900223f9c6dd95bd1b62155447c96290d66222a493c105297e36bc220807f098e13346d88db9124e1b44ae384c0a1ab08dc03081050002001c001803b0302368c3fe909725da21e435988f91b621b746dd8fe78ab20d448554e299b5a08b46d0811b1b5a08dc6ce822d1b4201e40dd826e92630b7c71443d99b5e36c4216855500ca0284263810500f215c47f38dbb21aa36841ec8067022e58c488a911906ae36946d38dad0d6e08b4ad2962887b302842b88fe71b7643546d08db11b5e131c2be807919fe13f41ec86b30d6e36949768355222a249c6d1805b25e235941698da7005a5914b3689311b390f66216855500ca041477a84a7034e06b443c8dab1b3a17f41ec8d2f290236941e58d9f069e36b404a955aa1ab36c42aa8daf020a01e44ab811b19fe44546d286b71dea43160d3826e9fcf15c46d88daf098e15f403c83592c6213f47f38fdf1b413f9e03c857106b258c467f8555020a3f9c3598ef5034e06b46ce80690bfa43ac697801b005e04ec36094549fcf00f4216855500ca041469f87b11b4e36b404b822d0692440c85587df0f9652fc0d381ad1b3a44ec8758da5024627327f0c1050afa36cc72885530b213aae2f086270ca537ce3598db909f61bda6f2c3651a4135161ac90c498a306f485a457f8dfe1caa1a5c34b28dd1386a978da4853b4ffc25241298252007c6dc8fe7003e37946d484431b6602646da8553049f255c6d081072c1e44e4af58da282535194094822782fa3692094c575097a18346ce86050bc251943598079025236d411381051b721b248038dbb069e3444b2d8d9f253636b2113c1291b6a156411342438f6236b2094c575097a183409482279b76333c6dc41a1a0ce34da094c9571b423674115963709c101e611380791b4a57146da81050252068467f89571b42090c6db824d049e09246ce8dad1b3e4a641a683b1012a0a74848857f21a90a761218db7034233fc09484c71d5636c407980df034e022c00f91788487068467f8129098e57146da81051d5636c403c8da5044e03cc06f85570486069c95e808b1b46007c25f86b318a20534a654243834233fc09484c701be090cad18d9c848757146da8557034233fc4ab8da10252131c0828eab1b6201e46d280f30486091c6d6834d07620a7435984c311b617846d980991ce5090e0d08cff0252131c03c8da504860d04ac242439b3e57146da8557034233fc09484c7020a3aac6d880f301be34442f084bd1b56007c0ea808a834304a426395c51b6a04147558db100f2369407984cf1b5e36e48d391fd1b021acc36485e10c0236dc6dd8d9d2bfe06841a7965b1a2236b41238d9e825357146da81051d5636c403c8da5025215642ab85531b7636dc6d9824d049e092412184431b3a36b46cf8da10762351467f81ad21ce40246dc87cd2b9e52fc6d74d45ab8a36d409485531b66155c6db8eab1b621394ab34129825233fcaf481292cdd0a7603c8da52b8a36d4082834d1d5636c4b2d85e105393146ae28db5020a3aac6d880791b4a03cc04c8095019e36cc6cf8443048a091c6ce8dad2cb6178427284bc825304a46d095c51b6a041403c8da518a2025400080091b3e09141238d9d1b5a06b46a285ae98a336e47558db118a236ec36484e30ded3146ae28db5020a3aac6d880791b4a018c11380f303420d3c85587cb297e01fc6d780030876136425e85e1212a21b63008d9c825357146da8105025201e46d2822712ae08fc11e824119fe36746cf92991b5a02541a683b1222e424416f81a11b5237cc6dd4105820a04247f0419192ae3682094c6b31d5636c40948cff2292064215cc28106560c1a0c8c9571b423aac6d895c51b6a01e46d280f301be12fc26188db003e10ec22285e11b6615240458099255e069c0c88d9d27a236b4123824f1b3e191c6db862918a104a63598eab1b6257146da80791b4a018c11380f3025259c425f88db085610ec6d98daf01324abc01e90ab10da11a46dc86970df104a603c8da5069a0b0415c8dad235a4734094567b9b5e59de8d38db8ace33aacb34cdb12c8f138c6dc4eabab8a36d403c8da500c6089c2aa96471b3a092c122824d047e36b46cf8db71b420d3404a866b021242ac3f188c32152217c449966919fe13342c88eab2ce236ecb3b86b31b7213bc6d7803d1ca2440c69f82bb2cf959de253842d1b7259d62778daeace357146da966919fe133403c8da500c6591c6ce823f1b4204242aa82451b3e0254113824b1b5a0d3485587cb2152068435b807f000e129a755c0791b4a591c6ce824b1b5a0d3411382451b3e0254ae28db5047e368408480632cd233fc2668555215642a4b3887b7094e0b742168da31b723aac6d756718d661bdc6dc566b807a36ba32bc66b0cad59a6b238d9d2bf20704b355647ab8a36d42aa80791b4a089cb238da1021259a42f58db7049e09246d68d9f25320d341d880952122069c0d6966f99fe57e4b35c0df012159a6ae28db52c8e36842aa81090fd633fc06f95ad9b7213ecad68daaac8f57146da855500f236944ab823d0486090467f8d9f1b6e36b408285eb123557fe2b095ff1b6158160df80909c7738ec6d555ff8aca15746dd8db30886333aae2cdb901e6037cb3c555589ba16928e6d071010546b6120824b1b42) (ReplayFast.packedGroup 6 0x22e2a880e3094e23e42638cff0382022a0c5c1371b3e0254064855101a2369403187e3210e1f9c44483ab1b7642ac85480e304d236b4091801b005a36cc1d9830d07d638146db85750ad636c46da86b70866441c2538cff098e577c0c5808a876736cc6dd8551012a032403187e7111242ac85487e5116e1bec91f83b30c5236dc2ba856b1b6236d435b84330e4a129c2c3850887671544017801b0a1a142c219842f0a5636c46d7848f09b236e21d5c551024600b42bb85790ae636c46db8db30c523814219944e84d303446d28063026e367c04a81390192048c0168415046609a41e88437210e0eac2a885770af215cc3f38db11b6e36cc44486291c0a10cc1f984350a190eae134813b0272202c21b908704d20f4409b8d9f046610540688da5027604e4091802f005a209c30883ab1b66238ca508ff71b4e189c9fd43ab805e09a430883d1026e367c04a80c9046603446d28063027204ec41387e5107a10dc42f9087082a048c0168cd5106e52846d387ab04f20fcc716915705da1dac0f1841107660eac339862a906f018c37d87ab0ed61c2c41b461184d20f4409b8d9f012a032411980d11b4a018c01781390276209c3f38889086e421c20a8123005a36dc8d48db30c5238141f98da729421c2c37d876b0a1a10cc6d886112cc946a66cf88e31a5f190429448e380c61bec3868837906e369a413c8271b6e15842ae8db11b6620eeb3292d32b85209e2838db11076156c6d945078c1a599221bc26907a204dc6cf823301a236940318095027604e4064802f0fc6141c6db84370aaa154c6d88db30c1a4724a944437805e04e409d8269026e367c1198095019203446d2806307a21f8c013802100f2154407b85071b6e209c20a802d1b6a423c08c8da919fe0b7c21b8db10ab636cc41d86b31dc6369c38694a090771ce432ac7090f561daa283c5570ac236c421bd1c929da4e521e8c021004e01e407c810501ee15b46da4269826e367c119841501a2369409c80c902460084013802d00f236ec1e880f9020a03dc6da85690ad6159c6d88db71b661adc314826911c6221ca91891d086b1beca508da684d304146da856b1b6e159c6d986290196421c45a81e10caa080412c82691b410f466dd81371b3e08cc0688da500c602540648cd519ae5354a8a87e52156419c85483d10bc206343008db10d6e574c70084ad1b5e131c0098437086a428c16483b3075652c43de8cff120201ec3c68a2087a304dc6cf8095019208cc0688da500c654543f388890fca22dc833802f07a236dc41d86b71b6236e4a9484c1239a36cc26c8db50c52141c6d7483b882a03446d28139026e032401680792a461beca508da71a6e0ea441d81a287a3545401791a91b6236ac1e881c31a5d0f460688da50d6e018c09b8d9f012a032411987e520ce105409d8139003600b41d483d11a6e0b24849876b1b4e09d4af793a11b4636a434295812585545609c81370aca158c2af8db71b6236cc80b9528a9ab1e04a6a483b826e367c119841501a23694031809502720324091802f005a52846d3827907e620ec17682f31b560c3c37f81bf1b6633fc8c087e31dca421c16f81e31b52189c9e18528a9ab36ec09b8d9f046610540688da500c6025409d81390192048c017802d0ed61a2ca508da704f20fcc41d82f30dfe36cc8c087e3210e078c3138ff70f65460609c8137005e008401380790aa215942ac85630a4636dc6da8db10b36405c8c0483b812a0324091883b215a421c3ef81e30ac6157c3138db1202236caa50c4050619034671880d08dbf1b5c36f876aa89f14347ebc3eb1fad44763628db88db700b4169449b805e00b46f886dd0e120e4ca27966481a300b416840c981920cf401682d1019203446dd83510935194e266951519fd0346064833d005a563a067c6d50db50326064833d024600bc00d8021004e01e46d2834f069a0d041a38dbb1b5a36a46d380cf1bfa58c46d08cff01a20fac9ea83ff1b3e194c68f8da30f621ce46db880b027617246ce8529035a36cc87994a11c09202e9878db88ca736941a68dad069e36ec8828da5068e369c1a78dbb0e1a36cc37d834d1b5a03441ff8d9f07d60d046d48027019e00846fe8da1223a36d406b80d3024619ac3148e051016222445c850d0a16194c21992af032317848fe8db081a336941a08da900f2009c19e80cf2c6233fc1a68dad004237f46d0911d1b6a0d1c6d3834f1b76035c064802f005a0c3438584290726513c3d894cb0e5a36dc09d96651b3a53546d840cf9b4a0d3c6dd85731b6615dc6d884330af236dc010911d1b6a0d1c6d383411b520d346d680d701a60344067833d024600b43988307061a0cac1f583ff1b46367c13a86291c0a201440587bb117200ec32a8cff0cd6064288ec34f1b7601e42b6911ca9971eb4385876aa8df22d432c53ff87960fa2969c5730e124b4a9e8c23b2bb20f2c6d653878a563f6a95ed2bd05120a2cae352bd80624a6eb2384c0a39b137c8c051ad8de236e28bcc34f0bd61adc9c3513b8ab2158c2af8db51b6236cc05089068833368411583a901f2036c6d4836300f201bc0d681211b560f246d6965f083236e442e86cb0f964b84b3350e3835a08ac0918003253258b48715139846e1f2c03081052c52369c3e3800911860d346d2963925e1222e11b8061020a))) (q (ReplayFast.packedGroup 6 0xabc29486970d4e36cc6d784330a02132c01e846889b706fc840443785be587c67f43ef811601dc6dd83631b4a018c09b8d9f06ca36b41af8da707e609e41ac8da921e2034407a80950192048c0178823104a42b440190ab05e6078c2ad86fb07dd062e03b8dbb027604e4405407781a2022c09b8d9f012a04ec09c80c9031636a41a983551b4e369426d80771bd233fc6dc8437200a36c221bcda500c601e42b187df020a040421b8db480ef136c411808b031636a41aa8da500c604dc6cf83571b5a0d4c6d383f304f204e420580d1012a0324a8a87df0c2236c435b80d91bd236ac67f810100ee36840dd89f48c23022c0c58da9026e0d5c09c871b01ea00bc26290172409136e09b8d9f0116062c6d483571b5a0d4c6d383f306aa369413c80d101ea0324091802f215a200c17981e30df61bfc1f7c6270a5236ca0c5c18b1b4a00b409c813b1b7236ac1e682d50d9e54fa0c5c08b01c2006c0c582df2bde33fc6d8890d1b71062e87880d1011603d409b8d9f012a00bc0c58db70aca0fbc67f84351b62136c3599149097d136e21a8db121e203840a68da3229244d221ad0f10d6e05346d195ed213e36d21f7c0d100c604dc6cf8095019242ac85487e520ce01e41f78db10d6e03648498013000a0ea4256908b0bc2069c0d143ef81a204dc6cf80950192022c07a813b027200bc1f783f5898e594a1f7d11722061acc01e967a831700bc0c585590ac636d46d8860d2c45062e03190f101a2022c09b8d9f012a04ec09c80c9005e006c3f2884b20ce062c6d683ef19fe255c6d08df90e7636e46da95e919990fbe06881371b3e0254064808b01ea00bc03c83ef1b621adc84983a922cd0fbe30684c5097a1acc134c4c7222d062e07a835d1b4e09e406c818b1b61034604580f501c204dc6cf813b027203240178021004e031c11a8229046636dc6d08dad1fe6255c6fe83611b7633fc6d48da505be062c6d88d972bce131c2d28db4811704dc6cf813b027200bc04583f51b62034411a8db70317183426d40d1804e008403c808b01ee10d46d083c107de36ec3fb8da90e7615640c580f904d236b40688da5026e367c04a86112a8d10d61fa8db1086a36cc1f78dbb01a200bc31585650ab254548c08db71b6a1a2c30691cd29c518ae09b8d9f0452184421a8db307de36ec0c58027004201e404580f701f203446d28063012a0324091802f005a1f8c3f29087116e3b943958da70df643da308c3f51b6210d46d986b30c0254a21fac4351b660fbc6dd818b004e008403c808b01ee03e41348dad01a2369403181371b3e025409d80c9005e1adc2b186111b4208a43f283f5116e34bc314c6fb0e5510d61f78dbb0316009c0108079011603dc07c82691b5a03446d28063026e367c04a80c9024600b42af84351b621adc3088da104521f8c3f283f51dca421c45b8db71b4e38147eb872a8c2303e44ab83c11fda365c67f4435811604ec09c802f086a136e26287810ed61b0c6dc443587de36ec2af8027004201e404580f701f203446d28063026e367c04a81390192178480b8db7046a18a4a3787e287eb025484983a92bbd0fbe0c58027004201e404580f701f209a46d680d11b4a018c09b8d9f012a04ec09c80c9024600bc01687ad0f621dac6db823507de36cc2ae86290fc61f9c84388b51112381432c83eb0bc20fd41868da71dca1acc39c43f58df61a2c2869665086636c20c5c08b027604e40178db9031636c427190068317009c0108079011603dc07c82691b5a03446d28063026e367c04a80c9024600bc0c58dbb0d6e57bc2b18da92c6237f408f8cff1b4236d41148dab0fc61f943e0919f210e22dc6d983eb03c6189c39586fb0a51062e0458db904d236b40c58da7027204ec98794cb0e71062e0178137027204ec0458027004201e407b80d11b4a36e4987882701f209a46d680631b3e025406481230f5a1dac3d88db7046a1f8c3f39087116a22240c58db307df1c2469743b3879636aa0c5c23519aa335c21986291c0a14341f783f50e0244a432c408b84d236b40688da500c604dc6cf809502720324091801b004e335466b80e30aa210d40c58da70766136c6d886111b7645442bc85731b6a36dc6d982350ca610cc3f190ab210e42a4702808b29de0fbc1fa86b50d72449a308d5ef1b5236ac204919e89b70ecc0688da5086a062c6d382790aa2038c1348dad00c604dc6cf80950192048c2ba856f0aee36dc6d98dbb046a18a437f87e7100e22241f5891f09b633fc16f8dab233e36a21d9c0d11b4a10d40c58da7026e367c09d86111b6215d42b785771b6e191c6d98dbb046a18a437f83b315d518463088db501a2369421a818b1b4e09e42a88063026e367c04a80c90246335466b862b1b7615e42b98db71b6608d432987e32156428c84390a90d6a1ae470294ef07de0fd4893462b84f2154409b8d9f0192006c06c86b710563b9443c8235011636dc21985711b65184621a818b1b4e154407182691b5a03446d281371b3e0324013856922a215ac6d88dbb1b6e1adc11a8ee4886b01e40828db5086a33fc080843798a2368221ac1051c7636d20c5c2691b5a062c6d583cb2bb1062e2a880e301a2369403181371b3e0254064801b0fc61f9485587e7210e419c8548889075636ec0c5856f0ace36c46da86b70116004c06c95ef2d05) (q (ReplayFast.packedGroup 6 0x89e016822706c209a6afb82d0844f089c08290f11b6a36a41aa91aa844f1acc6d68db90d8a1b2c11381291b6236ec2b180771b3a08c404a80610192048c017801b0042009c01680790fca1f9c84890b710c221e40d385e10bd636dc134849b1b52423c866859f1b6a515467f8fb3220e18846d984ef07b1126e03b8d9d0d6636b46dc86cb1b761b141138061025236c42b18231019202543f288b707ea369c0ef83eb0c52392a0efc0771b3a02541188123019242440d380610fbe200c8f781df1b42080413543f580ee367404a82310246032484881a700c21f7c401919707e608048f7826b1b4109a61ad967c844f04a46d88dbb0ac601dc6ce8231012a01840648123005e00b41d483ef1b5243c416895330fbe1f9407a8da7100622dc1f981e30c4e1c4c294857f1b65068e09e813f0dbd04a61138cff0a0e1acc0d183a900ee3674064802f0042009c24d8da5076236b409480c7047208ac11881771b6e36846cf8575027a04fc93d8dfd1b4e36a413c82df058a420c3e383f5010504a603b8d9d0346126c6d283b11b5a089c67f81290a0e1acc1d48061019200bc00d8021004e01e43d582691b52241c6da8429020a1e049ea86cd05ba36e46d186c30d921dac6dd813f1b3e02543f288b70e561bec68f46cd805e009c010801b00ee36740d183b11b5a032428386b30252089c67f87ab075201e41348da908524f544838db5020a3b946d3927b1b3e050404a85c52146445c13a84c71b4657d425e42698a0e1b3436986d90aee032487881290d66089c67f82df1dca369c03b8d9d03460ec46d687ab075200bc00d8021004e00b403c842924f63aec6cf84bd012a09a2366c0c921e204a428386b3044e33fc16f8ee51b4e01dc6ce81a3076236b43d583a91b7636e43669547012a380a366c5070d9a1b0c6dd81a3075200bc00d8021004e00b403c873b1b6a473475d84288f570d5c1ae8da91b4e43c416f8ee4893705f42834227a292006c96841298036089c67f87ab1b5a126c09447ab844e33fc06a85070d66068c1d480771b3a00bc01683b11b4a1b74a9982d12caa373c7e98db48253089c67f85510a0e00bc010802700f204a407b929d06ca59546dd8fd3298104a68a48119025236d42ab8db68937069c272808e844f154428381a3075201dc6ce802f00360084013802d00f2126c11381ad2d0a36846dd8df10db21b4c6d283b11b5a0d9407b84291d76589a24dc507034601dc6ce8db90da21b246d28dbb07620b7c2ac8dad1b5247a46da42278936032c06a85510a0e1acc03b8d9d0192048c0178083098e12f42f081832012388c113449b8aa2068c03b8d9d0f5636d42a985590aae36cc6dd8db7093636943fbc3b104851eae01785510246035403b8d9d0f8e1fcc0c185e12c4212f235ccdad253a369a35ac0771b3a00840138079232a047c6d69115076236922c9c03d020a45742c98db30a564dfa283c02f0a0e591c25f450783460ea403b8d9d0192048c2a885750ade15a46db8db31b6a08e404c81051b56141c308c8332129141e2b48db5020a01dc6ce80610aa215d46db8239019215bc6d9809911861f1c0d1802f0bc205ec26084d709ca36bca5f8cfe834701dc6ce80c9024600bc0d185510aea15bc2b48db71b6636d411c8099020a42dc2f0929b034615d46db80771b3a154411c85691b6a041409180c90ade36cc04c90b70bc242440d384b50c45068e00d96470a0e36d40d18f2f19fd068e0d18da90a0e36d40179647097a17142f084bf00ee367409180790bf236dc11c818720121844315c1a7035a42d46d04611a1e21acc03b8d9d0192554c6d286df0dba04f46dd8d9f0aca34420d1c5071b6a00bcb2384bf097a008401380790346047c6a291192ca9141e0179647097a141c307c5f91b6d141e082802f2c8e12fc35984bd0b8a178403b8d9d0192048c11c8557216e02549df8d9f1b4a04f436f44dba9ee36e224dc077005a15642ab8dbb1b6e37c424d83932bc255dc0a0440b8816020224fc2df1262102e00282c2834701dc6ce80610192048c017840b06aa0d5c1a98da51b5a369c11b8097034642ac0828db52c4212f425f85e10d664ddc21bc7f91a6d102e03b8d9d0192048c0178021004e01e407b963101f2046c67f8da1035a08ac0c090912012025400087cd1b3e01fc09e813f07e90fbe1aa802d2119068e84b8825030e457c69b418ba16e03461d482d48117202443083b122ad01de0648123005e04dc09c813b1b3e025404580d100ee36ec1ac836506be0d8c6d48dad1b4e369487883f300c6062c0d18db10a0e36dc41d8db31c0a157483f41a39b56070c04580771b760d8c6d283ef06be369c00d80e106b236a421b9063075201e40d1808b00ee36ec1b18da506be369c13c80c9003603841ac8da9086e36e403181371b3e0d946d683f321e204e420580d1012a04ec091802d20e6127c0f18809210e20f43f182ed0ac20c3c6db82af0c1e461a24fc01b0116038403b8dbb06c636941ac8da9086e0d7c6d383ef1b5609e406482c509b633fc03190f101a204dc6cf80950c4e18443e487df0ab6155424f8db31b6a24c47ea966a8c23189c04580771b760d641b28139026e0d7c2058d9f1b5a369c1f9801b01c236a41b18da5086e41cc6d58279019236e426d8cff01ea00bc01690ad10d60bb4179830f0df6) (ReplayFast.packedGroup 6 0xb1a16cc18b1b4a04a46d880771b3a0184064835906a636ec6d386b7012e419469b418b85b2062c0628db706b6369c1b18dbb012e03241aa8da921e201dc6ce806106c236b411b87e711120f4407a807922d259720c5c0c51b6e0b641ad8da706c636ec04b80c906aa36a487880771b3a01841b08dad046e1f9c44483d101ea048c016807922d2062a1e8c08b1b3e04a46d886270c7624746d943ab846e090a16cc08b1b3e04fc017801b0042009c01682d105a64474a2a42278ae256420efc021004e01e407c810501ee15ac6da40c5805a03146d281df06c242340628da503be0d8403b8d9d047204a46d885eb0116367c09f813d0192048c016916d0ffa21e411390b7012e02640068da71b6612b41ff86b31c960b6438783db0ed5089e016822683bf03146d2802d1b5a077c1d590f11b520d54113c2270d660b4a1d5cdad075604a46d8812300ee36740ef916d0ffa21e484b80c51b4a08e42f5808b1b3e04f403080c9005a42dcb14800d1b4e12b41ad86b305b21e141f043ab825236c409180771b3a077c8b687fd10f2425c0628da5047217ac03080c9075642dcb1496728757022c6cf813f21e236a41aa95510d66089a0efc0c51b4a0fbc6d490f1075201dc6ce8239025236c42f5802d05aa597416840c580ee36740ef83b1018a36b20efc1df1b5204a46d883ab1b761adc1fa80771b3a08e42f580c90246089c9df90b6818b03146d081df1b5204a46d883ab1b761adc1fa808b1b3e01dc6ce80c902460ea46d5927b1b4e025c1e881011a4233fa1e8c2390bd61842062c1df1b5204a46d883ab1b761adc1fa80771b3a08e42f5808b1b3e032403c83d1012e03149df8da72cb60ea46d683ff08510f460ef8da9025236c41d58dbb0d6e0f441fac1291b6201dc6ce812306a60d5c6d38dad076210dc8b643d180ee36741e88105044e36d41d891e91b590f460948db103be36a403b8d9d047217ac064812300f242540d389348757077c6d480771b3a08e40948db10bd6022c6cf80c9024601e41ac83d104f6425485b83ab034e0ea41d88da11b5a046c21481eb04cd09ee0458d9f005e00b404b80991b4e09ec6d943ab83be36a41ac83d100ee367411c81291b6217ac0648123212a42dc0d683b119fe37946d641df80ee367411c81291b6217ac0648123003643c40ef8cff12ae36841fa8dbb0756425424cc1a7086b57e404743ab805a025c04c8da71b660eac386955887eb43c403b8d9d047204a46d885eb01920f6635b95ef01a10eae0458d9f025236c403b8d9d02460fac1ff8dad076245b4869841683bf43c403b8d9d047204a46d885eb0116367c064802f005a0b7c06886b71b76077c04b80991b4e36cc1af827b8ae61c3418681f50a51077e03b8d9d019208e46d581291b6217ac0919095216e069c34040d1a406549c256408b81a2022a06cccff2ba236e2068c0d91b7603446d280771b3a08c404a81291b6203240918021004e01e41ac83d103be03dcb18811b023e33fc6d08db5035a1554a3090910fee36da0efc0d91b7601dc6ce8231012a04a46d88061019215442b985790ada1f9c6d98db71b6a21e421985eb0ca61292045c0771b3a03446d2808b076236b406c87a71b75022e6d4808b01a236940948db100ee3674010802700f2077c6d6827b0aa21554af280f7078233fc47e8da084f736a40ef8dad21e203646dd80771b3a08c404a81291b6203240919649216d077e04590f101b236ec0688da500ee36741188095025236c403080c9005a01e413d87df12360fd40ef8803110617842f58da707d636dc1d5830d0df61c346d984330932143213dc1291b6201dc6ce8021004e01e42a8855501ee36d408c83c119fe1efc6d0408ba1e203646dd80d11b4a01dc6ce8231025236c4091802f01ea0d941af8dad1b4e0ec41f9808b07ea078c2ad86271b661ccc29440d981a2369403b8d9d046202540948db101921adc2b180d904f636a4878843507b233fc1d887ab1b5909ee06c80f5025236c40688da50d6e01dc6ce8231024601e41a983571b4e36b413c965707e60ec48bc85e1123236dc41188030932078a06cc1291b6203446d286b700ee36740918021004e01e413d80d901f2041411380f71b6a0ec42b585671b5a36dc6d99111224503660948db10ac603446d286b700ee3674118809500c203243f287e720ce21e41ec849b1b5257bc21a80d919fe004c00284ad02f6422a24dc0771b3a03446d283d9076236b40948db10ac608c4064809500c21f9c43c87e5116e1f7c401827b0d6e048c017807908520fac39581e30df6189c6908cff06fa46ac0718db50a52441c6d943d9825236c42b180771b3a08c4064809500c21f9c43c87e520ce03446d286b70246424484982c92bde004c13a8da9094e368c263807b1fc633fa13dc1291b62158c0688da50d6e01dc0ec8d9d0462025403080c90246335466b83a9072605042d482270fca1f9c84890b72126419c43c85ed2bde0b24009827504f6129c416940a844f04a46d880771b3a048c010802700f203e408280f71b6a15ac2b38db71c1e36ca068c02d044e034487887d51b51034611383d9005a126c1ad836106aa369c6d68da901a20fd224dc2270db50f660948db100ee36740108027005a01e42a885630ac215546dd8db71b6a0d8ca5b908f05b203dc08c841919fd)))) (q (q (ReplayFast.packedGroup 6 0x49fa014cdab07a236a41aa8349012e0eacb278101075201ac03c83cd04f636746da80291ce6524c94c809d227e241c8b04029823e0d5403c8551227644540148dba87a30d2417480970756593c08083a900d6017c03b807906d20f441708dab1b72368c1e6965104fe36742a883db083201fc1ee8daf00b20fd220cc55100d601dc01a803d1b5e0fd6a3a94f71b66156c6d843db8f8e0f6c42d83ef87d6105a1eec4c7099657fc6d88db70da249fa1edc07700f21f1c3e6885b1032455c85c962d1b3d0f461d5964f075236a4878807700f257dc6d683db07a236ac1e683cf078a3674b0c90e325dd0f6e6d68da7013a367c90683f312950f461d5964f075243c403b83eb071e105c42e88610f964284b0c83dd1b390eae0d69614856b0ad46b242d99c5e36da15ac11b1b42047c6da82b39b5609ee1d483cd07920f3c1e28d9d111636b2134c3a90339090e16f834121e2017c35991bd118615646dc86c91b75077e34286ae834300ec1a290f11b2e02046d287c700d620d403c8345250e365c6d394f11b49062e0e1819f033a17dc3019448818f068408c8cff031636a46dc8dab03be090c6d282df06823684878807700f209a435986c90d821b1c6d884f50df2031c3db84cb1b5e1a9c6d18275058a420c3e3953d034e06b4b218d9d078e50dc0cf40c780ee031c6db808b236a3672134d1cb1b71090e07086cb05ae0f3420c8d9c834306846dc41df823a06862b6967883170d648d5414d80ee01e42f08129837a067a06cc35504d1032e36892bd05a5032682c8d9e818f15846d884df2bfd031608f8d448117368467f808b018a332c6d4408b805201e40458359211d00a603b8029003200ac0508db31b72156c6d886c909be4e5a062c06b018a3692045cda119fe36a4045855100f203dc0628da5083233fc04581ad0196035c6ba8db91b461b2ca528fb12c1503163df824281170d8c1b28da50f7e36b203bc02f025236c40458d9f027a04fc03b85510ac615842ad8dbb1b6e36cc31d86550a5101de0458d9f00ee367406481230042009c03c80c51b6e0364063814d1b7609ec2bc80f7031636d41e0913f023236846d48cff035a16d20c5c18b034236820c5c1291b623fb40a68dbb018a36dc0c5895719fe01dc6ce80c900c2036406381df04f60eac8b9418b829a36ec0c58da5018a36dc0108027034236844ab94b319fe0b7c6d441a1818e05346dd827b018a36dc0ef80d9025236c403b8d9d0192048c00d822b0fd6425424c8cfe829b03146db80c703be03640458d9f025236c403b8d9d0192048c00d8021004e01e40a68da9227e36d40d08da104561fac67f9631022e15c48408db3034e026484a41a1818e05347ef8da8829b04a46d8818b1b4a1adc0628db7018e077c06c80771b3a032401080272bde03441158da112ae47dc67f95e71b69031e06c818b1b4a04a46d880771b3a03240a680c7056636ec35b965b1b5a0d5c1ae8da91b4e57bc8078ee31b6a20ac43c92d92ba636cc7ea8dae818f03d406c818b1b4a03146db81291b6201dc6ce8123018e04148788db51b521ad41ac8353030e36ec6d387fb0d6e0682159c0d90316369403b8d9d0192048c1b2835f1b5a369c11b83b12255053606c818b1b4a03146db808b1b3e01dc6ce80c9024618ec6d98099029a0acc6dd83651b5a08dc88742b3829a022c6cf80c51b6e18ec6d9862701b2062c6d281291b6201dc6ce80c90d6e596c96f8dad0dfe0d746d3414d81ea03640628db700ee367409180c7020a43c46da8da90d6a0d641a981871b76369c3fa888307a103660c58da5018a36dc0948db100f2178406c810521e2077c6da8da901ea1ad41ac83530cd236ec6d386b71a6e4fcc1e840d9825236c403b8d9d0bc2062c6d280c51b6e022c6cf81230042009c06c822b046e05fc6d08dad12ae1ec467f82271b7636cc35b8433029a47dc6da95e711f236a443a92c920124eac31c8daa829b038407a8fef03da38da06cc18b1b4a04a46d882b51b5a03641ab835d06ca36a46d38dbb012e09e435b95ef2749036606c827b07b636ea06cc0771b3a062c6d282d91b560ea415a8dad025236c40628db70116367c03080c900f21f7c85683ef07ea0acc06c8da924f610a46d383eb21b20c3c1bc40d9829a0b7c06c8da287eb062c6d2808b1b3e0324772927b1b4d0fbe35b90bc85b30ad46d680c51b6e0fbc85e42b5825236c403b8d9d0316369403080c902460ec416c83ef1b7609ec85587df21221f2c41281a7086e12842518db9056a346420583f51b450ad60d3818b1b4a01dc6ce80610246006c15a87b900e210d467f443780ee367406481232122069c03090ab104a42a40c58da5025236c484982c9002609d46dc84a71b4601ec1fad01319fd0fbe16c818b1b4a03146db808b1b3e04a46d880771b3a0184064812300421adc1ed90ab2122424c8548825034e57bc1648da9002609d489f84a71b4636d4266901519fd0f6e0948db10316369435b871b018a36dc0458d9f005e025c04c89a71b4e36cc2b8863b0a521c3c77442d9831636940628db70116367c0948db1005e03d416c80970132369c6d9835f0c7614a46dd870f0d6e3ba44d342d985b236a4070818b1b4a01dc6ce80610192048c00d90ab212220940d383db1b760d7c6d3906305be420467f43db825236c406486b72bde) (q (ReplayFast.packedGroup 6 0x4146d28355019504161f88db51b52105c0368079069604142ac85531b7636cc1ac80a101ed04166d4810525d236ea082cda9053a09c46d3834707e236d4082809119fe017c21b80972156209469b83a9069636ac20b806d00ee01e424c8db3014203dc1ab8dad07624bdc6ce44999b520a741388da7068e0fc46da8105012233fc02f8437012e1f9c431857e886f36ac6d48e2906ae0df21a5c2711b4e09e41a3809119fe36ac1f88db5020a36a420b805f01ea15442ba856f0aee36dc6d98dbb069610d69e882391b390d2e04b87e5107a43b41a54271812233fc21a82dd04e2368a21ac3f11b6a04146d4841700da0a7403c8dab086a446413885510aea15bc2bb8da31b6e36cc6dd827501324e741a790670932428a21acdab07e236d40828da9082e01b414e8db9012233fc02f80791b4e025c1a38ee3104a419c21b843501ee15442ba87e51b6e12669e893851b3910d66d380a112b210d46d944379b4e025c082809119fe017c1ac83571b7636b47148fe6886b1b0c36487191b761bfc4ad427184e236a21f8c3f11b51106615486f8857b13ac15e4417882e0fc66dc83f12cf1105e1f88419082e369a217c3a9111e367220cc4191b6636c46da84e1053a024467f910710e242b413c83470f824ba46d58dbb1c520d2c1ab90ec883336c46da8555012233fc266810507e20a7402f807700f2028488a8da5082e369c1be92e91b560d5c6dd8dad1c5258a48548825095624642f083a90762581a20bc07919964462138c35304e1102ea9990cb06710fee1598da087e303d41be43ef899a57f21dbc57d099e39448ae842f2bfa1c743e388650a110a7614e8da50d6636e49748dbb0d6e36c4b2388db076e36d46ff84d50a990ede73283b6878f590c6d043b7820a36e49748dbb053a369435b8db10d66591c46d8db30abe02641a7809119fe369c13c837b1b5e10ec8d384c128ca4f0c6db830f069620f49c2886c86f71bfc2be855f007a133c72893610d2e1bca14ec6b306aa4bb4978833906f509f60d3819c84d34154169425fac2a58f2048c0911b71093e1a290aa822f0fbc0fb4091812236ec08b8db109ce333c00f92d0822f02446dd825f1b52551471d8db5020a255c6d081171b3a08ac030855509f6093c0d394b1202636bc6d184c904d242ac8548df3061109a604b89531b4e0b6c6d286cb25e1093e0488dbb1c7636d44ab8da12a8636cc2b981171b3a01e413485e10bd636dc12780951b3e18ec334424f92ae368408b8d9d1c7636d4082825f1b52551427d85550456018485590a9049e57a44f083f12026369416d8da2849f38ec6da84fb049d09a64ab8da1022e367471d8db5020a097c6d4954509f615541158269049e56da134c25f1b52551408b8d9d1c7636d42aa89571b4208ac08284fb001a0a74127c4c91b5e57a4a58409184be36a41278db11c7636d40488da52bde09a2127ce3b1b6a156412f8da92a8a04144ab8da1022e367411584e71b5609f46d2824f012e026404a8da71b66367c7fc88db0bc21acc9df965b11e236b2127c4e71c7636d42ac825f1b520edc1278db6876f38ec6da81050ab2045c6ce806104be36a4aa289571b4208ac3f388b91b56139c39d866b0b2a14ac1db8db31ff23aac7ed43b79c7636d495781d5296109f627386d12c6a4a146b092bd088e130ca1a82d484bf36acafc95ae822f045c6da84f90232568a08bc3b712ae368408b822f1b6e18346d89543102a36ca08bc9571b4201e412f8da9022e58cc1fd83c704fa36ec6db85712c010fee1db89571b4236ccaa183f58c0236c213ec3b70c02155c12f8da923b636bc1fa83b70bc236c4264842d04fa12921e3c57306b258c21dbc07700f257540cf425f80ee01e412f8db11b56139c0df9605076e067404780e30c120f1c00f900684bf097c6d7804d09e636ac0df808e87eb255c6d080770cd6584c6db425f8aaa55144ab8da1020a01dc264842d038243ac6db866b1b5601944ab8da100ee01e40df819f033a430c2f083a91b5a129443a90a91032217c855825f082e0254100962a812357a404843098aaa13248ac409189f6255c6d095431b6615542cf8091230a023c1f88da901c2038c6d7801d003e21dc85483450e76132416988b7112a44b4359942284d336c439d834512ae36842aa810504d23694af686b71b464e74415882510c6212439283711bf2238437d830f1b5a369c18483fb074909a66dc84fb04d2212485495e907e315540489185011e03846d7801d099210b416986b3094d09a639d89571b4237e46d68dab079207541f4414d9b62038c6d2814d1b460fc46dd95e72b5a33fa0a6c34100ca04142a880e300ee01e4af68dbb0ae615e46d98db7013210cc329814d0fca230c85590670f8e42a46dc84a52c7a0ea420591cf19fd053603b8079045e08e46d08d9d12ae053467f94ef10ee21e483387d10106102c0d3826887e30d041b485731b6615e46db8653013204142a880f500f217ec67f803b0b2e440c1eec22f1b410f6e1b48dbb0ae636cc2bc8db70ca610cc04c827300ca04142a8807700f2335466b82b104fe0a1c6d18da7067e0c441ed87e52156248441e90a9250e129425387012c7a17a42f185eb10b236741f8964a87b703d403c91e507a308e411d964c869304141b0835b06c636b46d38dbb046e025c7f3427bac8e) (ReplayFast.packedGroup 6 0x1acc7218029019636c408282bd1b5a110c2b4814d1b4a0d048788ff9201a1784b2d8d9d0c1a1eca15ec0cb1b62110c2b4814d00da04140148da521e201e494e8da71b72137c8e688db0d66596430095671b3a08e46db4243ac42236a0a6c551019636c40a68db70aae55546da414dad0a36ec0658db11b0217e46d7814d1b6a13748c792c6829b024467f803d01aa032c6d881050052369416f8553099e57f46d987c7048654a2065c07700f2032c06a814d059617840d0d5dd033d032e03b80790696032c1d481a11b3a06940ce85fd037a0f746db41a1869601e41158da125aa36aa0bbc3a900ee01e40d381772c81032e1a580cb1b6a024467f810521e200a46d2834105be0d240638dbb0f6e132c6d78db906e605e48538db30ace0af20bcc1a700ee01e42f0817903410dce0148da5019636d41a4809119fe041416f8341058e420c3e3882b10f20d2c87887b7099636bc263807700f234a403e8da3000e1ebc2568da10bc204a46ce823922a636da1a5c0291b4a032c6da8349020a0d040488cff05be43c403b8079029a0b2c2f081a5033e0ea40d3958c86931adc11a42cb8692156c2b08db3059636da1a4c0cb1b6a04140148da5068243c41ec82348597032c6da856b012233fc16584c70996578a165c0cb1b6a04140148da50682024467f82df21e2365c11a414d819636d40a68235818e36ea0a6c09119fe04140148da51b3a032c6da834105be43c46cb856307b2131c2f58fe51b6d032e24b8105005236941a0809119fe0b7c87880792bce053426685551b76032c6d3809f06be03dc0348d9d046a248c14ec05f118642ac88191730f8e2094002808302f60b0a11ac237059636b2065c0291b4a024467f810505be579c6dd8497029a032c6d68365053a0b2c6ce91a5013a367c11a9104859708e4882429d8052369413c80970aaa024467f84cd020a0d0416f90f100be01dc03c88c3215645cc3e388250bc2020c16181a702f60682065c0291b4a09e404b8555012233fc266810506820b7c878805f00ee01e406588c3215645cc3e388250bc2020c16181a7076206860cf8d9c819715540488cff099a04140148da506820b7c878807700f208dc6ce80cb058620ac84187c71262020c00381a7033e17848df40cb846e10ba014c10521e2024467f80cb067a0d8c1ad8dbb1b4e06846da85590e760a746d884cd0596368c44080290d661ca2014cdb900521bda14ec029034236d4065835b1b4e0d8c6dd80f5012233fc6dc94f70da236bc46d837b1b6500a606583631b7604140d08db506b6369c04b83611b5a0cf4878809119fe131c1658da3005259a4263855921e2024467f8db9053a1acc6ae8373012233fc01e9674853b36e439d829d069500a60488cff020a43c4065833d06b6369c26382cb1b4609fc073806b00ee36e46d584e31b6200a41f886cf04bd00a66d7809119fe04146d58db921e2032c19e835b1b4e0d846d684c70596368c0d08db500f210b41a48d5d00524b546d04349812233fc02f807700f21acc36288f9031642a41a48d9c8343068427a8db886df58846d842cb80760b84188836f010106866dc80cb06b6369c1b18dbb020a06846d886d1224246dc46d84471b661c6437f82cb1aba50d46b08daa8597369c1b4809119fe368c19982e107b50686065835b1b4e025c1b08dad06c636ec19e810521e2024467f805f0ac60f440d08db3273610f429e8fd50df6399c247937b00b21f946d1883d250d0686065835b1b4e0d8c6dd86ff07a20b2c07a80e7020a024467f83f1082e368c73f81a0882f1a9c37a43f180d6024467f807705c2368c6d5827f1aba0f3c12f43d1812233fc6d784cb0596032c1ad8da7020a0da41e88d5d1512368a1e8c09119fe032c1ad8da706c236b40148da10b1a36aa1b9d61722050b2e06583631b76158c1ad8da7012e0d846d6833d01ea039c035810521e2024467f86b30d9e1b1416583d11b660af46d7803d085a132c1b991fa87a336ec6d3809706d2024467f84ff0dfe10cc38c837315a6132c6d783d11b460ccc1edc31115210f4603b825f1b550dce359856321e2024467f805f00ee01e41708da31b56097c6d784cb094e42a40c590ab046e367212fc3992519032e035810521e2024467f805f00f2032c6da909b1b6602641b98db104be156c21982e11b72031c6d18dab1b764b848448d75079a0f141e783450d661b146d68d9d0ed608dc85590a9094e12b426384cb0bc238346d74373819636d403580790ad203dc0158db90da2137c8db425f819636d40358105012233fc03c825f1b6e15aca7880f71b4e031c6dd86ff1fca131c0d08da325c24e4c4ad425f819636d4082807700f2031c6dd825f07a208bc11c8da11b3a0dc60de819c84bf0d14219855b013243c40488cff00be01dc03c90ab21520dc448b825f09590dc61a290f1012233fc02f91ff0f8e01dc03c86b325c2368ca9e81a7216a36841d5964284e310d46d540cb9b7204140488cff019636c42aa82710d661b2c6dd83450e760a741a582e11b462204394434ba1e2024467f83ef006a001c01e803b11f236bc6d188770d4e09fc42582af061e0dc214ec73b0aaa024467f84cd21e21f1c3e8886f112e0dca138c0cb1b6204141b4809119fe01e49708da300760b841f787cf1096583416983db26d504166d48db9082e))) (q (ReplayFast.packedGroup 6 0xa407c80e3012233fc02f801327de34a416f8da31b7236a408f8db5018f027446190ab21221f1c4128003001e52fc03f82c91b5e133435991a71b610276014811f1b6a00346ce80f9012233fc04b80091b4e060468990091b5e1f34a5f4013875200346ce8dad046e00a407c80e3012233fc0d68da10782046c6d482df002602746d791fd1b62133414e8001001646c4498409d807a032426791030f8e002c84182c280270034158878b070e0f92006c02901f2024467f805f00ee01e404e85e1001a047c08d8db51b42004c4378105018e590c1d58dab1b4a0f2c3008dad1b6208b41a684cd1aa1031e0688da5019604140098029001a046c6d080f9012233fc02f8dab079636b4116834d1186025c0638da6820b00a4006811f1b6a02742aa85572bae36c2063c0d11b4a024467f81051b560b746d18db90052003408f8db501f2344c6d794bf0fa2225c063410581a2369406583a90026216c014800d0236368408283eb076636b4116834d083504160688da50026420c06583a920c6369c4598029001a046c6d0811f1b6a02742f080f9012233fc9618da304ea34a468c906f01a60d3c6d68dbb0f62195c6db40d19c62032e006809d0052024467f80d11b4a0ad43c380ca81a302741fa801310de00a4006811b1b42047c6da809d0bc203e40488cff00ee13342aa8e0129de12ac6dd8db30d6634fc6d3834710e608bc16c40cb802621bc014800d023e36d404e85e101c2024467f82b521961acc6d187db219a18241398db120de4aaa009c029001a02740488cff0026369415a87870bee4154866961d0027224c3e3809119fe004c16e8db91b4636ac063c029001a046c6d0811f1b6a027407c80e301ba036c0488cff00ee01e430085f70c0617f40c58db11ff636dc35184cd0aaa097c33585911b5e14ac7f091ad08961a2c29140138052003408d8da1023e36d404e85e101f2024467f86010bfa36c46db84cd0aaa08bc04180c7034e0d346d593ff1b59003604e83f51b52032c6d28341012233fc16f809d0bc203443e3886f210600340828349058a004c2544105813a178406887c710de00346d480cb1b4a0d040488cff00520b7c84180771b6a04842aa84a500260b0c1d4914d1b55003606887c71b52032c6d28341013a17840488cff099a36d41a485fd001a36da068c07700f20344aee819c81a336a40658da5013a17841d495db0682024467f82df00521584063822f1b420f047f683ef093e001c8df882a818f00a407c809119fe017c06883491b6a133406340cb80ee01e4aee8e310339031e8b9800107dd00362b0886f005203e40488cff00be12ac25684cd001a0f041ee88c2813b01dc03c81a08053032c6d881dd005215d41388db68053077403c814d1b3a08ac6d090c5019636c40488cff020a00a46d282df03ba05346ce82371b5a08c46cf809d00da08e46db8ff31b76031c6da827d0f9e212c1ba414d8486031c6da814d019636c40368105005236941a0809119fe0b7c03b8079034a067c1d481a704fa1f1c841906305860b1c6d380050d66027ca94916501ee36cc6d7835f076e36ea13ec243018e36d40658db1012233fc08280291b4a0b7c87880c9010636bc263843b0979090e0ee80cb1b62090c6ce82390c1d090e06583f483bb031c6da814d019636c40368105005236941a0809119fe0b7c878807700f2090c6d381dd1b5e00f426780c9220646f43e3809900161acc8418db311b654a4161856f07524a746d683b11b3a18640ce41dd8486369c04f80c71b6a05340658db100da04140148da50682024467f82df21e2017c03c843b03ba42ac04c8db30ade4a7407b8dad06be09f435990e1237a131c7fc427d819636c404c8db30ade59da0eec2431b4e027c0638db5019636c4036810500f2077413e84bf253a03dc25e8dad06be438213ec1dd018e36d40a680cb1b62024467f81050052369416f90f10aee15bc6dd8db30e76026415e84c10d6609f4aa38dac857b04140148da5068243c40488cff00be05340658db10ade36cc04c87e710c60b7c0638db50aee36ec39d8847061e03d41218da70e4e1bec2fa85ff2ae1090e0638db5029a032c6d88105005236941a0809119fe0b7c878805f012e3b9497190ab0d6622dc3e580c91b5e10ec0ee88db272a36cc6dd86ff0e761c9a0eec09119fe04140148da505be031c6da87cb019236bc06584d71b61032601e84cf2bf9031e06380cb1b6215a4036809119fe04140148da505be43c403c82bd06960b2c94e8da701921acc26a8daf007a077444287cb104a01f40bb906283bb0af40658db10ad2032435984bf0856090c6d98dbb00f201b41a582cb253a369c37f814d0a1214ac2d040c9848636cc6dd80cb1b6215a403c806d057a0d2c165929d1b4e1bfc0148da504f205340828341012233fc16f80771dc6208c856888305e60fac2d0852b0a16189c0ee80c88697090c6d98099019636c42b4814d00da04140148da50682024467f82df21e201e41a58ee504fa1ae21a5c105005236941a090f1048636cc04c809119fe017c0a680cb1b620b7c15e80790d6613547d18daf007a1804845862b1b3909f60a68105005236941a0809119fe0b7c878805f00ee01e48519093000a0ea41d8908b04fa3672165cdad047608b46db91531b410af6065836e8487032c6d882430052) (q (ReplayFast.packedGroup 6 0x17e4b124083801a3674014809119fe36d41e0811f1b4223f46d440818752008c6d880d5001a367401480f9012233fc0048da3010236d41e0811f1b4236a40d6953d0f8e1fcc0c285e1224236e2040c0231b62155c2ac8db71b761b7413d4023801a367401480910aaa158c2b08db50782002e6dd808b1b6d002613f802901c20b4c6dc93910d9653cc6d84005abee00346ce802901f203840488cff05a20b5c82f8da305c236a46dc811f02361b446da8da11b62008c3f54001800a3694000802901c201e46d583c921121ba2003c2772c7d00160488cff00f200146d18275005203e40708001000e02043e3908305860ea40058835001236a4b1f8da7058a00346ce809d24f63c441188d9e801700146d18275000e02043e390830586000401480f9012233fc02f81770016230a040c0051b4609d40488cff0076001c000800d1b3a00a407c80e300fa02040d684c71b5636841e0811b01920fbc6d48daf1b6236e406591fd0876469c2f085f50d66401c9d292a5277d0016003800d1b3a00a406e809119fe01dc04181ad1b420f0406387c7019236bc002882b104a419c43c80cd012e02646d395871b6503360488cff005200346ce81ad1b420f040648daf01f2017c855938502f236dc6c08db1099a45c41f74005800e00a40068d9d012233fc04181ad1b420f0406387c7019236bc02c80051b56069c34082c2800b024467f80c91b5e00a406e80db00ee09cc002803307de10ec6d840c78002024467f800d1b3a001c01480f900be420c00588c304721ea46db400b812e02540058da71b3e23c41614083801236a40038001001a3674014809119fe02740638239045636dc6d083c101061f1c3e89083112e03346d895e721790336014800d1b3a08ac6d083c1047236dc1188d9f000e000407180dd01b6024467f807723f2032c0668daf2c22164a066c059087600cc1398ffb058a182c3599164819700a40068d9d045636841e082391b6e024467f84cf1b0236ba041c029001a36741158da1078208e46db80f9012233fca5f80831b5e3fb46c08db0818f00246d48007001a367401480f901c6024467f805f118642ac8458f030f8e209400285e101060b1426384a10d66130c6d8409d801a367401480f9012233fc04b8095019a369c6cf88f1105100260038001001a367401480f9012233fc08d8da1045620a41d48009012e0254af84009801a3674014811b1b4208ac08f8db501f2038c0488cff00be230c84587c7000600f404190951b5e13340c84007800200346ce802901f2038c0488cff00be0b7c16e8da91b72368c6d5811f023636d46d081ad0456027446190ab0f8e42a4a5f80091b5e001c0019091212a0aec2f088f91b6210ec8bf409d801a3674014811b1b4208ac0488cff035a025c04a95f30139002601480f901c6037406d809119fe01dca5f807f1b5e133435380591b6244c48d391fd0876185c1f48391161100060068d9d005203e4071809119fe017c6d68237000236a408f811b1b6a36840d680091b4a0ec46948db9018e368a004c0011b5200246d68073812233fc8658da3007600a415a800d1b3a046c6d081ad023e36d411b80f900be4334a998db90512369c36796290f96249a000c009012233fc00082e105be045c6d1827f1b49000601480f9012233fc02f800d1b3a36b411b80012156209484b88c310261f1c00480e3002636bc0658da507624fbc849849f029a06843598073001e0fbc9bb8db10bc24592065c009012233fc065803b1b4609fc014810581c20b42065c009001a36746d68237012233fc02f802901f2000446187c7002636bc070807700f2422cb218da11aea04146d14013812233fc01e80ca800300246d6800d1b3a00a407080dd00ee025c04c80010016369c6d980131b460a04a808daf022e032c3e39083029a35d46d2414d87620b0a08bc02901c2024467f82df05a23692065c02901f2024467f807700f2032403e83c1078d004e004800d1b3a36b40488cff05c2004c6d283b11291004e1da8009801a36746d68237005203e406e809119fe01dc1d480131b4a053404b80990012369c6d98287022e36bca808da3019636d41e0811f1b4236a40d68180819701dc04b8da7050e02646d9802901ba54046d180951b3e00241d4800d1b3a038c048857d019636a409081050f8e1fcc9bb85e123fa36c48b682271b6d041601480e3020906060c090712a79045e0a6800900020ea40068d9d046e00a407c809119fe045c6d4811f023636d46d084cf035a4bbc03f4117829a02546cf80991b66025c6d38009075200346ce82370052024467f807700f207741e08da1035a060486b87fb0402218408b41dd848621bc6dc828700520384978841d03b9090e0488cff099e00a407188931b724bc46d586cb0d8a1e241e28dbb0ed644b431e852b28d905361d4800d1b3a08dc01480f901c2024467f805f118642ac3e388132152425c0d080cb029a36a46d780c905c236e46d1939125c207766d886b3061106860068d9d046e00a407c809119fe017c03b80791b6a0f0408f8da11b52439c8f78d9f2c5e42e20a6c00d1b3a08dc0488cff00be00a407c88c30f8e038c06e80db00ee15f40658da9024236ac1e283cf01a2368c082d60909b636c2068c27f2519032e014809119fe046c1fd4013875200346ce8dad046e) (ReplayFast.packedGroup 6 0x10ec22285de8bdb3fe466f854a842b18ec10a45e980aa41122f1c053087a150424745b587fe037c07094771e5204c4ae645a786be1c3490c45a18ec2352a2cfc4790a89165e867869e8b2b281c12b8a5c8b27117c91745918b4e414a2c6c66d288618b22bfce9b0f2515e61b4857d0e8115de33a80cb1b260af22b7c6750cfe506215fc22b085a010c40b88132152425c3dd88c30612243c15f867f0e461af22b6c44f26a515ae3be8ef68ad343247df4567a1b6081ca8b455d8b561ddc3c68f5f12062404485889b1146230493790210be253a43368043045606a40a581090fda453a2aac2cd0521154e1c1903a8aa31dc4918453d8f0a4cac1c7841f1d9514e60ed8ebe8a634ab43c6452f8d06491a124c771049114360a393008a1719d496545098822219a256c76f0cea3ff49ac42c185763cb20c2c5bb242a45d2008c0fb006e01f43e387f310de024c02f82390ac233742f5908b0022061416084ac8a0f0f9ca898165208d13e628b84f38e2e1c543b287a50c7d13b633186430c7e091c3b087b289d7190c31f91d10ec21d9477987b324f61c62273c65f27d10ca620880a510860ca2270c72d23e1137e3c2946a89b707bca0844d58ede1dc462b44cf8d161a3c18644c985523b72261c5171a0617240b88057009e4d52255c097217d12a615d817b077d09a61f083e306c209a2253cec31cde06b46ad44a58ed216f42df8fcf03be176c1d244a3916222ac48888bd041e19ba24fc38728d1126e282803289331e641c188f6889719742e0923c888f23b446992ca886f15ac2a5443589ea1672219c5bb0a2e340c2ef40798d0a020c0ef9355050201441978078885f1b2ca8e441d88f21ac220dca31081a290a20bc411163d0fee208840f16250fd60368d6887e31dc47e343ef9b0e14bc6c243dd9b7e3a3a1edd1c10979007600e802d02e10f6629985311ecd0f460b5815b16ed0f3e3cc94d0878f157495443c180aa0144111409981324cd2176c27923360bb21dbc2eb27d90ed643387510d3104d609a8f1e87671aa48d086871ec90eae1c3928b16bd0dee916929086ef103c4088e0886eb0aa47424373826207e21b7c04f017d0d461c090ce869b17242e38fce86974a7c62f8c78869300c4182830b06be24da1a0c7771ae10c7634980828633072ca5c4311805a006c15742f38096023a16ed22d0d590b6617e833885af162439e42cb8896149a164c2ad24a9093e0b5824e858f05ac92a42c5a8820e92161cea50d590af622f8698856b12142ef42b38ea23f1214ec6830dda509a14dc68b0dd654cc3894287870e0e8492582a7033200ca13ec38707ce491213dc3e7235d09de34684b90dc109d61c383e720a109ce7b78f4107e63ada138c4b7275d097e03d8d7c849f0a9c92a4249828e48c2121c6672759002e0058df51bbe0c446f642359d0638fc0d58d78844f162445d42158492475a0eec38f293506863b0876907c106469c78712830303c4169417d99b2336c10a41798a02487498c40d180d603420bbc38d02b6495a0a6c411014a418208bc71d0e7903660f58409065e087206bc3032692468206ac7630ec205b42ef80d3874a033622794b4819716ac22f85ce818f006c0ad9410813b0bf438b409180661a4c1818082811705bc90a92548107145c38b4081854e05bc1d24079817a03840899027060d01de0198fb3168101ce06e93d7023a54042a5403b8a8a1534014c1130179008e3cb877124cd004e38e867b107d0036083824e8017002c79e83191e01002e18e83151df100261aa8376800f13f4312400580a651d2001c09b016e5262000c0050752001c6d2800d1b3a000401480032196368cb318fd8800702440018001001200a2002c091000600040148005001336a40908345046900160038da5000200346ce8029001636b40028da72cc6368c13f80d8800b002c6d680071b4a00140068d9d012233fc0018da1035a00a407c8077050e00246cf90ff0076368c844832b29e9002e014811f1b6a001c6d28005001a36740488cff000636840d6800101ae034c07c835121aa36ec03e87c722724f72004d2cd2b9a49da003c00d1b3a024467f80031b4206b401480f9000e368c87987c9103600041a08da906f20c3c14d400780020d046d48347000e369a002c001012233fc0028da506820d1c16e8da91b4e368c003c32b06f100160018da10002035c01480db012233fc03c80051b5a0d0cb2f8da91b6a0acc03940058002035c0024003800200a408d8da9068636b419f8da7068a36ec1a0963b1b4900060148001004636c40038003078258942ab860e800f020c6d4809119fe0b7c0048da4800700040488083005204840058db31b42008c6d8800d1b3a33fc0038da500061f1c3f990832c423fe446d85e10d6613b447f400b801a3674048855f0aba002a001cda1000e36940068d9d012233fc0d68083005204846d480810002008c6d880f900fa004cb1080031b5e135466f86b30bc2554c80488fe800f020401480e12bf600346ce809119fe06b40418da9010200a407c80e100f254f43e387cf106a212c0458da70fba001c6d6408b810200040118db102fa3ec2004c0831b5200040488cff001214e2041c001004636c401480e100f2047c89d8db51b76154c6d984431b72138c667408180020ea40408da50106155c6db80231b62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ca3e81291eaa046c0048f19038e09047b585af0fea41ac0a582091d6a08f409e424184820d5c21483870f0a0f8a0e3c1a7202a08d2094ce3f1bee00fc03a8e8300be51f409482811b8a4b048168f1901e23dac1d8824d1d6a08240e3812522de4212126c05f027b47741d141299bee38fc03a805f28fa3cfc09482091d6a53f409e83a2838f069c860823482530c5407f8e3f007e3a0c092808f814e1f5c3f6814b034e456c11a407d80be014408680bc80eb38fc7418edb0352017ca3e9047074e0e8c03a8df70136014408690b1017e3d540de81071d6a080c0a78d7903ae00e44ec81c705be04a47b54075845606a4092803f041a03f4836405f80be089403a814f074d01d61d1838d074e0a0c02f8edb208e0804a3e8e3f1af200e40d7810100fa3dac116808f038e3a0c03a8dcd044a01440869441013607fc7178f7f250218047bb85610bc23b6c6bc81011c7e06bc0f491d92a0214647b980f709960cf443941c7845a0494836408f9c7e35e401c80690156023a03ec05f044a51f482383a720be3c6402f8edb1c7e35e40d780390746080404d8051021a071c7aa90dd0f9241ac0a58125024e3a0c75a806903fe4a04a2091e30a260934060405f80fa017a126d04720be0cbc05d82a907460e3414187670ec61da4a3e805128ee1e9c3d48713193e3e0437c86f109621baa0e3c35721a10436a3e8e3f01c2037c088810f021a3d5476d8d79007206bc1268201208e0e8c3b487630fb63c6442981c6849b043c76d8e3f021a35e40d7803901f251f41268e8323c23ad40938203045241b2126c10f1db638fc0868d79035e00e407c80df045638fc09283a323ba3ad411dc20320d9071e2148f6a811f35e4100805f011e040476d41bdab66071c07586ad2881053e08691cf1f010456033814328fa014404d82010406345475a83a32a2637740e3809388d6516a03ec3a703a2456a02fcd7900be411c03a81bd28f1017e71f8d7900720e9c823820128fa3a0c11a812500be052c75a87e90fc21fcc40087cd00fa3c6413090dd1ed64a8c7aa407da0be54cc7b591971e7d017e71f8039040204940a587e10f9a1fb43eb87e900be0e8c3b18769074e411ca3e82191bee024c07d84f7014e02a4187807d022a3d547b992c32196114479f93051e3104a682f8f1880eb0e8c1c690471c7e04a40d380748253411ca3e8dcd00d238fc75a8127012a00e402f83a3071a0e9c141820102961fa409480f901f6040c6fb8f5500a20cc400492c300663c6479f842b260904a671f803904023ad4093814b0fc21f341d1838d074e01fc00781151ee6132c7bb86010252087a08ac28300b20abc3538f80811f35e471f8e83046a04943a7407d824a03fc01f814b0fd21fb43f987d7014e0c5479f8dc52a823c642d78f6a801f0e9c26382a7001e35e40e0808e801f02ac1d183a7054e411ca3e8dcd288210ac1c684c700fa0a8400785cd055238fc01c81151eee132c7b9947509163dec29593cd23c23ad40a781539db608fc1b8414f9c7e049c1018e2f02963dfc3f48865078d045601c80ab288210ac1c6860107ea4a0c22181a502523dcc75a8f7b049a3b6c22c81271efe080c1e3814b0fc2221a03ece3f034e0bcc08a8d7880eb06bc03e400f898e0c3c71f80751af2003c0d38115835e08d403ec19d047e3b6a007c30f098e01d46bc8039001e054c0a78201024a049c74191e11d69003e18784c700ea35e401c87ed0fc21f5c3e6807d1db6003c6fb80fb014e080410494fd1d69003e18784c700ea35e419783311e7e3d54007893280fb1f843e687ed0fae0c3c26380751af200e40808dfb00fa37dc19783311e7e003c7aa40759bba023c08a8df7034e3b6c6fd820d007e55243eb400f815601d403d82df1f023c6482f842f05aa3dac7c186d11eee132c2b18f7328ea3dec37f800f046608ec11b8eb51efe3a0c2fe9280801f040c02f833f0d0212ac3f0800f029d1efe08f85a48ab7156c88d94ee8f6f117c81c82bc8f5f02ec7b247ab85f60a423c5cd4f0e8f11e437b472f84ae203a395c76f079d1ca63b793108e4f16b43cc92308e4b520c8d54115822a44d2380c6ed27ed1bce22f8bd88dd31d9c3b2819902811b7639791f08b430a8ca1441a183420d842d046db82822dda36cc7990ba51b3670f88bd0ee211642c283f10ce208349a846c79c56537473446c3ab6640d40fb46b9a386153a35ad5350bbd1656a9a8e0a8aeb165461b44bda6b60f562fe83c3a3c249b20eec7670ec61da41468e4b2ab21b8a0e3c13d03f905661c5815882f3192c0b3c58902f1056603686170c3612f407481590aea4df43b187690f66059c15a86170c363fe425e8575244a03cc07180f50ed201b42ef81670912071a0b3c0f301ea03a49ea8391085105660ac81670065071e30d85dd091e0134029929303ba0f0c1ea81c704da075a356c51327f11a5e17095608d03025caaf460d805a1832305c7650c15195e11987d88ab7156c6bb42778f0e09da32ac32f208104a611f81288ca71a2ca7144f781f654ea18cc4f7063107fe12281fe8c7700ac95f4639870e35b2316ce3d0df118ae3ba931c8c53019ca5e46218ee243e2308c7712659183e3cb874687270e4ca28460d80365162305c5c7283d18260b18c8c862f1e5418b46038d0e4e222ffc63d1f0d02b60568e788bf7) (q (ReplayFast.packedGroup 6 0x9fc0e78399211201040b9804b00ce0b3c120908122aa036c0d9814f0d06133c11441b3808205cc0439089048206ca11ac76f0ee2325a0e7d4c52029051e0a3858e830f0754a9841198232075404341198366012c840811901b654c41d4808704fe13c409c8399039e1acc02084c700ce178425b814f0d062ddc89b8eef024608ac0c387fd10f208d47238d411c9908d6187804b21020464a9883a922aa1f4c70341b38096420406d827f09e2019c0e3861e8273021c844804b04fe019c36786c50d960e6409c935d2102036c06f80e3037e06e40a7d435294d04e6043827f00960e6436586c50d9e422403382d12a62417407380f50c320932054c0a920b1021e1d18087070e54c2043c08704fe012c03383a3070e0b44073836304c1010613f804b00ce010411a824b0366053c14183a328fa04e41c382d11b9a544c078836304ee0692141c1b30505092e020827f04963574a338785047d0a0e9ae8d5c84c33bc42589440849b06fc0dc424b84fe08d402084e5039607541d1838728363bc2120c789047f0e1c87742378b66302a11ac041010f021c8e742338eee4aea118c40f0e4d078605081e30a0d06fe3b581538b92171c0194041808254c41eb814f0096420407092e101b609fc03383a3025e126c0a940418082012c84080db09e209fc033839f037e071e7d985de837f4554025908100ce4054a9880db01c2038c970804121120f1480981bf038e067613f81a30f12078c0ce81e11da208a619b913683c7112494541e18066148c09f868b0ed5071e0df953100820f14025908101c24b8408c80db22aa13c413f829300ce152402f861f0a0a00cc09f93eb251219cc60386a117fd068e25881a3006506fea988041078a012c84080e125c2036c13f8067037e033c7d981c70066141430f41c78096420407092e1037e036c13f80672a6201041e280cf1f660e7c0de93eb0c3d06fe033804b2102036c07092e12a6201041e2839f037a404c3c4913c837b1d9436d41b98cd21eca054c02f027e514a02fcdbf07ba06f46e14041808254c41c395310096420407092e10f12036c03383e100be2ddc09883a280bf012c840953101c24b843c480df01b6456c13f80670ed60e8c09f8fb300be05c42e385b526164162020d5310096420407092e101b609fc0338041070e033c7d983a3026a187a020c1b92a62012c84080e125c21e2427880a9226e0c3c82380410d1a404c37041bd8a663a62020d5310096420407092e10f12046407c80e301b6455480a915b04fe017c362868b1d263a7473e8dc71cd2396c7508e97037a01041148559068a1fba0dec52b1b7e148c74785331b8506e6a98804b21020384970878901b609fc03386d709620e4402f83a2833b4e9c4e894a10bfe4674203852883070b4c070935d2101054e0d9812f213a067a0a7c1bf079a54c20a5d1ab01ea1efa09ec5db1fe104a628f93d4822b3ef43b5410d84f20d1c17741058d260bec3894103820608c411582371d4d040e081822904663982081ce571ca903fe17e833681531bb4691409783ea02562e48140811f091c1fe95b2811b037c07985a4811314b4381407fa04e507491e407da09a484c9f640759f2e3d0c37f8f9280c7236c38a4061820a023202fc067009255d200ac1550439003e348851f0e31002671f805f28fa00248f08eb5024e02540349047074e0e8c6e68283071a003c7aa90b12586432c6fb8f3f1e3200fc104827900c6018400a842b006601647b9842d1eee41d430081a4802b049c04a87bb002a20143f0919702963dac0d3824b0339018601f838d00d20c3c153944108561eec3eb80a71bf603ec76d81b91af1003e1d1838d074e0a0c004947d208e373402f91e11d6a01a471f800f1ed6092c0ce8061054e417ca208f19085601fc03a8103020e01f46bc407f80be38fc01f8039008637dc6bc8f73021a412c235808c80eb018c18781a7024e025403a8df7065e3cfc13c89cd002a1f243f090dd029635e408a807d81123b6a03ac12704124432030d04707460e34004800f1ed6092c0ce81a70ec61da41d38e3f00be51f48f08eb5024e01f4aa08df71e7e00fc10480ff062a4432007c3a3071a0e9c8238e3f00be51f400491e11d6a049c04a83430466003c03e8df7007e082407f86571e7e37149608f1901e20d7c031819d1f06069c0a587e90fda200446191ff0fae07842b18f7b0152189c9c38f76801f0e8c1c683a7208e017ca3e800923c23ad471f82a7001e01840d3819d01be08fc8408edb122a35e2030d1e11d6a08cc09380611af2022476d8203020e290c83683f3007e3cfc1978df680c30e3448a81528013017ca3e8e3f1d06018409280750012026c087808f1eaa411c1d383a300a201f4825876705060e34187832f037a3cfc75a8097067e08c40a78d79046a00e4081812905da0fcc78c806b1aba0b4435983631f061c4c09e87c90fea1f7c03f81830ac6157c26385e11eee3fe47bd413da15a200c17881e30dfe189c7bd90112a023ddc7b985631de904a6081833f1ed6417c1fb8f18811f002402f90b1074d00261d38e3f1bee00fc03a8e83024a017ca3e8009061e0e8c1c694fd1d6a08240948f5501fe023a094c07500be51f400483a3071a53f475a9047061e3a0c195840b038e3cfc78c824105da3daa004ce3f1bee00fc03a8e83024a) (ReplayFast.packedGroup 6 0x2db43c2838f1ec60eec3b543b583e60f5c2dd83f318c2318c2ef844f0e861e6c7dc8903120a231c1da43f3878e0f5c0f98017262e16ec2ef848929224f5481e92550386025c7e741f383e60fbe0b486228777005c8a541f382d20f5c1e3808b002e34cc0f9865d201648943c193170b760e24615938326b600cc899828d2615061e5fa83c7083e2d5c1ee8389082a0f5c3aa8749156a1e34480884d07760ac415d8bef0f021cb434586530ed63ba437c85c1030d0f863968e1287bb1e545f843d78f2e2fa21e3c7991715040647982d6807b00f408093c6802b07ac00a43c5802e362c91c82f902a50e46a4e822486e30ffc0fd4343802e05aca25433f8236399218ac78d23d64cea097c12f033d0bc67ce819e85df0fbc68342db8cf63a2a15fc7490ea64c02141c5ab0aa109de154933e84bb076490f42498b56126206ec0dd074908ce0b680dd2445083601f8542835f192c2078538821316b412440ff8e36375a077d3b7041a555a076c4c901d705b430f40dd8ed2177a05fc6f11ab102ae3ba871d0a6101b63cb886680d7074c93a406981760cea033c1cd24a901763cb931c804305b499885de802f25e401089a5136a1dd402e86f11362253c07680dd06fa005c036806b00ce3554154896106da3d4c78686b70a610086010805d802e03b406e806b00ce253c1be93f48043008400b86ed136a26749d9896b0ef23f1433b80bf1355010eac0921a8043005c07680dd00d6019c14994eb129d005e4d88017136a008403489992046010c497861f0b2209dc69c4043936a263c4cc87770f1a2404451890911aa240c455889b12f2249402e81a70c36262402185ab1ebe49bc4ca93990c5e40842f885ef04560424a74858304060afc12e4069936a00844c787770f1a242c460801712f203bc07589990cd235fc4c080430c3616ec23b892f0bbe164413b4043933226d44c787770f1a242c4608d7f13022404451890911aa240c44d892500ba262430f85ab26023d7c81081a7204a17c42f794e904560424227857d0b06409c15f89ab04ba083cacc4021a9be265400b89b5004226643c180ed01ba0df44bc806b00d2019c30c86150f2624bc1f489891206242c1c3889b11820f9498a866f0cda1ec40a18d17035e06a439d8d3c8043537c4ca89790c32408c30a892f0f2634e44c489030286226c98a4017936a19244bc80eb00da01ac0108017134a1e040218ccb0dda26744a780bf135602ac38d8ee90f661d943b389d31332263c119864b05260a5c4ca83a512c2190419d8335259a07bc9bc40bf80da01ac345872d1dd102ae00b89a512f2010c376899d129e1e04324806d00d219dc055898f0c2a184c4c485a90ed23cdc3c940ab80d601a403387771f8a14c417082db1abe17ac6964043802e26943c0864900da01ac03480670dca4ebc373871b133a19cc4e9898f0eee50f47e2853105c2253a00bc99900861c744d587230aca1c6c3ba878d12162304481889b111a19244bc80ab034e18644c7864b0ca2265400b93d30eca48f200bc78d12162304481888d0eda249407580dd00ba005c4c089850b1250fc08383691186204c12e8201079e02fc275896d01fe13fc97e89608157192449780ab131e192c4ca861f0b76489491e84ff130223a44c2844f04ae177c13bc16d127902ae07580dd04de24bc077806d00d21e0c4e982770c263c2438840438eea1e3448487c3120622ac44d88c70d6619244bc80ab01de03b4075806d00d20a0c39c86fb05de263c3c194df0c2a18643098995131224bc3b48929262a25bc4cc8143008624f416b864d074a0a4c9de927103b24d8490342ef8d660a0c3ba878d12121f0c481889b133203b407787390c920b5c3258981132a48f42dd89892042113c813857d0e790a0e3ba878d12121f0c46a8903113625e4055892500d201741418619131e266416b861b131249bc810804320460bbc75084f51cd50bbe81085eb29ca1aec176c67d0add0a0e49787750f1a24243e189031136192407580dd133209bc16b898104ee263c32589950c3e16ec912923d09fe3b4c4d5427792f203ac010920529be18544e9899513124c544b78143127a087c93a905907fe1c4c012412983de09dc920812922f509de3b4815306061022130c6611a090936206840f1469092e0d18d9529c23e6a120c7670ec61da4373881f1de1073e02c91d283671c4438b835f2a99068e28195b11b1906760ce8ba10b122e9a0cec5850b162ec20c3cff9247d060e38f85810e79022638e80890e7905ce344827f0d55051e9af8139892a3e3208cd1a12b01021e6178c390c96308a030c42d0612562c234404180960104179827f00c2072c9ae406f8ed618dc2b8946c8083012c278806f039654c484080e125c213ec1ce839f09ca40543c4804102e60f849a0913722aa0cdcab5841f1c9501be13f806f1aba012c0c1406f810e09fc2788139039e04641cc9089008205cc0258293056201bc033818727ca486c202835b2a66068c3c482412102455406f80e3033a06cc69186e10ce61a34a4c81470f6619243c986a11212242c41888c105ca277c3378af0845314048f34147aa66348c89b87890dc21a34203827f293256042be854905261ecc3348615180e051c2c48c3a83671b54067814f1f66187a0a3ca25193a331466481471505061e0438187010e))) (q (ReplayFast.packedGroup 6 0x3c407a835906be1ccc91a934b066e0cd46e08053073248940548362843f09f419e83570df20d940b685df0f66185c10f80e301e61cc42b9837d233a489419a929705260e641398788843f198410f95cd03b24a0407b837d246a07a49f083991ab22b3c56a8acd075e2b2a1b2c16d0bbe488c1d184411ff6016430482af0176123a1abc16d06ae177c3118783240a0d8430985fb272a47241fa80591db90d86a3c952c86af05b43a1433d84fa0cf40b6874f0f0a10946f18387208e4ef476e83cb293e3fec2ef876b0c461b5422080590c260c44247927501765684b0184cf26950cf613e86f902da1d3c21480e101ea0cf41b2836106ba0d5c2d286dd0f461efc3b4949f243e0e8a3dfc617034e05b43a785df23fa1b943df87c107160e343e380530f97016430495188f8f05b403b864d207e489482c47c182da177c911876b08820c447fd805907761a523dfc16d26960cd419b80b5091e178c0178441244a59841cc947700123a1c7c28f591c823de47588557021608e409291de8dbb09f40b6874f085203d4070800f277a09bca4f9479044a177c02985e30c46113c91287830c2651dc2fd84bf269e1b74247829324ea1e241fb8fff17d91e265d18ba916662e921b1c35906c60d7c9fa827315411d5617883e48e9f091c9f347438ed213a2393c01d07491c8e0fc8373062249520e3cc6118b60ebc62e4017802e071a054c017015106fe00b81be82a7005c0a941bd802e06f20a7c017029d078600b81e08bd3005c2f445a1802e1682252c0170949141e00b850681af005c06b4375802e0dd216ec01705b90b1600b82c4869b005c1a6437b802e0dea143c017050d04d600b81348e33005c5bb4703802e30aa1e8c01707a11b6e00b94528757005c1d54003802e000a002c01700091b5600b928c8da3005ca8040c5802e031203bc01700ed101e00b84068d9f005c91646cb802e3aea35bc0172a251a0600b94988cfb005ca4b4661802e3c5a32bc0172899057600b815c8c9b005ca3a4639802e18e231dc017280518de00b8efa893f005c24f45ff802e51022f8c0171ed917be00b8e848b37005c2cd45c9802e4b5a2dac017221516be00b8ce48b1b005c9a44583802e18ea2c0c017256115be00b8fdc8acb005c7e74563802e3f4207bc01701ed00ce00b80328ac3005c7d94539802e3eea282c8d12595135646c88d084fb09f45f244a387c22fc2200c691288909f626a800f17ea4c9c30e8401094609f45ab44a3880214141c48bed17ea128c3bc878d1206231c312853917e23864149855fa99e400a29cc5230a722fd213ec41f04fa1892282c61d09462fb45fa8beb08024ad43c18561002e0e2495a8be90b5a157c3ba877917de2d5c282841f26160c0c0018f2a8abf005c1c48ce3256a2fa42d6878d2602482c4818f05028622b445f88c724b602c492a844f0526163493886490abe2fba2b0c0250712093c8c694c727061eba2afc72d09c255fc9028511253915661dd92208a8f545c72c88be8a730e2417e9241243613e4ada8fbd0f460dcc3b583a50ce64802291ca4d08222c52281cff90dd513de2078a4c897b1e0c25e44f38da6184a26dc6750ef63a02255c3cb2a3511265f180cb17cd10065fa840109562e2c26d865d08920fdc2078be517d62f9c52685ab0eee02ec782878c89b72f942008b8b17da12ac22483f7081e2fac52687930176240c78288c724b616a43ab844f0c7e1a6c9e7850f05261efc19d44ab97ca128e5f68be308162fd224dc0b1291d125633d9328888702eca63822309fe4dca105c68b295d081e325820b262a410c44c82070a8d082e10584a3282510065f28be908022fd2216c0bb067110062008b8b085a135422144698f86237439f4451801e174c6334449801e174a221c00f264d10b62d6840f07ee2fd452680bb1e562faa0a3c501028d10ae2d591f288032f8c5f28be908022fb42d6892d17e110062008be317ca2fb422f8bef27e22334a068be888031be4200440ba3464c92200d56b07fb3f6c27043f7881a2c521eec45f1d790f5e1ca830308050f1e061934700a2077a0f9c397031a025a041d23d1b1e1d940414129802e022c2dd81ef02da04a4a9084da8107145c041954b0c85003e00783dc830f0afc149814324a9003e0f9868507ae0f1c00787810e5a48fc73381870cba18dc7fc876b071e55ea1f9c6f70d55003e0f98685001e0f5c30e85c10cba112c31f83b58dee498218ecc591912319a0f9c3d703e61974007861c83e7003c1eb81f3030f1e0439681870f6507ce377861d0c4a1e0c9ad81c319f1024600b81532a0600ca007c3d708160f7400b800f07ae16ec0f99317078e0244342949127aa3df43114091878e0f5c2dd931703e6177c0078091087a489432e8622801f0f5c2dd81f30bbe113c98b83c707ba0fcc215831d001e02441da83f717dd024600b848f2a4207d404843b5878e0f5c2dd931703e6177c1ee842b001e0ed41f9847107f9003e00b87810d161cb43b58395072e4f54a3a800f0802191218ec3c707ae16ec0f985df07ba0fcc215842d063a2cb2216c2fd09e613e421e848e863b10ac1f983dd07ae07cc2dd85df078e0c3c92a82af1a160c748bb442b87ae102e04583c687fb314c2ce86ef18ca162467e43f78ea24da482643b587ae0f1c04583dd07ae16ec98b83c7076a) (q (ReplayFast.packedGroup 6 0x1704381469f85260e7c91b869e923f1da45a0891a923b16cc24c491b87161f6415a85fe916f1e0425b85c1116d246611b8c08922f1e643a487530f2a291c5dd850d13ed211e3cc8795108e338452380a5175d21264248a2908222a12308c5ad0c210f169dd925104a602d43378649078923ce4798b96922b41f43b5490f8932240a486c02510b1241e60e926f181d23fe012880291fb23f4524840d146523f62078411162123e660a926f184523ce2078a5891e31a34258846b0b8e5572474c781037d238e1528726917309c4a0d941690d71e0445c453982da08cc1bfc5df055a21aa198c33106fd111601884450a7123863c0876a91bb1de454c429d855a0a72464c241096217fa45dcddb0ed522e639b86e2916f1974a86926c916712dc15186831f6a09c20f3cd432436079ca7f80f69147400ca1d925491331dd45c04897854e059492a47c187121f04a3e4197872e17140cb81f1028121be437931c912b385c6e48dd51d45224e3cc8795155d222e445931c911f21b498e488b8e9a1de43ba8b7316de47545c0486d8eea21b242ec85d14b1222652d888788222c8a04bc397012d023e047824724d60e8a442c40d1729220e0b680210746220623f846d0bfd21e627385c126464a9a43bc3a1074e05ac2ff4875868617fc1d1487396921034582487187420e8c18895c88e4f0e2c39342718f0e09c2437c7990f2a2f6a436c7770ef22de2407c80f066921ae152856090cb16fc2b2486388ea0e2c3ec4861a4aa400c0b483e890bf044c825418983e2062242ec4111641216e3c091b890b32c9c2068b9c90ab09042e448538b8a1592425c411150d15e61c185789093103c2068a2690231a9440848478f321e545874843aa56011c112483f88e61aa20c7c427031d20f619c833502220dba41dce67231620de398852090374bc440d438f8f0a107c98592f1071d20d609981709067014402a8224905b1984112482b94562a7c0ed8abc90531e643ca8b9a904f120c354415582aa0252412c13120351a2634386889047180427e48138b36204c27e481f89fa038c262481b85a60d5419a481981c203d42d143758fb20dd20c8d2f10321205e58e841114a920560cc83e4902754a42a448118bae1daa407d04b066d202e2b28687093d1a2634487d890130d54aa8426d81c603cc1364807a06604ca402c5ab23a9200e590840d172d2006591840d1731106e20d840f08222c323fec031003e0aba3e6c7990f991fee2dc861289cf170427347f9a4b254dc68247f78b76340a3fac5610ed5197e2e0865f27591fce0cd82508fdf16ec3b547ed8962172c36f47ebaade2c322c1c01f0b051f9ea408d428fb305bc3ec46e18eca181437047e5868608923f0c7650dae184a3eec4b50dc907f609881fc8dfb1e6437e47d982be00ca0fbc42703ed0e3e1c7840529020f923ebc41f138902560f680948fab1cdc39a80f68fa3054c1d547cf9d5e1c623e6c79517a90e4e1c9946a8f8f0e1c9ae83e70f8315bc1d047bf8b861c0a3c8c13102e11e2628a803a8e9f113c14982328ab30e24127924103d615623a1c20324dd06a60d487908dfb1034a5d45378dfa14da36ec51f0e21140e28191f08af30bac2bc430b851a0c2a0bec0a502f918ce32585b3206d15e628085b303b62154319457387ce12f2296c50125c9128e0ed88c887ef231446b931a84fb16e4381405380a609f41fb8bed17e62fd400787931206231c296861717ce10e4291816924aa0a4c8898e1909462fba296cbf50f26242c4608903118e1dbc526897d001e27ec3118beb0b72095c33889852b2a15f45f18b15071202047be86730d421a64149844f269e151438183bb09fe2fbc7698bf089ef1e0438c876a897b05a482344518df23b7a1fbc05306ae003c228876f264e2fd21fac141056a00ca1c8c5df01ba16fc2de82a7054200ca1b2c65d09790d5e27b8b8a85df1e0439687b284c3199407b412985de273c29685331a1103561c8822280a709f4029812904c2035401283570c2e058c5fa8be717d62fa43bb864b0f1a3d7c481825311562c1a094c05304c209f406a802502c6471430b8beb17ea2f9c5f1942b273204a45f4426184fa014c06a861702c62fac5fa8be70eee1e3448188ab04c202ec9298223228a2fa2130cbe304c250ac9cc8be880ef02ec11181eb238a093c92a82a100ed09860f78eb304c2490c6e040d584fa014c5f680d517e90d5e28b8eb281ab1e4c48188c70712035491182930d4219cc1ab876a86c715e49e7405384fa4c8413e816d00a60d8c3b48d1b0746487c7ab436380a62fd45f6827d02da177c6c0844f0f26240c463812b0b2e0e1c37c824117dd0d663968fc8867b02ec9ef41c78e721eca029c27d02da0cf402987851bc60e1c3d98edd038e0d5e2dc862284e75204a9641c78bbe3fec31184410daa3abc8e4939480a709f419e83570c2e05b402987610ec6177c1d1921f0c1207642f19225038e09f406a88cb12121e4c5fa405384fa0cf41ab861702da1be402987650ed216ec2df85bd24460e8c9ef829300a200cc13f9381243e07640e38bf522262fba0e3c1c718cd02a61fb8b8a80a709f419e835702da177c1b2838b071a02a410f95190c12014c03b87c701be4baa10fc399039d02a613e833d06ae0d940b685df0df202a43ed821e81531d9c3d9816d01c2) (ReplayFast.packedGroup 6 0x2ae064806107d22a5c5828b6906f23f0c1b68b631eb202ac03d846716c9032606480610f2a0fa43c98903118e1324801865992f2174a264c293055238645b140c980c20fa43c980c912062d8c44d807b0992497c5ad8143089e1752064c67707d21e4c35089030526231c46c8edd285e4d7c0a18b5b089e1edc4fa40618192018432c87790f2a262498e40618ffe032403083e90cb221a43bc88e32b3121a61f483790ef21e3448588c11212235448289030f2a1db41358a4725b621a445185091491228e5268a3114ae162ca18486990d2228c3768f591dbe0db412b8b1e9147565459148699462296c1b686ed1eb1218e3418f388fff032432c88e70fc71e542e94659819201841f486590d670aa4264899924bd196697f82a90992154e92f88630741119e3768624867f19c4812822f20ed096e1b68f588193032403087790f1a24243e1890304b6187c03e862505131bb413888b905120b861528f4685332a1ca3d8a9e84bf2434acc425b87d24bfc92f863708de18920d8c069067e10b20bac6ed1165032603083e900f7008499084750c6d01c63c68903118e4d7c2278e19052619dc46c8a37133a2c9a030c7790f1a240c46383e900f601843ca8a05263a3864ab9896c80c30fa403d80c904d61de43c6890b1182242446a8175188230cc4d592db1dbe261437c84fb09c613bc33884c71a923b6476b807100c105d61f4807b0ef21e3448188c70f2a3864149900302ea4c7420d8edd0e4e464c02783391e760cea0bac3e900f603243bc878d0f2a240c4638e190526400c1848299052a236490b935f0cee06c40ba8edd00a61be49b1825e83631e549154175898e173414990030ef21e3448588c10ffe240442689090f86240c3ca876d12d63b741d081430702542447b843102ea119c30a886912c216dc3da417585ae16244c287210e3e1d0412d817505c206c2184cfb70ba5032613589df1dbe1be437884fb09ea13bc27186b31a923b6c76b8ed901924494184441398d6162464841a9954a164c551407b8ef21e3448487c31206231c1f488a300f628145048e1926be2b7c149844f13ce50bc1b189ff0b2627f203dc3e90ef2228c0d480530df201ec6be862505e650ba0d4c3e90ef2228c3ca81a9004a274c44187790f1a242446a8903118e1db433b8e1915be0a4c5138b2712ca2c64586887725b6126459185ad11e240a20d4c3e911061de445182010f1a242446a8795061e2a246208c33181e4b6c61e8413263a06a45ff4413986602ec78285ad0b5630a445b8c1c8353266c4cf87790f1a242c4608901109a24243e182d71afe261438d87210e3e1924117825b11861f8c20988b50f020e0c3d984150aa60ef40d4865895130fa444187790f1a242446a890311b2231c70c89c505263d1c76e87690ec61d9c0a18a3725b6187c5488a8918192a463c689031136164c98a8c01116e2fea544c90b118224243e18bf718220b5c6bf84b70e361924542c3d30f6528de60a85931809228e3c6890311b2231c5608e19052650bc45189fb153e271437e8a8691c7106c4718389200651f451b928e94932c7c58a825700f63b7c78d8d49162e404c3444a478f2a1db45159595150d28de1568790946b11d42ff486f900221ba519d05f2a66486a514d3cf0c9a4f320e7d42f02da073c0104a2793f60a5c58c8593162d27ee55c8593156d0d8e1b1806893ef26ac76f49f5933a2d624f6d0331ef92786012882912ae4c72403c80702e1276e5fb850118150c4e3ca931e80fb1de401295990ef21db442c898f100219ec38e8ed300fa1cfc27f831323c62c3458e85ad093127666068c1518222f9408bc58b022d274e47f931c939f2c5c2068b8c84c3199c1304657a5fe195a4e6c3a724be050c2278e948caf1aac3b38656938b4aec33b92090d770a4c227899c8caf50b432b455b8ab61aea4dac76d1202240c3ca8c1512b231024d8c90112061e543b68c11187a256460f4955963656545294689a48e56ac344895486eb4d3c1bd86af0ece0202151d2ff29460a8c358848906e926ae7318c329237310416d8c1c872f1da448d4189872e06222acd1630ab101de0b680768fc31d7c3f046e18f0e1b82159c749056516d641f85b48be317c429cd3210a71220e990888284e31bb41384371848e0dc209ec43f02791836017860c907f1a1c41f42358eda08d21bbc5bd168102663cc837680e702c4039406580ca02624d2c3872b95188622c86208c731d9431c40d7813e035a06cc39701b11296ace84a486f74bfc1bd4407a7ca101a16dc77b05b518de31b8876933b10b489794c69333015c8c94995a5721d348fa498f963210345c7498993b610444f34981946e10445824417882e295a4becb1b0822294a4acc67712b125e65a4840f146d25b64ed840f13d925ae52b840f172925866958b9092b7304c9378c208be34c842f849598b56536c6434957964a10345cd495396321044528494f949e104458b494b964a104452e4949927a164c698493d971a103c52749339736103c52e49318f1a240c4639357241e2fda497c8b70c491b9e22687610dcd249e5e485d2922f245c2e949258882124e02b84928feb03cc3fc45db8f021fd223fc08120b511b623f846d269e22042f785db0b9112363b584410bb61232066c0cd0041248e23b86228feb1c643fa4921a5ea)))) (q (q (ReplayFast.packedGroup 6 0x1e34481890911aa01140388c2312aa0aa455d8701015501c63bc878d1216230448488d512061e5498e889b00e2239c4a9841724de291c96d88891da2253ca198985041e28c2038d2ff055201c492b8767071a1122038c14302ca055c9378070808b186c030400d807a1e543bc80610eda1e3430d8903121200344c98c1d1812308c4aa92bb1e8a0a4c4b0846924aa0e2444b871d02ae321c4d887190b522382006c7790c3610e43c6890b1182240c455889b136a56640068c331342241c42e88f30ace050c1078897185249542b48671130a0a84324857d17fe024c8058032801b1de4acc878d12162304480884d12121f0c46a890311b222ac3ca876d0cee485c90492bb12b2113c1498045181a26344c389531a62159c1c49255112e302c0ab8ab925b60a5460887810e3206fc3b5803105f216a420395b52746437c47b841508420ac41c283b902fe00345fb85a18b361512006c58905ae261422a943f0e3e1eec0064537a4aa073480144398f1a240448187950eda294c52c895914a110c61c083a4872b28ac52f92db14b50d8e1ca82f906271024ada837284bb20fc2b285b4846f0a4c1b1403d84ba1de4030878d1206226c455803d046e303460d831317d650845fe85ab204249bc2278143086249d422193cf298e0994613850f0b4908de3bc8795263a00f43bc825d0f1a242c4608901109a24243e1820100c2069c11b843904be02ec795875b0b5654244c88be71846060c29b425f8f1a242c46089090f8608043ca8061034e009412f80a90306162c39e8741053219c4390810706da257c4b1833e887301840d3877904ba1e3448487c31216230401e82371206226c4468439028616845f38bf90b0a3c6c22c82531a4a14ea2d0c78d1216230448487c31206226c100855d0c9e1ffca10898312fe301429bcf250b161d043908671020e0cfa21cd26f292a3a5211bc2011812262c4c38be50e9e305201ec03d04ba08dc6068c1b0a6e1e5421c45378ef21e34481889b24de050c0bb8431804a0b0e4428b1e846f1de43ca931d007a08dc76887790f1a242c460890911aa1e54030816105860094400829925b6097a161cf23244e49d211bc7790f2a4c7401e877904ba1e3448488d500c205842188177004a08dc0bb8025139e1e5414c878d1206226c10090210b56157422784610c92194432582c30b42471429b45a19726103458e45378f1a242c4608903111a080403081a7069a18fc27f825f130a4844a19854285870e9416183810dda3bfc4374177a5fe0aa40bb92570ece11261c5858d0d5d10c62188025131d10c6154817700e202d4042848100b501c64c686cf0b42305455c86ed25b6304201ec77904ba1e54218803d00e21e34481889b0892303c60e8bed28422ffa224c89b118e14dc4ca84488a6f2fdc9078be488631de43c6890311b2231c3b68c0d183630cc2c985ab0cee4d7c70c8bfd0932113c1498b95133a009201ec77904ba1e5401e807180e24c721e2c0bb1e5501c63c6890112061e543b68071004a23fc4c78959046f2e442068b1a80e31e3448188d9138a02ec6078c1d0b563caa01ec4c70f2a1de42f1931d0ef209743c6890b118224243e18903113622341008061034e1db401e8c0f1342307447f8bff0aba40842d5830f08c219443258c29078a2e5c6208499130a162416b85430a6d00f63bc878d1206231c48087950eda19dc70c8293074a0e043de807112b208dc3bc878d1206231c70c807105260e944fd829516560e349e081a704c606940ea803c80e32fe48d18c08807b1de43c68903118e4d7c3ca876d0cee240470c8293074a0e043de8431109a542402288d9242e242c460820112b216dc5fb87b50fd2054403889851afe00f42f28d0e8bc705840304575872e0e8a18ac5650be10b6e2dd94571a090976030861b0ef2178c60d85751146186c5f5878d1212235461c82db186a1e040b19491120622ac9908bfd0b3a161c18a871b10d2309c29385b30a023f0412e8f7a90d31a0c0b194910b76183492c87ef0912056401990551dd915d62ba8c328bc701842f188691147120c29c48698ef21e3448588c112121f0c481888d0402069c3ff886913062fe44bf8c050e9f060c2c590570e7a1d0433886510e9d21a60b18f1b2856094c11280a30a76113c29c47ff92ee25ec5f98be32856261416b8d7f0e8208bc655874f8e4241e22f1c7790f1a242c460816300a615d460e8c410b16415c33893990c92094c614822524b2178c91245758ef24aec3a792088a131de458c8c0f15be2ae20a3c45f028d119e154847d06e902ae96d8c1e80c301845b380610156281a0e7c0551a1502ae3bc878d00c2119c41480ab039e2c9452e89050eda1422233c0610156073c4a587790f1a240c40683e90712400ca3e901b0286076452e85750425073e0558061039e20a449985d2839f01843bc878d120602ac52e889b07d2400ca3e82a7039e304c0b8934312de04c46108d331859073e03087790f1a240c1f49003055230fc15382a1052651f41c489af118e057c93885db188902ae3bc806101562782066c07b039d02ae3bc806107d202ac61f807b0552273460940ab80c2312c3bc878d12121f0c48188c707d202ac60991a324b6300c22780bb06c60a4c61b869b01931d5c79540ab819a50ba030c0ab019201843ca89810ba5) (q (ReplayFast.packedGroup 6 0x9492a894b05264bea03ec00d0ef2018411b807d0556178c6099233007901f6006807d00c230fc08580d310523d12069c061001a01f461f810b0ef21e3448180d31826061e98e818725f1034e48188c7071201844d780d28217297461b89ad135e26a43bc81a71266225c1c48ac50f1a240c48489011216231c44d8831109a23040698c1324b6119422b825f0286083c0a292550ce23d7c14985571f8a1d6433c87b90f761f24ac482e705ca042c15b87df1c2208e41de425f98260e244d689af034e256c93785d10b521d5c3ad85b10d360a4c14a925522fa055c15d87031889034e0b480d3072108de11b807d001a1de403085e318261e34481889b015620a4499922a846f00346018c3f001a1de42c98c1300fa2974030876d0f1a240c46383cf173605a41c4859708b6186c5f841838c36014a03ec00d00c208dc30b8c13189626b44d482010ef2069c61b878d1206242448587c3118208bc60180bb1e0a1d5c0c1807d187d060e463925b03061a6a117c58905ae26146bf874119560d141179078846f00346108c37001a312c4d689a904021de403081a70f1a242448587c31182097c60180bb046e304c035806084bf26142c48d7f05ae08bc3a0864f068a41e211bc5ab1e09041e20d931c80fb0584155400d8f2a041c03e800d08364c7a054c5ad121d003603e8237020e018400686170712458c3bc80a90f1a240c484889b11aa16dc20a82ad054a1e1c3418eb90f7e1b2a054c795067d01f63ca8779263a018400680a90c2e041c11b80250ef21e3448189090f860b0c12f8ed100f908de11b8061001a185c08387790f2a0cfc3c6931d120621749ab86190a450cfe4a9931c846f08dc0838061001a1e543bc838513a508de0838061001a185c284410780c200340548617046e041c14882ab0ef21e34481889b007a34c4acc42ab85520e94155876721f500f60a1816500790aae15492ff074a0b143b382aa820f018400680a9046e185c19f82370ef2069c3c689031212226c46a839513423104619959911e60e2444b8ac125b61c0461e92550c0e0a8401981f30c3230a4029810726290e563bc8385a572194219fcc0f0cee26343ca87790f1a4c747e289091a620a4c46a8389112e49541c281570c0e1c0c01985c106c508de0b091c5046e0aa42b442378ef2058493a8253046d0c7e3c6890311b2231c18f42378f1a242c460890311b218644e2805318823d6c6194183889e08da083c78d1216230448487c30b16060ca1f873d0ce2041c1a2820f127e24ec19f431f8cee482435d8e1886131bb445c4299909628aa144c2bb1bcd02a600687950ef2018429b830901520a2498e8779129e106c4a9878d1206226c45585b708360e248b182ad20360764a07881703ea159436794448513003430b806081531e543bc931d0ef20c24012879500c2003430b853705321e3448488d5120622344c789cf121a4b6c40082890152097c22c8587163e14ec18f943e86131e543bc931d00c2134c29b87790f1a240c48588c112121f0c44d888d0552003418783950a861c843ca81a70b6e25ac1848357041a261422c871e8e43178c15489d91a62558c4ae8389112e216a2a1c5e3127a02ac5fb43958bc61de43c689031212235444d82a90f2a05d41ca83852ade16dc54f8b9925b60c22269c00d0a6e1de403081a70402185c1548161074a05dc3b3878d0d5e240c484890b089e21f43e188c10a86226c44684d28c172fdc4948bfa89a70c3c269892917f608346134543855205841d287670d5e0e2c0bb93c125fe185c8f1843d24c63fd43f244d3981a2fdc5f292490b0a3c6c269853b045e00dc2a1420d8ffe50ac1064537801a1e543bc80610a6e182c98e88ff10b9182e3bc8617144e4aea29bc7792b32182c006877900c21e34481890b1136230429b8c3314b22ffc30b8c0f0c322fb422c8f1b0e3f083c2ea4701871226840a181570ba216a43818c3d25b6310229bc77925760a4c30b85371291182e030800d0c2e08041878779034e1e34481890b111a226c4608701181e182c006861900c11c0603086171262194630c80528c1730cc5f68bff0b0a083678d924908b214ec117820d0ba9178e0b480dc8b6f458c92a814302ca055c2ea86cf1d890a4615492ff0712225c92a815706f61b3c239803305f20cd419c8291022254ba2dac68311d115a67a38767071a0e2c3578473090e00ca241c1770c3911ee0de8781096a1cd4375437f89060dfa035d32102d20ddc1cb806b218d112632a87a3080510e607094a080b711ec02d4415872a1e541c28e1f11ce212c96d888687730aa497f925f074211bc24085fe870b305460892db15710dd660c891882ff1e5433b906881570aa444b9255028600f60ab85d5089e0dea006c0ab007a1de4006878d12061874030816901ba22ac3ca876d12aa05fc98e42b189061a241bb88650bbd05fe06e841b082e458c1c492552036076486d881703ea52442b240dda5fe0aa41ba9257292212242ff40ab801a18743bc800d007a01c603081690f2a02ac98e807110b902ae0308795263a05a437c805301561e3448588c11212235448188ab00e230cc4d08a59123623cc6208567187a0e2443088971466415c614860b0c92496480585c881573074038c67724121a84022c44f05260372006c00d007a1e543bc80610eda) (ReplayFast.packedGroup 6 0x311a4b3ca1b14260ebc50a48b3a2c605bc45987d892bb31044d58c3316c62ffc7dc85891d19095e3cb8bfb185e309c52a858904ae33ac21a8ce680bb27ac500877900b9020e3d4808292b71db42d68d5692b3393c69348e191c22ca246dc8db244a519495b927c92ab4a3c4a4837292970eec3f748c39416230c530494981e20c1cada48b9989a0c5c5944853973255b452d47f588be39c415e47018f1a4c74481885d10a62222084c10916850f7662483dd180d017e38081290356017a363cd31117223ca2dbc6c70b6e349a2cac7f50b29243e4878b2890fb240c48488c710fa1a742688a6d094229e24a1d099006512262448a34927f2f641758b3e92771a54ae347f5a59e32e43fa8dc0926747048008f0e92634cdc0a986409233246406a491b871a035445b94111233030448ac0df20b1243e2068b9e868b326c1a28bbe91ff21644ab871d100123a682c80d529120882473cdeb278914563488349869214520e8c04703a20892373c68d0dcd163e47f898f12ae163c4e7445b91ce21744a788e908b6161c7ca4907992a32742c48c6e91fb566c19a445988b6116464b455f8e2e157c388445988b21174640445b88b6117463746519f561942326c1df0c9a06ca474c85d129e102c4a948e399d622d2470c41114c1230e12b8c3a9173102c49e48b7871217fc1a48874916b1dbc7c448b388e21e22451c02f0a3e382a449d47922861012443d1ed0aa11fde28f87f68f7b21a43de48858f2e1e645e648758ece14542ff486f8f2e1e645e348698f2e1e645e5486599923bf466245158a2a1c5a42dd4ad0775214e4639270829b1e5c0a648218a3a196a084ca7f14423264658841102110c66410831909e2153a424c7e10e0520a6235859b09f906b66be8edf035a3a1a397ca83193a32d45f08a250e5e32fa3ffc4e30c251fa62fb83e28fcf16741ed47e390ee0a8415388748fbf464426547d38b72057c7fd85372b560aba1fdd3030775093612683fb1495105620a824a8f931be412042e7870e20d418a82e68f7f1b3465f47bd91fa4c723ddc1b70c251d5e3ab824a87b7122c1ed40119e6a36547038e9d1f3600447d247b9a94615921a7c34f068e3d323dac15b02d60e6c367876a8f0f16e487a45258a4a00bc29347578bba407a3a7c3550fb50e161c28b008e7705bc13e44cd9dde133477547218a820cdc3878f328d8f385436343b19b0634ec6938d0d1aa60ec43e9471f9efa511442946fd95aa2b44424862a89971a2c38140ef81de38d2102c2a50d061c0a000cdd31a02132c6e880010dfa081470d47039d721efc01947019ca2570472246fd9c4a132c71346c98b3a0f6a35dc68b1e7119e62a288db049519c62c28d951f163da47298e9d228e3cd232cc849112619622c2c6710b0a162c56d467195ea161c56b46598016174c5494021a642105401043d787ae0092328cc6918aa162463145b7a9ba34ea0bdc9e502f62a721d8cd3b0762358a2d8c4c9014210f41ca442faa6610bc73343bd877a014a1cac5ff0729165e28d80f68aeb342c2ad45699ff21b2491f44ab89561f9a2afc35f0609156e389871501420eea2abc2bb1129150e3968e668a77015c41a453780aa3fec3b585e90d0e0aba291c9bf137625c44b389431b9626f2284ca11143a285c59d8a0c89a700bc00f8170888f050c1cd8914878b16741e2825c80eb129c03a84cb088d0f6e12580528273470480083da807304e470c4037807200dc00044c980ae01641d344a79b22359c37f8d9a892b162c19f446595ce128457f44579f523d2c37f8fa0888f3e7c7cc86ff1e9110562ee84710ae90f1606d80e90b490bce9b182f3074d0ef66be8f81099a3de21cac7d9074505ee0bd8ae6870b2b742808aee868b0bac59a433f9cf61d0218fd26f0b561dc43bf838309290c561d083a300aa3fa2173c6d707c50b963cc840f0aa10b6e3b888f51196117434c875721650ade2c5849c85633a24741873b1ced097e15d84a68473111c16b420d8cea1eda044ced301121c742ad418794b2076c61441638b760b6c21e8644815701a42168353233901c68f18d330a2607b401940619246496201ec03d055500360068b67001a01840558071030e058c3f141878f2a0aac0b082910cb101c63f180ab001a01840b1807116c21e4c4818b5b030e25e41c488c70992157a0c3c3c50e9a0c7c5b14163830e2602038c0610156185c035807081a7524418a40ab8fc61e4c0068b611206226c0b180d3001a0184106898112f202ac5ad420d81a600340c3806102c205dc18782011216230448487c31206226c4468163034e2d641068b5a82c71f8c069800d00c2058c2f1898082c70034030816301ba061a107cb5916c6102c5ad407180c24f2430d8070830f009443940d380c20034069410b969a2d4c2058b4a81a72d645b1840b16b6185c9e4861b2412116c5ab407dab56097a006c0d3030e01f4006820f12961de40308c370472042a12fc169056108e65928779158a1e3448488311206226c625836d287e162c5f88ed10c36311460982bb0b6e08de14982e2830f003403e8b25180630dc56294331895034e0068c3f00fa2c943bc80d318261e3448186fd173600944a5818681a7003461f807d164a1de4030876d0f1a240c1078a5d2b2a034c414420f8ef2003403e89e0821720a498e40d382d2))) (q (ReplayFast.packedGroup 6 0x55440168e38801f2a24342800f0a2e01e43fa878a86531bdc6a7400f89d2003c30d83c7159229842508293182e2ca45cf8c07189e1dc41b6879906510f1e1e38a2b0fd7293c52f8a57286628c2250c4a11a9d0f1e4368a892b3a1a141e383a505260a9415681bf0f3e399c174876d0f1a240c3f58b9d164e1e64aca47eb8f1a240c420841b19a21faa37ecc3919a22c7a250d52503bd0f1e43686850f1a240c44683a50fea13fc07ecab7158e2afc97e8a86801f0f1cace868509d22a2437b86a91a9e357415282ad0fea1b440df81230f46070c0ea81d30dee0de40d3800f2aae2a649db8f5d1c6a00fc07e822d20d9003e2ce86f70ce2003c37e42c196d6312461284a1058115e65778b01145e2b9c54e8ab30af22b72544ca89156b2a4426dc8851862310c5648b2916d631246128b9f0b661dbc26d4aaf910a310c5648b2914c2301c3b7829706520db462744db852e136a3a8c86d0f1a4c7448187970ea21e6443788c7176a0af45d54a8989d20e94544807d15432a440d74a8995222a244fa4a9983a607540774a8995222a240d7c8851862305c5308c25173e30ec1ba8771035d2a46436841b12ee4c72544c6850fea2a0c8d094a3271a3a7c41d4a838c361bda52ec36d057602946f04575862215d252cc36d0a61293638e867b0471128e5778ae7153a28bc2518ab294930db40094a47877620da522caf716fe32ec2ab8a76820304044c24a37854a0ab400b847d0c4528d6a4887fc944f325422f8c7e943b108cadc42db85b6014a377c05318861dbc3774a1b94c2103c5cf417f8ede2dac6128c31189a1dfc2d9817e88db4c5c92c846d0c4501862dd8061262e4a543ec45819352194a163d16324aa0b1c0ad834307ae0c0c3d3855a8a1f0e240408623142e108c21087a90b02143c9124a17a2c6486c20395b905ea166ca2d4a1593960e92453c90f114d221e442888693971da43b18767071a22dc0d980b70a2e03520c7c785031d271e4e58283138d284e3f886ae942329fc6528cb129ce32ea506ca7d195e328ca738cb6914f23d446588a694132f749388bd8940f322c64794e71929229e4538c428fe703dc13084270fe5250e01d94ad12851efe11a841b110a310c08493fd10cd121e3b385ff090e1aba377ca6114162e7c61d82b7189d10ce23b8c430ede1bbc21988b88ddf106c44288df117a30944618c3b2a2e30c222cd1c50cba024218ec45906391b365308c071876305c3668bf48917122c2ce86ef08b233ec7ca8fab120e2a0c3df8c848ea71d443a94621990a32746348621197d28165ee8a7f194a32c45c38c830af22d0a500cbdd17862ecc5ec8577177d27ee6528c990196320a26dc38309b524fe11a89eb11f623d446b88cb127e27ec9388d1c927f330c6628cc127da24fc66145958c3616ec2ca925893ff310c6248c07184a15dc60b47f58e2e1c4439992c08ea71e5c3cc875310de2eac3fa8bb4906f156c41b871693fb3e3c43c46b58b72185435a4611910a310c5b58c49180e305c5cf8c3108be19d43be83830c2127b62e289ec87bb08d41ee42478b8219746998d0324d6091c9b8920493f71a749598675198d27de92c88810c4527d64708b2914c22dac6038c25173e30c42bc8c4c82fb09ac470817c93e733246428b89194e2d1c5418cb50af22f82452c8a513e309ac3b789ab19d127be97f86ce8a5b31346038c25118630ec2968c3093d71e643ca8bde9173313c62188b91891279e65b8cbd192a5004496475f8ebe1e7c388409994c22e7c61888c3013111d623a901e82fb05f459448a5914a1e5c61848a591c2237c4528a0b16d63094618902f18752786a3b8d1b0f650c16182902d01e203d439981b89237471448d43dd98860f7460b49cd860a40b46ec80f101ea06e2106cc431892301c1068c1682fb298460388c302f9256e6038a6116d62e7c61880a513990cb6196870f0a9124ae33193e88b2f2ffc4ad8bf68a37146c398871085b324ac02782d884a31e7c3d087a30e2209442cb450d8b6e14344e949d991fa1c5c389801f106d14363cc875313e214344f949d38eda1e4c2db890312da237a0d5cd171c42351c0d58e5c817b3d940278029017a15140718f0a939b076c6de447588ea1f624e2c48927c51fc622087f0937f013c0b8458f9792163c2e9493b895e24ea4d6c76d12224c74450874d0eea26b21a4c3bb069200ca36ec55b013e0eec36e80328fef1fdc3ec49bd8d5a1a549b249bb877600cc84c855e8e9709ac3a589f692974c5c4a549b58e96200c43785d28e9726d43a587490eea200445a49b58f1a4bec48188c7135d26c69b2903123c501c697a8070935f200c9388800934b14f499581f51349217642e9271111126b62e88c1092ff1d243cc897f17ad26a66e2957e933b25dc20d85d293331e5c3cc874910de2ed42c98baa8db3106c4cc86d892ef1e5c3cc8b9292bb2e545c692fd161922662dc839b02be05bc4ce43658c2a0d9202ec05d12b9095e44c931c80bb09ac20d876d12ee1e34481805d04ae237a4cec3bb1ef9266620d89930ba626563cb8b9293271e647a249918f2e1d4c2e88bb492b730045fd867512b514362c98a450a1a27ba36cc6d9172d260e401898f0816273a4bfcbb10b262ef24bdc7750ef22e044bbc7491e89253e444894f10ba3fac4a941e780e6079a4b8cc412226) (q (ReplayFast.packedGroup 6 0x12567e694e689030e0c57b8cbb19420aec33a86bf077e17ac81b4431a67232c21f7c1071156284433a849916f62df4a738b7e830f221411a8a4b179a2f0c5ec8bd3177e192c10388872986080c011404d801e001412b804d030e21b43c689030f320e6c1d8c79910da1db47a2896112f216ac24c867510a5095e1cb8256809b003c0268397000a21b40c3878d12060ec45cc867522260a4c4ca889b0eda3d144b085ab24de23dc0a1843087632ed43cb839b9a623d121cbc2a90f16077a026c005001e013412bd2ff05521a140ef8d4f13b21bdc17d858d09020ee423783e902ae0b1211dc799033a164cab68a38833b1e64ab68a3a82b316b49cf4127947e103c12b410394f229b425489dc809b1b1c3a840058ace1da43b194f9071a0e2c1c0800f07361bec18783ef0c4e4c5c45187f71c160e442ff839713ee056400286f1089e220402c85b1009a16740d3833b0672014c0e981c312b20da41a9837d05d2037c07c87f923ba10a43248103076213340938793148a12546274127806a240c48588511182161c924893d033a0fe4093823a833b0674336458792121f0c48188c7186630e49f887410b0e31f22bcc26b13be3ab22b3c00f073602041f785bb262e228c378855f07d2186c0b4805311b60e9492c82931aba113c24781d303aa13e491e85170656195432487a10a961dac2be86730ace310c34e88cd10fe134416084648acf21b43c68903118e21f434e80ef158a30ca2afc08107420a841ca43ef801e0e6c1f78c43173e2dac5308107187630c43b78c49184a19d431943ef87de157c4bc886d0f1a240c2b38797111d159e51e872b169d157e436878d12061db42af8799070615e42b38a5314b616cc9cf457994aa159e20789928abf21b42af878d1216230448188ab17261e5c5218b910ace3d122afc86d0eda1e344818b95184e30d460d8675123912761d78aba87df003c1cd8186874f0aec61e418790da30cc3c68c29183a240c45590db030e2e5a1cdc5e305520fa43ca83a0820f041c5bd877b170d041e3be877f194901e64f18ae115d225bc516400f80f2293c0838079001e0e2c3b3855f0a2e2ad2083c107001a01e445c410780f2003c3b4876329f20de437883a7020e0e6c1f78acf1e622b421f7c6f106f21d8c0c28f3115910e6e08386f1083621b467c931c820f0e6c08383e8874f01e45488aae863f2bdc56e8ab3145e162424e4079801e01e41a48293055a0c7cace88b686931d9c35582398e8e1aba03cc079052608e418fc00d14922b2211cc079001e0e343b3959d0fea159428f8aa1001e1d9c03c838d07161fd4368959d055a0e7400b4079801e19341a4807902860c7a03cc3a7047201e41f443498ed208e4a55848907de496211cc00d0af208e41a4464d871a0e2c3b387630ed2353c0ef864d09021bda3cad59d0912077a15fc5ab18e1096e3cc8795057e2eea02ec23518862b245cf8c170f321f12007c05d04b6003a18fc00d13d62dac6248c25173e305c18f8c4c8e97003459446d9876e313212dc14304b6106c6128b9f182e1dc4989926e82e70b54217817284b721b420d931d0f320afc5c7405d80ba2b4c12d800e886709ac4ef817b1cbd096e1bc83ef0de210cc6278b2904b62b22219c16907420a4c3a543efa62e057c0b483ef001a10cc35685650d1110ce0a1956902f90fbe98b87f7054a353c0ef847d0ded0d260068c4c80bb2a8400781690692188c02e86d908650176378805d11490d260078ad302d2547c0b7815f06f217641f786892b563574152853706921e8c0068c4d154e2ca456483b706da3d3c5c343ef801e17641f7847d02d2547c0fe956913e61a140ef91a1085e1fd43b584ff0ee61e8c3de895b16511ef620d895d0f7927ce00689f4894727942518af691db117c63848d396162d0c59e8a4d166108e612689f311a619ec38e83b716162cf411c8b3091a7093450243b786da1c7439f88eb11da236446983b725b62d522bcc24d0af12b4ea6b800f801e0e8a3e2c7c516512b3e3788293159e27fa568cae315ba2bfc57d857715cd2b3e4368cf90e012b3630d8b2f24b129266278b2918922e7c5248c4c92bb1e3498e89030f3222344ae8a42954f003462745798af22a4a3e2cb6b189230945cf83830efa19d43e28d6a95132bec5738ab315ba2b8c2d5879923a9198e8f086450c86198ca9c44e9801a2b22007c4e91512003c0838a4f801a22e2083ca4f0de20de420d8517020e2b245538c43182e2dac6248c25173e16ac1c1877d0f324ce2083c86d159a2b3c083879914852b3e436878d1206231cab78b97173235ac5864aa78b76382c0ea802d06222a9a566c86d020e2b2e3cc8a9e958b415c5634a578d322bc2527c6f106f2293c5648aad13fd293e378886d0f1a240c5278a570fd52ab630d925903aa2cbc8bb8aa785aa356252bc76d06f2106c52b88df079e25fc67a836d1619295e30d925903a607548bb934705aa03ba527c86d0f1a240c3b686f11456293c1e78aa315562a945568577154d293e20d861b00a616742c28cfd2639003e2748a890836003c00689eb00f201f45274079801a27ac20d80790c36293e60b83c795921dc40b1c8df11a200345b58c49189e4b6c6264079801a0de437b8ac902c601e45304163801a27ac20d86cc80f316ec92c816303a607549a380ef05aa) (ReplayFast.packedGroup 6 0x95c00687791f72214c98e8903121223cc698935711aa0d5c285871b020a0b549a2861907d10bae1cb86f10f06185c2dc861507d253e4179930327ea3c1c15382a106560e5443a8400829308c40068145000a061c37882eb02921e643a48b8d171e164c5cb41498292095e4bc825685d71e0c2dc836529f225dc12b893d11e625ac4bc85890ef250fc429836922260a4c815869684af1db443389051f7241345b24187830e0512118ca97153e28ac3cc840f263d05263bc931d10a624f44798feb1a6105160a2800d189e05140068ac918921b64594414584ae313c12b841b000a2b24175852b089630ec4428b2906da2e7c6248b6b14c226cc4db8c3107061df41b58c170ee216b4118886724d23f2c0a48145113a162c176892886d7001412b86170c2a060c37742eb84ae2b241bc841b173e312461d8b2916d6301c3cc82bb06da1624934876f19da05cc621425784ae1db420d82eb10ce1e645ce42eb920a413462342578836001412b899d0896174c3cc8b8d161a50cc5ca41838d0a56744e291a10c2a1bda002c3ad1436001204cc8ed191500161d68099000a060c1758b9f13d608d46268c1718862dac1b58c2485d71e04345872d0e2654cc175861c87db305c6218c07100a30920c1c09903060fb40024099875a286c0028183075a02641cd83ef262e16ec6268efd0e520a4c227934f24b2382c0b4816f09fe0fa471983a105d217fc35688fc87df013462141af863632cc647892d18f502661d68099035d0fb61d8861c81330eb450d83ad000a060c1cd804d18861dbc6268efd0e520a4c22795a70722050c0b48098879f1dbc6268c310cee3f2c2d98c2484b31cb412c842f1dd90ec63769562875b0014006839b8f021a2c39687132a660afe15f865286d719dc1c1889e86a30a7437688c8864b1ddc46e42eb8ca60b9627186ea8413399c91f86ed2a6646620c1c183000a0d441b58c4f09d227ac20d874b182e0db43b88a6116d62e7c6128c4d0f3a0e0c17585ab108a215c1fc832504120b921b5c183000a0d4420d87810d161cb44d485810dd6096437684b109b20bfc9e98a89189e0de4594836d06d61e646788bbf0de62eca1b5c23516520db420d88f5188649a44658907267a117c60342ff8d161e04abe830505fe553401685ca86a31e04006868b0e5a26a42c082bf8dd6138c12cc5690df1095e20d8acb0ba5093633b82971169060e12b8259000a1e040c185bb262e09340b49259057a06142ca86ad056a17ba15ed3170d0612243f7424d86f20fa41358c4f16520af4564418384ae096415f8ac906a2310c627818313d609343b788f51062232c594836d052e4cf4a2f926886a30afc03e89f4863f16743288cf2857f0de41f4826b189e2ca425182bd86da230c7674283965231341b6899684b3003412bc00504ab1cb43c0868b13521bac2c0825509c61be212ad23f041653347fc414795ba2bbc57d8b01028e2b8a007d34d09aa4b6a002c005001e003450d8107049300344f58a1b02c7058c3b88c16833b4bfc155816502ae0dec3a3825c820f041c4f58b0115fe2a745598ae715c619ec1c185ab0ee23f2a065c3e90d65003e00280cb033a003a11dcafb160627943b7831e833b01345648c43143627ac093c76f02c5040e16a8d5d2ac9037615d8c4881970014006407f8cee534c282404da5fe03742f182a907d2154a002c0cb0f3201fc083800f009a00140c3823502062e0c5ba8b7b170e29042d58675081e0b9445a8fcb02860d42081c799046a0e0c08184f90216286c17481d907f2215c3ce410387061e6411a8ad10206049c0ce840f14de29fc2bb8a68833b23d443388cb113a27ec33a9339057a0afa093c799196e275453e8cc11946275c6628c81081e16ac2c490b31cda4ccc1418fcb24d2114c230825504b2193c0a2867f06d641ea081c3830f3208d464c8c9514d6322c4838c970cea0aec20783cf21fa3f2c42785e5077d032e007804d000a01fc0c386f1046a2f745598b5517862f645df8a010cea0aec2d5851709f2042c3318a1b2a6649ec73a8cef075a3c8203fc00f000a01340c3807f019621b43c68903113621440ce810309f2042c4bc82e903b20fe43ad83810b9e1744227814326aa19541d241038f3221b411d8126819701fc1c1886d001e00140268187046a1e3448188510196040c27c82e9021607641fc83b111e5042e28b95210c861d943d293d282071e3448588c11202213448487c3120655bc085810314f5042e8d18a630216299a081c3832a1229945168a75128a040c0d3822e821719d412440cb8f1a240c607872b14a101fe436800f000a01340c380cb02162d3403f8b508197003c002804d030e095c436878d12122354481889b118e032c1cd807f8f1a242c46084f9172e027c17d857f089e4d5403f80b902a50e6e436878d12062e5c8d18b8c81972aa45e88bc1179e0aec33a926f019649c435e8143175a0a4c38d83a50ece4f4a12bc86d0f1a242446a86f1176e2a945dc82bb0cea1af438d810505aa33bc1cd418785521282026c005001e095c0268c43046a061c18d8107110a0fbc5398a2f14ee29bc53f8a410c9619d41c1849911ca4ce442788ad07da15aa1f7c885081e0fbc42788d108622dec5be849516fd10c62078107110a0e0c218848109524ce465244a9910a041c20783830862))))) (q (q (q (ReplayFast.packedGroup 6 0x113c8344173808a001401081610192243c1bc8885189e312461d8b6b1592301c59482bb0b120db41db9269189a05cc67640c9a4ae0aa40bb876707e50116002802102c2003402291c505b60e9406487810d161cb40a286530dd61c4c1408231007a1be4316830509b24f3a118c68b1da21c7c12c40c9800a0084006804504621bc4a04829501910b6e0b091c5071a0cf44e540c982c2471417680bb067a0b6c00d802f058a0a4c8898fc51822032461a42ed8f1a240c4638977238a285414989af26390b6e6078c3305b630a216ecaf122262bca16dc5ad1e550a560b091c50c36247c0358053074a0c4424d80d5226a02dc32a83bb0e2e14fc2a08678846300140108161008a47140068201033a1a1403e8a1513960a4c3fa871f09fe21b43c6890312122104455883112ee49740ed823106da2964171871b0e260ba41908801057621ca0edcc151872308c043855c82b30b0c46f87970f322f12022c00d008a04b63c0868b02571cb40a283fd0dd5011601081a7000a08040ed8045281226643b6878d120624044268277050605642058c11171e2d6c605812b222619d415d838308aa118c14a8499077e04b44c585b322f905665ac8c0117f62fdc5c6838302b10a0e55b840b157109de48588c112121f0c4cd8277188101160b081a70402185c990886d12ee1e3448188c7263a01141c8844f0506311c0958c408507242c46089090f860a0c09589a7134630041178c348507242c46089090f86266c13bcbff1866267c1174045900620044d780450255076e002802102c200340ed81a7040225dc11885d30586273c42c879328662424485896312be1f0c460822e84632b0c54f8a870eea51ea0edc2a902ee0ca2010c1db1792001400683e900421e040ba827704624f1430f82db01761f8c01786070b860a0c06a42db921e0a8e6218c4d159209345944283873a02aa118c00502ea0fa47689303046109de002802102ea1e040ed800d07d209dc9e2862505b60a8c43b87e328fe0de46278b9f05062b22151c4b70d1a0a8c2e1852509de113216dcc17189a301c621831b12590a8e34684450ed60904258843b063a3dd213bc005004205d41f493c5046318dc30f8031061218920bac3e9019a05b4441932100f625a43f185fb0f91008600281db001a2f241f4810302ea08c49e280210c3e1e0c564827701761f8c01785c301aa02ac1ce93830882531a13bc3e90de233dc1bc8ea9114d00861f4802084630fa40ba800503b6003437893c50c22083e066816d11061f8c2fd859d05e60ef20bac00503b600345e483e900f605d460b890f078d076e0a4878307d200140ed868b0e5a051401e86eb272612e431b41db800a05240ed83e9041e22149e28231046a184413b8515114e0a4c43b420f87d200140818149054608c4378820f11ce09dc1bc93f522aa461435c420f800a052411882a30f26240c46381db13320adc1f481030de2083c3ac838108023d1c3f182930d362682107c20f0ef24d142cb8c110b2630f215bc98311150a8e1f480050292076c118824911ce09dc28a8877052626d213bc0bb0fc600c4017801f0d22100451480d50e4a0e7419d425795462a942058aaa84932b0c55c8ab71fd62b02118c00502921e0c1f486852b3a158c0ba86370ed6007c326839d1235076e3c183e9019a05b43c3932112d21f8c1b085fb087a1d9c3fd87a50e21052600281490c3d05d61dc86f704ed05261f488830c45049e24995bb074902a622f9068805b1dc42c49404800b0014054802d024e00f45534127805a313c00280a9024e1a0c3c1800d0e5a05142708e6702921baa093c02d01520014627800d007a1a0c3c1872d028a399c91f81270dd500b605480050492286c016803d13d62e7c5b58a611592313462183830ede09343ce88fb11ea2ca442b88a908d205d460b82db03b630c430c892e83b7076c1fc86ff240d05d630b861507d209ac4618450807b1a2c3968145247500b61248a1b0152001411889eb173e2984564802d1da20a8c5fa8c170ee230ec433858b056e22749348a0b007a0baa016c249046229844dc89eb143602a40028c071876162412b86cd182e0c240ba86ed053a1dc401682a5165215b416e4257849226e411880a90d0600144e292911592095c175c36d16510a8e3419247249e0e7479c425786f227ac3418a1b1e720e2c184831e846302a434180050f061cb40a28e67247e08c43754249815200143c1800d0d161cb40a286eb2476399c91f8231824e05260a4835d0852037c1be82310bea5502118c2a90d5e15049ed414989721cb49c9868b0f060bbc3028f7d0db60ab424341458e5a54ccac1412789761a2c7848fdb1efa19741c682ef259a34ca054c0a91436051400281490196310c5cf8c4916d62b243b787990cea1df41c18fcb024e112c1758c310b5a305a0c3caff16022bec38e876f08d223d2065c105033a032a0a4c0a9028a2b240a48187020a09220a4c0a9180e31245cf87991436001462183dd095a18545fa41058552119c37b82a281530514002876d001a04140a4823108960e5c1758c4716d22e746208c2f182a1dd48268675015108c6082800d000a061c7db8231263e18ac5c2423190d20d944bf4149820a2ac43cc8a9b15fa3edc00681870f1e2be2082c00d028a0014118814908960e5c4bb86f105d6) (q (ReplayFast.packedGroup 6 0x18640e190c72782106412040c9aafe49ec17740b5801201140108005003e19748f185c10c2e1e0c0b080c90de202d47c786130c3207043f3400980420014022865d23c613fc00f85c10c2e1e0c0b080cd020e00347c7890f0c2618640e1859d0c4219440044107aafe550417740cd808a0084002801f0cba478c2e086170f06058405a8f8f0c2618640e881c30b3a1bdc1ed90c70ece0ed205ac021000a011432e9323003e17043c18161238a098c41080b51ff6116441982650cc2083c3d9835d0e261d9c0e990c6816b00840028045003e05841318f4727821d9c30c865d26461e0c0c5935a808b001400f802102c2471402280cd020e05e40a2861d04161e040d280b505420a9c0a980330e3212c4aa740b5834a001400f8045019a041c0a2820b0f0218740b091c51e8e1da43b3824103ba12c425a82c5016a20b4199874f10d50696002801f004201140668107028a082c3c0800d0c3a05841318179034a471427784e309f60a0c12482a1054e054c0198719089a05d427f851903ae094c33087370dd60f4ca9983550f66192419b866f014622f4627888d2422301a124c005003e008402280cd020e0514105878102f205848e282631e8e4f043b487670716074c90f95cd044a02d4019844d0a32085407b87371509082e00689fe828b0014010801f008a05e40b091c502c605147a384e10e5a0e2c28e95830dba0bdc05a882c82f305848e2820a828b011408386f1019a05140028021003e05848e2817902c6082e01781ed243e1f8a0bcc1611e8e4f0412a876703a6520cae6837c82c70a841538090828b09245684107819a001400f804502c2120a066c0050042007c0228161238a186c2dd85e307221be4a9a9177019a00cc2fd8091001a215437c80530b3a0b54069c2c10b0a11947cd40cd816a1f2a022c045019a034c006890f13d60fb2069c00501da0334010801f02c2471430e80d306a20a742da40d3808a0034066890f020e003448789eb02c503360108005003e058413180c7034a471430d85bb019a177c30481d5221205e408880e101c610a48fe80d3159a014c8bb82d11e8e058437c824104aa19c2096c3c1282101161058045000a007c30e812d0f021a2c3968581028a0b92096c61d06f20584378812d04aa35743fe95bb04ae474c02593f484af074c0ea82251066499440f80c084ab3d1c9e08d6103aa3562096cad1025a095a105c045000a008400f80ed0415031e0f680c6841f1ccc39880f684171a140b091c50366187490f81ed0b1a077c2b2851f0fe903b61c582e0808b00140108379003e0584131861b0b7603342ef81d503861674304817901c210a402286f900a645dc2c082d5155a19c2022c0050042033490f81ed02c2471410585f115061ee200fc021000a011400f825501d904ae095931b082505d615082a7073206fa076c0ed000a05d430f40ed800a03b437888e707d2083c30f401f800a00849e283e90fc600c4017801f012302443d286dc81db001407680458042001402282a30cba139c12a82ef24f255fa151c021008a001415182ab0c3d04b6192879928f604b2155c78102da061423642a3800a01143c0829580f6187a105c7810e5a13841048ff904150a0e64a8cb7197a3284513842a82ef278c0bb82530b6d09563c191e30cba27f2022c00507d203340228255121e1bc467c83dc84ab00141f480cd0042239c31b861f0f06197443c84af0c49011600283e90206033401088e7001a0de40d986f10c3e1e0c2e091e30cba147c99188770c524fd40228799056d06ce34286370a3e171c3af81b2849b2a4c581831715fd08de5718b3519361034126423391b2237c3b8874519360d143824231968e234c5a241a98e3e0e92016ccb518f6323c0168cac82f303049758178833b16241b6864b067d05fe028833082f30144119417795f20b744c28ad8825b2a3c5458593151904ae649858918d902a61418ac0808b2a545558779035100f65ee8d6b16250086002802102c201140548781025604b48e2803d017601ac19e8223003600bc1c6813f058a1dac34587af089e46ec30c831b1886305c8f98c4c825b02a4095804502ee04b46278c31180e310c61d8c17189a1624280845f0a6a2244ac94177807a01140028021015204ac0b0861726420e6c1c8844f173e2dac621838302fd05ce5818add15ee2bbc5738179160100f6022812b110a243c0b982a3025602a43c0868b0e5a0514329803d0dd61be425882fe82e701144878021015204ac4428617173e2dac6218c25070609543bf83ce825702a43c08045110a0014010816100f604ac76882ab121e313c5648c3b182e2fd459487710b165012095c00501521e0403d8683008a313c6188ac9180e30ec60b877102e60ec45fa812b282a31320b9cc070b1222144879405165104ae3c0812a80f717c403d853907322042054c045110a00140108161015205cc6248c31173e2dac621867507061df43b78177182e16b43ae9069267222c42278443121d05ce002802102c202a48e28045110a067403e890f189e31245b58ac91652305c15d836d076e1dc462688f5142a20c411b40a9808a2214010800502e631246188b9f16d6301c62186750efa0e0c3b78177182e16b4054417798861dbc5b58b9f070631243be8675186226e444281610c2e309426d85b30722) (ReplayFast.packedGroup 6 0x35e00480050712035c1898145028f073c0028389062654cc3c09163200621841f4815702ca1c643b58ff1006247042f38954828b1e0400283890d0600b43b58861027a22bc0ef895481af00240029255000a28cc01680fd050201b432980d70df101b61c4806d251d035e3c0872d09c60a6a016c00514661e041c48683054a1dac016872d0ca6082412c402da51e25247de40098012035c0b4802d000a0e2418982fd001a0d8c44b916302ae00cc08c8103801e040a08cc2a906f627bc23783f281af00141c4802d24ae002444b80d704160e2492b925505fa490402195b5084207e43d3802f0e2a1484071837d101d040e580814716061c7457f40ff870a051c07f8afe81bb599438a40d7800a0e2401692570de2002406b9255112e0e2492b82fd2482010cada842103f200bc0818d2106fa46ac06e4103805e0cdc4078d1510be037607184c50c36014ca9a824a80db2524391405b94de4e2c539402d801200141c48379005a0c4cab4953300b62b24035ca61180e31246278b6b14ba2ca202dc389062654cc174816502ae05a40a1837922c60034181803300d6016c149886d0eda1e344818905108201b46178c0514be0534593406d86ea1db4036930112a5016e8b1815702ca0eec80181c91ab21bc437b846f0d5d00b6016805b01af0034564800f801a31240078c4e805b00b40029255214a357406e80d681fb0e2420495b50e450376149886d0e021e5c1598c28810b33bc67a82df19a5017612584fd00a5016e002925500ba0024016805b159242946ae80cc80b71a14354844f24aa42946ae8293071221b404284230f461e9c3b58e67247e3ef417484ff28da09b402d405d805a1a140028009071212943b5877324aa42946ae947d00ba035e0668ac880bb0de43b6878d1206017454c87ea819b29846038c4916d62ca40528288810b49548528d5d052651f490d82e900d60de40428a9914bd02161ba876d0f1a240c4828841113601b42e7895280db33440368b1c80d728ac55e8ac310961e5c315402d800a49541c486f10d460a94016876b00d625247de901a80d700141c486f124aa1a8c016876b214a3574149806b08461e9c7de8e67247e0ba427f946d04da016c5648a611892155c5b5405b90da1e34481805b108222ac92e87eb0822334444a8b690576311a035c00522c60e24378925505920a94351802d0ed615842d482931a86486c0ec8ddb05d21ecc38d806b00e3238461d8c251862305c325802280d71db4436878d1206242442088ab0f8601743f5807100d630bc043862e80e31e6c4a98417102e081c4be406b8dfa334416b8b1680bb28ac42588df0f2e2af2016c00524aa0a4c0048a830f46350c90d81d905d2017400688e127722b246268231005a0084307405d85d207643b9875f09fe01746278c0718763094618864b044d01763c68903108222ac02d805d185e021c318405d8fd649742088cd080b7240c44680fd1455003e6268b6b001e00866038c4d0a0230c2004c00507d251f4a8f83890626040c801800905520bf4378800d1d0e3c740bd801f81ba2daa004c00507d2400c1c4947d06260a0402a8d0b12aa1a140048835094a1daa004c00507d2400ca3e838906260154685828112aa002400f80d70262008200fc00507d2400c1c4947d00aa007c3c880218f46101200fc00507d2400c1c4947d06260a048b187d904d6015468586a70ee61d844aa800906021a141bc80c305d2547c0a18293020613d427184fb089a04843cf87a10f46094427f81d9003e10cc5948021189d007e13583790f1a240c42088ab00b6007c6bd808719a2497202dc903101a277c515884b04250086158836d16e23d446f785331ea9007e4c0898904be2222004c28100aa458c37b847502310016002805b02c2008400f865d264600248f1851326ea4bd42e0878300ba3fec03886d1280e02dc132854f0c32169202ec1611e8e4f042ff81d3280d016e0048021000a007c8f1851308964bd41f487e310ee18dc1498144803f00140048021003e05240b091c500b605e493a806b03620a84153803311e2187202dc005004205240b091c504c6007c3c0800900b601740c2861d019a02140b081d3218e474c10f8241016e13742a740858622501c11280850e3244dc05884b510d603da066c0cd0c390516006890f1886041e77e8c4c819b138c27784f5010a074c8e980b70a9d02161888781280e089438c913701621f54375405d800a05240b091c5003e0024768837f0c39016e0028009004205240b091c5003e3d1c48f861d02c2471447885ff016e021402d401f800a0024010801f01765214473814902c2412493a81b105420a9c51481530066144ca63863f08d63f9200fc005004205240b091c5003e002400680cd1aba2b24083805d123e186c0a2405d801a01720a2c00d0de2187446d82c100a5041e002802102c2471400480ed020e097441f838d03da02540da8636820f0ab4002800900421bdc0b091c509ea024c31b85ff0066070c0aa40cd803e0034002814902c247140048f47123e0d2402e40b59ff6471a00fc009000a008428b851509f2042c3af88e703da007c1f48161142a272c14085650caa011636a9354803f239c27c8515036621dc685865509924d52004c0050042007c02287830b82478c32e8d33001202d40648f8f0c26))) (q (ReplayFast.packedGroup 6 0x303200ad47d29fe0ba41548025034e0a4c10081c303a6075427a84e3002a34d40518155162e2c7c4b1822e809b1e3448588c112121f0c4a68ab7158e2afc4a8822e802b1a141c48ce322c6005409085650a3603da010ca3502b900460ab816500650026002838900220c4ca99800922c60084026878100da0f841b182f5013201f402a86550c3e055c2b787190daa470484c86e70dd601fc37c407d800a04cc008406d809a008400283890022051c189404d804200141c48011062654cc00486f1009a0bf40068133073e19541958ac927ea01b40e5861e80db05a449186b8809b0084378800507120044189953306f2008c006806d0502400c4308727039235645644023800a535cacb4021802200141c480210f0201340a24021800a004400480cb07120c4c00b828112aa22cc1cf805522c6187c35b84730f11005e8b1900307d2055c0b2825d0d9e08e2008c0110f02001492a8a3328fa0fa40048389002e0f84148800d2772008420484032b6a07647de84210ed601f411a8a61184a30c460b8c3b0c96081c011408d8e6a1f7203ec6730526186c2ef80530df21e9c3d4844f03a6075456480870dca313443d8497202217b4253845709a2434476a866b1875008692a8291052651f4197832b004201f203fc7a7230610142a6854b0daa07c42cd407d846a0f849dc8a61189a30946188c171876310c1038efc807310143d98215291a10dc334402d82ce29f2010c61b0df22b2454c8a60802f1e04002925514660e2401680fd06221ff4140806d0d161cb43b585030c36172a008c00524aa00241c480210196004400b80390812100cada81f91f7a00bc3d180b4807300341958c1700fa31246278039189901f611a93b9160628bc5778ae715ee081c0c3403996d6310c38e807e802f002401080cb0022003400286f124aa28cca3e83e90c360ddc02984c105822b22008c0050012008406586f124aa0a9c150947d07d228cc1c4916305fa490402195b5022a076476384210ce61a440388011002e2b2403e8293089e021c4178039066e0da46248fad16d500e60598541041e1c5200bc00522c60024a3e92551466008406582a1054e0bf402183892b6a49040ec8ec7084204543398691002201c437883e90c36005c02987a70f52075438a8fd51b320b0401c4087918e22ac34e8cb71946436c657403995de2b9c3258af6802301c4378829307d221b43c689031212231c41880110072113c03ec61d0b36075427e4071aa52037201cc86d0f1a240c44d88c70d3a0dd42e78c0e8023069c30d801700a613043d387a9089e075438a869d1faa15045b1833706d200441d382e28023004402d858b14ad0086002925514660a4c0049163004200e407e86f10ffa0a0432a8d0b00da016402583010c3a204c0798423098a350c27e81d90afa01c41bc886d00fa0214380407d950e016c03e8d4c80730084002925507120a9401c800d029a4a3a01cc02100120014a3e83e90d0a00e435486f7010e02340a6c1d900e10456ada814d02290236002800928fa0fa401080390d0a1aa437b808706f249545198389080a108c0bc923f0a2219a4564808d165105e6004868500721aa437b800507121014a3e83e90042021c92a8a330f622ca41bc8ac9011b31246278b6b184a30c461d82bb06da192c78940878d0a0b2492a8389010e1dac0468fbd1bb6108cada87b30b4e00ea046d163071221b43c6890311560a4c204840505d20c04211859b011a48fc27f854f01464974481884102f205546178c23068230e2046c2e910da1e34481889b0526169c2a480a3011a05ec58f8b1d14622c6c58c87430a8d05ee481889b108205ec0aa8c2f1846297c61c88f90406151a0bdc90302f3210414c8326810f0e24342814d0ec21aa4a3e925522c6070c0e981d509ea05ec0ec8087011a06240bc417b8ec249541c49163080a05043d68179926e15920a6c4030f5a1c4a043c86d0f1a240c455884106f20a4c1748301011a48fc27f851101ee048405180d7029a05541ba8c2f010e18d20aac36d0645053602d807d06450236436871b011a035e58f8b1d075e2c6a046c08d14b230bc61183af1871023602d853100fb509424e943880b72bb457283af15e900e6004802108f21872010c00524aa28cc149947d07d2002403e861b06ee03f437880530982195468584850096153c2a681a303a6023427f87230002008402d8a44804321b43c68903118e22ac42e92fb14ea29c47d78a6c801300840a680550526001400480d707121e0402683132a660f84006916302aa055c2b78719238200e43754155800a008406b800906c6026430f414d800a0084099d4d7200502661c491630102057c2ed404d85521a0c026813314250086002800901ae0f84006838924ae495415382a1146651f41f4878122c605340bc81550c3a310c0bd9011096212d401981a50dc61d940c48669035e00847c98fa1144e192c04c41a5a39204fc3d3840482f7003414986e500731c6c01c4179a2c60e441c492570f02186c23f4149994632bc65b864b02910536002800901ae0f84006838924ae4954149947d07d2053418d8c4d188606bc70c8677118a22a446b802123661c1a01ccc4d1886008401c416787ee38620aac38922c64504093843f0b5d05361c492570c361be20a4cc81194633146578167196d) (q (ReplayFast.packedGroup 6 0x1f41dd86850116059409392550c521bc430c844b00a616741258017a72a018a007c38922c60c4c03680fc800300243c180050712011c1ff80010b821974323876b0e1e4b9a000c005008e108402180090f06008ca9980670f6200040069019060e495414794fb159207247b88077002e003a000c04700ce1ec4a998043001200141c4916306061004008806d00021a2c91d406d8d0a06a2000c00524aa0a4c1818067008e0ffc02180090f06008ca99838922c618642f985fd03a607542fc86f70ed6050434286d500a619540004067808e001402180090f06008c036901900cd01b6a998043001200141c49163060601b4345872d099648ec0b282c880db00148b183890012010c3c18023008e100418183ff2a6618640e981d5039a1bdc92a829300da1d942e285f50d9606a436a805100a600060008a6106f21e4c48188c710ba25ec5158085263901b600280090f06008c02181cd24aa0a4c30c86f70386458c1c480470c2e100418183ff0ed6050430986850daa46dc02994a908b6122c2e995110f2e33f41a58ca8808f00243c180050712011c2e0865d27521eca023c0051a8600243c195330712458c023948d0cca376c1b981f90e461dac92a801b040a1a1435186a51e16003401d8ac9214a0332023c0051a86010c004878300460e243d9835f1bb24ea4023921900cd011e00485c5000a0e24a22878322c60c0c064870d0d96059492a81a900961b5402886f10a9a18642fa86c8808700243c180050712458c021840907d2400ca3e8055062604c43c885bb0a6d010e0048783000a0fa4011c38922c6400ca3e8055050204d4685876b0a6e1a144124021945a278c2c88af0801300141c4800900423d1c5ae81ef203a0f043d4893080430024002838922c601b401082a1054e054c01184f7005e402c3d48406804701b40048047004601fc0028021008618748b182a70542054c50e8389012210843d1859b012602d2048c40708d6285a023c005012251f40218023004201fc8b1806d054e002415081530712082c02384f681230fa4010839f000a458c03682a700120a840a98389012213dc0fa81c3028102460218023041601fe0368021054e0a8400480050712458c03f80910abe40f4238959f0166143a048d16307d20e7c1bb81c3012e00ca03fc06d00420a84011800d0086001403f947d207a0264041c26b0de2230c76f407f80da0024002916300420a9c15081531466008c006804307120fa41cf861b0722014c37c859d2a6a172488f80d280ef0de405f406d8086008c0068021052601ae62188e1020d008e0218009000a0e2401182fd2482100c0fa808300da0a9c035406d85b24952011c043001200148b1806d0106042c90d81f50606008c048925500b201449aa406d80120014021802100da01dc30e90a5146601fc345872d0ca6138c774407f8de203345684077808600240028021062201ac025806d146601dc3c0868b0e5a0afa03bc379214a0a4c378886d129e1c0497d8ce1010a28b454780a515b101ae002838922c656041dd806a80db022c0c2879f0ae901ae20187170ab61eb486f4043801200141c4916300420aa41568043203607d42b2806b0a2611cc01d406b80420aa4021800d001200141c4916315920de415682a50b6a030c519806a808f055c30f4043800a008415682a50012458c1c4834d0d0a1dac04887a120150086a6c8004802b0bac6274009801200141c48f4700420a841278ce322c6005405d8077291628a402194ff0b361872021c403269610848d54015801201b4004800507123d1c00a802100860a841278a3319c6458ca3e83e9008e1874026878100fe102420181eb084200cc38c84b10dd61cd433095cd01ed02766428cc5199232d41148c9c80ff53fc32a807f01b207ac33081bb08f501fe3c080330e3212c43758735105901360068102808f51f4150838922c60e4430d95350daa1124304404385420014127838922c649042ac804303d61eb401983bb21320272010c00900da0014a3e83e90012009400a83891e8e28cc8b183790146008401a9407016e0164a828660806b009415785750f4e0f5a010c00528fa0fa41c48009002a3d1c18880250ffa28cc01085cb00fa00d40e98833000a1ff41889163148d00d630e84c707d20a4c1008d0b0caa00d402581d3043a07641ff89ff07d2069c026804680fb1a2c3968653200a3ba2026c37907d2069c37893b71eba08b44b880d721760db46b74047864a0132010d47d0ffa0c448b180211a160eeca08807d044a011c93280c101c6186c37c957d098a014c597824a80fb0864304402183a620ca00ac005071200247a382a901da28cc671916306f2005401286850042028c03e86f7104e01fa051c42106020d9a03fc685071250b48b186f704ba20fc354948b0d02498c3d3923e80fb11e42cd8545209e144407b405b95ea016c5768ae503b24dbc2a3401580120054036c16d02c2187a00ac005071200247a382a91466009401080150806399c41d918b0f5a4262010c6850f021cb41048502802b001400483891e8e0aa400a8ac9180e313c5948c251862067461d4015800a51f4436878d1216230448487c31206226c420800904020e247a382a907d2069c8b180ed285a00840128685009a0de41ba81db0c3a0054354844f0c16173c4c58987045e) (ReplayFast.packedGroup 6 0x57c0b783790de21e148ba80650bba1dac42d830b0c4600ec4a19529051613f403b80290cb100c62ee85d90ed6216c05e803112850196ab4841b00ca211c2e988b880cb1e143b5841b0776252c032406b80020e1c3c280050bb21dac0b7815f0d9e4c5c006c99d13710016000800526160032013c0270056172a033c81d00010036006876500021e1476e861f0b7a16ec2eb85bf00ce0a9c15083912002026c05080db01ca25cc2a685a321020bc403585d31382017c49c406b927a017c4b64067800a00343b280670c46187c2dd80712afa3b4476e8293133a01aa038c00d0c3e16ec00280672afe0182033cedd001a00043c283870c3e188c2de85d70b7e019c92b82a705420e4449990010136028406d86f10a9a168c9504067801a3b7430f85bb00ce106c14986f113e2267444288fb11ea22a44658a09141a49c45084067883628dc032c9730ba626e2031c765070e0e4c0d082d280c32674296404d8ba62b22023c427032a0f92021c785033e166c21283e48073455401c400d801a187a01cd015066d00de06f93d8801b00342ef402d8d2201c40168337202a13f401ac819235500b68aa885f09f9003676e8623089e13bc0064023916a310a006c001052600341c387850ed619cc0118a1b0d4223ca011c26b0046310c46188e2804709ac3c98903118e1a744d58ceb0ba5007e13589df1d923b3483190af0219003e067938e801b187c311847d0bbd00160028001070e0e941538281013e003c0008387000a0e94006841f0f0a411c25583e500824cac0ec838f05fa0a9c14992570caa027c3b584f7019e19cc36281f50072007a010c1491985007e13585b70a5a005e3508966801b00140008387074a0a0492b8785001a51c41868e4b2ab21ecc07880f507ca19a48f082f1033e542c017903300c2187a006c001070e00141d28281054e027c006800f8ac2187a006c09f000a00041c383a5054e1e143b583bb02460a0417b84cf05a61c3c38592570de20034276861f09d61924007400d824600048238785070e00341e587b30c92187c007c001070e1e143b58673000a0e94195829324ae195418785cd04d6188c2ef918508ee003c71a9557276e03bc01f8dfb002346240a8400f84761a84010400d87ca0dc40a0400580021e141c38005071e107c995948107ca2744004c68b11760bba002c00528fe3b72002cdc500021e141c380050eca3b7414092c1205a03c43aa40059b8a1e14aa0876b051a0f944e6870f23c21912000c00522c60e24004878300024ad400781610c2e431c7a38a330022102420181eb0842005c127925705421b5433e86070b8610049c191c1001a531c3c1861903a6070c0ea80530dea0c74309824b01fe3c9c7a18e931c9236247738f931f2209843d8811f0226555c1a78279024a00dc07d822b00c9005e002916307120024000800f218e009400884031e8e074c00b87650f4e1c4a00bc40903d61e0c3b58833077500460048001001e00141c490c71e8e28cc30b816104021e0c8b1828100220c3c127925705fa0cac197867d001a181c9c18441298e069c30c81d5063a1bd47938f611b120b7c4e4401180020014004800f0712431c7a3816122c6009403686551919003e004800500024ad43c1838922c6003c0ad816d1e8e0fa400882a905421f8c36a860708024e0ca63804c8023001400083891e8e003c1f4816b02b600243c191630a6e158c01a400180121e0c002838922c6000400b85c10cba004420481f5003e008c0e687bb23821f02011c89724aa0a84011401f8712458c1f49479200651f430991c10bd1004600280090f06005c32e85c100020e248b182f9003e225c01187bb23820042011c65d0b821e0c1c4916328fa07cc01991c10386184a00fc2f905fa0e248b183e9200651f415488930c2647043ec857b0169005e002838900121e0c000801f2b6a10247de831328fa0fa40fc802f0036100c21087db24ae3b1c18785e107d6005c00686190df2014c30b84911886305c22e8f271e863a4c7248279068e436441c909728e6074c7734017800a007c1c4831328fa0fa420480012b6a07e4017801b00123ef492b840308423b1c8b183e103aa1bc430b86190f06014c24880170c26092c130811323560cda00fc00100121e0c002838922c60be400f802d112e004409a91c10f7652341b98022805b001400f83891126000417c82fd00121e0c8b183e9001a400c15482a7026a020c04c857b0f22008e3d48404803f001400082fd001e00349dc8001000a0bf4006925506560cbc15382930712495ca3e82f92a660ba40049163003e181c38180330eca063430c81410df20ffc01185f90dca1c6c5648a99005a2a02011c7650f0613cc3d9401f800a0e24000925705fa003492a832b065e0a9c149947d05f254cc004916313da00cc56494450ce607543788e352aae007c54c8a7c803f22d41088a60801f00141f4947c800300243c180050712458c02180010812007c2e081f5001e073429b9002801f00141c480090f06007c2e0876b000210240fa800f001a4954149806b22c60b24367401f800a003c1c4800108061084ada840900121e0c8b1831301fa3ef492a82c903521f6c10286a3001a2b241bc8c4f05d6007c78a400f800a0e2400084030842102402180090f06458c200800f0b8207d422587db0ed6)))) (q (q (ReplayFast.packedGroup 6 0xa403682a7029e19cc37880e104ce010497883a30dd20f342ad85b7179225b445a8917188500a61c3880b093e066488086e8803b007c006801d0e4e206a00ec0290836007c00692f1000a0de43788edd028600741699467271e038490292c50cba002c5948977135900a6000801f001a00143c28edd09a6007403882d328ce4e3c0709205258a19747fb80a30a963d9423c8fe4803f0034978800500021e141c3936706ca16e4145800f05a6519c90280e701c203c41aa81fb003e01040148105101e1bc430a80531fca17f433c85dd08820fd2014c001000a0e1c9b3828b0b7200a489b802b82de020a014c001000a0e1c9b386870fb200a200fc0010f0a0e1c002936705160b4c0738edd10364d3c0b787d90d9e470430a80310de20192006c00d000a00043c28387075200e4187803b00aa0e7c15082a907be0f8c378842503320c549b3804d28e21a54818802b2382110430a936300a6019420a91ab0f4e4fd403a801e80cb4d8c029859d0ead013698483ba807700041c38005001a00ec00e804d09a6019434a8785100e013c01c944707ca51c419c4065807200ec02680012b4e003400283870c4a0194358841d00ae1e4403c406584d6007426991af0f0a0e1c9e584e30d5e1d94121926b00f2019419c80b900ee1b3c212881480cb1e141c39471102a019203cc01d00f220f4a388353294101e600e93db066a0dbca388438807701340008039001a001401d86f102de057c2dc85dd0c2a01949b1805311fa0cd40a58678809b000401c91af2b4e003400283871132028400681fd000200e4ad391af000a2264135801d070e1004312804d00f20ce405c8077084a026203cc04d00720004ad38005235e003444c878500e21bc431281fd04d608d400e83870802050c17b8077067645ac8d58079089e14ec339808b1436310c4428ebd07e23042045c44f02861e4c48188c711361754698869910de237a03cc4fd065a571a03bc0b9016600cc3f9826109663aba026c0390002569c00291af001a22643c2807100fa050c3a985d307b900e6006800500021e141c3803900aa0e7c1ef83e3011e17f42fb81990c02511c18a8d0522ea14dc35186150fa6060c291936300f100e6000841b001a00143c283870072022c05284d3003a201c34a804926ca01dc5e4804c814b001404586f1001a0d9430a81fd26c601dc4158578811700e4000800d000a1e141c3808b0c4a02949b285c10cba091c1ea87ff0839029600680390116106c5e4899d15921cbc626810905d61c7439f823311d5028e20d81432ad2249c0be408b800a00041c3936706ca057c0b786150d121b3c30193630dee148c03cc3c50ead00e6000800d000a0e1c01c86f100f2022c050d3650986091a045c06d133a310c5648297165101e61c3840126ce057c0b786150d260eec80083fb26c6014c25f80db0b461d5a01cc00500021e140c18070801b00340008387074a0a8492b808b000a1e1431280a3127600e49b285c1137a197c361950a807300340008387074a0a84002808b0c4a495c051893b0de209ac1499047179201e42138425079651c405294350ce600e450d8022807300e40158829014102964f682a1054e4c1c019407981462f24045800d00020e1c1d282a1000a189492b893b13da1bc41498235208e1e141f285fd0bee066c0c59205016a0194339871b0056110401c84fd0afa031403c879314364c3439740799206231c44d869b04d626ac9db80788147022c3128001070e003492b86f104d60e9415082a7208e00142008099084a0f2c9848033012e171432e844b249a13942db8a0b014314343a489d2812f00cc04b814e81331e141f285fd03324814019873326110246640805f143d003676e800d06220a4c0458001000a1e141c3806d0b8219741ea864103ee0f92036c9b50f7d003676e800106f2022c002838700da09ac312800d26ca170432e86a307aa493427280911592230c9db40918836245a006c0011dba001400683871016025c24f406dab3a01b2045c00500020e1c9b383650116025c0008005070e4d9c1d282850f0a1854048829f26061b5204bc7850dd206640fd842707c9024e06d80e706fa56a2048d2570b72185423f85de811700142dc8001070e4d9c76e828500520abc041c2b5166d00a600285b900020e1c9b386a50bbd00160008785000a00a48b18387071e160c20f932b29020f9416687d90c3d01be34584e100de0bba03fc53b0d5d01f63638a1a80e31a1429d81de80d70cd4016c111067100a630f800500020e1c0af816f005200b42c1806b073e0a8426f8395059e4c22035c029000a00040b7815f005a569c2ec83aa805b00140148001005a05bc0af8785070e17742ec94ad0ed60eec032806b0f0a0e1c8d7833506722024088837d01e210949b6402d800a057c0008785070e1764016806b873e137c13492e101e204ba016c001070e1e14002815f02de00a401d86f10bba188c2ec876b005a23f4032c785070e0a3497894712ab21ecc87583e4805b0eec04f802d2b4d00ee0b7815f00021e141c3810513de0aa4233837b0a5e1232014c001000a05bc0af8785070e17742ec876b00521a2c94a85db128600ea030c00b1ab2251a01dd31700c100a60008387000a17640b7815f00d61bc403280290c460c640024029800200142ec806b070e) (q (ReplayFast.packedGroup 6 0x14c37c824b0bea1b7a00cc001070e00e4002800d04ea3714abf841b03260f9c25e928904f616a42e080410c722f2497981d7028615444c6400d807200040028029001a00649ae82a1054e055c04987d0803300a401c8001000a00b416680230ffa44dc00c8506804700a40168dc5000200e41668785000a0034011841b070e4a2415685b50a8616a44ba935d028600ea013c86511d61cfc1758ac8804705a40c282bd24b1003600083870f0a0014014800d26ba05a40ab80390046009c16782a103c21384186804f054e013402083e7031e187427e8055260e166a02ac001000a00e4014800d0046009c16783870f0a0a84153935d02d2055c02680410c3a0784270830d009e13f48d5885f066d013e98380d0809b1fb409c4027800201349ae4023800a0004006935d02d200a41548039054207840ab8143070e0f9c0c787850df200b416784e10d8a1dac3f885a9004e16845e4823500fa154401188fb14d62efc4548a06809b0f9c1c381b721c9008e03e8926801b00041c38005005200e43c2802d009a008c0b4815702ca003489b404d805200b40008039000a15cc9ae8165226e1bb430e4049a51245d2006c683001a1aa201dc9c70aa24c743bb89c28073000400283e70f0a0e1c016802911de08fc0db83a2805b000400283e70f0a0e1c1f181b7004500a6000827b0009008e00083872992001200ec6cf037d003635287f0801356744dd4005801a000498591632656107c0028785070e0074098802300121cec4d28171073e013c014835b079a274401681f926ca19743f0402d81be0df419d4029803a0034000932b026200141c3916300461cec0b88057009e01244d2839f0f0a107c1f28ec7048a4d942e0865d1de618949d486d30d8213f4062833a80474c2c995841f0f0a0e1c97883e51d8e4d9432e8ef306be1c2c69f865b0e710076000800d22c60014135932b2616107c3c2838724aa0a4c140801d07ca4bc41ad80410c0e002418382b905520a9c19786cb080e00cc42486c5032e192413081210afa008c312859b0b6e280c284866d117a22fc46389051c321e4c50f4023800200348b1800504d6495498583870f0a4cac20f801d07ca4bc4004828106b60c1c19782b900820a9c4248261024215f430386cb0c921b143b282a9074617842db8a030cda22f445f88c7120a1a7c3c99228803b4c2c995841f0f0a0e1c76381370b82197477993a9054e478c4908d3e801b00740008387000a0034166802900720a9c3ef8e4b00460e7c0208293005a1e1401d8235106a05c417383150ce61b1475786490cba09ac5e481ad12da280c45a89ab265d00ee16682cf070e181c98387d8807300a40008005001a0074011802d070e569c8d783cd0072018416682cf109201ac1304039800246bc1e495a7059a0b3c3c28387061a133c39684cb05de01bca2e86e104c202b437c402980760034002800100520004002800d003a008c0168039007700041bc801d1b8a008c00682cd000a0e1c30393670fb200ac362809b00162592016c785070e1a0c43188350a760ab435740238002003400e82cd000a0e1c01190471dba0f34153803b10921974016403b803a00041c38005001a0b340118edd054e1f7c72582cf260d00b61668849029e06f433381fa804700b4011801d001a0014000838700764d9432e8871079a1f8201dc023005a003400e80399b8a55fc01c402d8046000400e800d000a0e1c94492570b8237142a18edd0c721894768894080470004006801d059a00141c393670b721b5c76e824300560a9c8238093079a21240de865d03f5007600e800d00020e1c011802d073e0c54872402d803a00b4153800d000a00041c3803b096e01349b2865d25ea1f3a026c005001a0004016801d05420a9c1c386070126025a01dc62500470014006801d005a0a8400083870c0e008c04987d880470004002838726ce19cc006801d005a0aa401882a705420a4c303826b0126176c04b819924b2185437c94b10b6e25b401189eb05661f32011c5d3004500b600e8005001a00b401580010f0a01340188038805b0014006801d005609c4312402b80021e141c388630b7200ac8ba40298f0a013200ec03b0002569c00e80291dba001400680310c4a01b404684b700ca1d9412186e50e6e03dc1c3872700aa00b4033406d80ca1d940148001000a003401d8edd003a00c431284b7070e1c9c02a95a7235e1b04033806d21d217f4902406d8f0a0f949268425005a0982033c02900020014006803b1dba007401883870e4e015419a406580520004002800d00763b7400e8031070e1c9c02a8785106a0186027833880ab1e14a38830d07ca038407880f5033226fc748403b8052003400280010f0a00ec026c5c10cba0f0c2bd403b800a003400e8031005200e65e48235083623d4465899d18862b245949579189900c6345872d247500a6000800d000a0e1c9b3868f005202049a795a70bb500a60008005001a0e1c9b3868f0b721aec00e86070f0a0c2c033816f0fb2036ca439081003e185437c401f8136018200ec00500020e1c00688630d061e1403f8066801b00140008785001a007c00e829304fe4b84477938f01ce03c4902865d03f600a40368031073e134c1434031801a007497080e704fe00140008387003e0a4c477938f240a19743c280f103f6) (ReplayFast.packedGroup 6 0x2a2020c15b11d2088408e81c500b9008e01f8005005205b40b581430012001c14980230b1e0112014c00700820a841538001007e00240028de3278a01343069033005200b2026c0050002378c9e2800700820a841538785070e00cc36a9099072201348f1861e809b00140008de3278a010400382a1070e1e1436a8391054e00cc8e0802d0eca187c121804ba0b24ef2022c90f127d010600380010f0a00fc1c380090ffa02d43b28311000a378c0069365030a187a01fc007000200146f1803f02b64f1400ac39f054a0aa43c28387101614dc26f81810081004e1bc8015035628844f489f9144a004c511403f800a000400382a900120a943c28387285a378c096803f03ca04fc09b802f0c1a210c3b585270d461a9402280c1021e499407080e30e7216dc02589271415012e48689cf058623fc2c48fa6808b0894129826f023a0de40228927002a3d846fa83d9180d011648689cf058623fc0804041825e018a01fc00d238a0072004c007000200146f18785070e00248b1841f2656338c985838f060607ac97884010daa202c1f2868106861e1c3788655009608941378625023a208a011c00700021e148ba85c1007900260048093000e00241508005004605ac0b6815b077600b2004c001000a001c004802302da1e141c3839f02d60abc89b803d050a511c1f140238002001400380091bc61e141c38023278a00e427c810b050219540f680448073378c3c28387007249d405d80d50446079409f826f0ed64f5c08d811d0e424f3201cd3c50f0a0c4406a80b100a244dc2ba87a7041e0f94122952c8047000400280071bc60e1c01180930072058c0f6952d012900f600080050077378c30f4039800200140038009004600a415082a7061e1bc46f18387278a00b43b286730d220eec0939463277a00d401c81ff141616dc9d5826f04320474290805f180d00e60ff86f1052608043c986a1121623040bb8bff04ee16dc31284c704024eac1378219023a1484070811b0252017c97089132aad00d68aa952b044900b600080051bc60e1c0a7861e8053001c15082a7061e00043788293000a378c3c283870b9a4c841c88561089e11fc36a84f10ed6185409194630ce64ef40ec81ff0052021c45e8a0b0b6e094c6188c3b2a2e3092014c1d90526378c10087931206242c46388c10d3a259c2db826f0432038407c811b25c205dc008ce352aae00fc00880a6804700140009047000e00243788de30f0a0e1c1bc8023030a04b40f488430c3e4d948f1865d0e1248141e48029121e005467a83dc80530de405480850051008e0008005000e002400cc311001b04b406a8051123100266f18785070e50b415482a50d0a00240c8876b02b604ec1f2813f084e4ef2005c3e30bee51aa003c0010f0a0e1c00283a500164cac10b916304364c2c6f1838f001a009417c87e508824704a7f816b02b6488c1d0833b023245ac8d586f1000d00368b1830308021f92005c023001600040028785005a00340d88069015610b405d8353044246ac31e93cc801b0014016800d0de2008c0058001070e0e9491183a11bc61e1449280192a16086c19d916b006a187c31291e31f1e13f2016c00d0046002c0028001070e0e940a19223007600e4339820d0f26240c484889b11aa1f0c016926f0baa174498a874d007a164c614403d91b231cc63c8c7518ee4d5c044403b80d210b41a9837d23563b849e6403980020e1c3c2800d004600141d281430742488c10687931206226c223802d982a304c4ed8ed31821008e002800b00020e1c1d2816b02b6569c1dd8023000a00041c383a502b605ac00595a70776007c200814f05f610b441b400d801600140008387074a05ac0ad83a10cae4f2c1bd400b801a00140008387074a488c6f1878506f200e4378802d007a1d94185803b0c3e1974936821b00162ca201dc6730c4e050c3c989031212231c44d88d911aa1f0c12d85d3121a255c161898f1002200c34c811724de00ea01ec02d0033000400283872446378c00c4015802a2b22016c00d007200140008387244608d41d28143179200b43398041121e310c48888f5116a2284465804d007a0a5c11b9315167101361268b0080831e4c481890911aa1f0c46c889b118e2f242e98159121a255c4c78801100649bc98a81170d3200ee3ba8088807300040028387074a488c1d08de30f0a00e49e287b50b82187a01cc001000a0e1c1d2816b02b6378c01693c50d9d00b60028001070e488c00687850ed616a45e483a502860e84016890f0aa2305a011d365003d00360028001070e488c6f1800d074a056c0b593c5077600669b2861e801b00041bc8005070e0e940b58de309421bc4006800500020e1c91184a1046a0e940b5815b02861e141dd876b0b5200e4487888518860064011403980020e1c3c28005074a056c0b583bb0742488c016c7931206226c0a18447131e174c3cc89908053260c2e940238aa22b8a006c0e50019007e00080051bc60e1c911861e801b027c06d80e701d24dac840801e800b00043c2800507ce00348b1841f2656400ca3e853d261635cc0fa827f02ca1f4497840198aa223d464c9273166900360008005070e00e400682750c0e0b3c00c93090f8d00660028039001a000413a8193059a0f9c1c3801900520104157816500b2075c30c826d1d82))) (q (ReplayFast.packedGroup 5 0x40028de300224c8430f4011800200146f1861f0012007c15082a705520a4c0008007000a378c3c283872a1e05b41c885db0ac2113c220848f0ed6518c27886730d164ef426b84ef03b2520400886e507921ecc324803704de16dc00b8a0f1446286446780208023002400f82a9000e00041c38785054e0a842b0876b0d1600140b683910882123c277867309e2176ca318123089e1734149830f1bc6080438d87350e6e033c07b80f9015e57341298935002205cc02d86a117fe04045784009800200146f18785070e0024063800f0c3e006600280070002378c3c28387124217049b291e30cba05ac9b892050af60f2c823400fa44601ec0c24009801200040028de32789002e94486830d5e4b749fb400980160024006c001000e00146f18785070e006c0ad85c500923b72004c001000e0e1c00586070f0a0014004800d02d60f441a184f7059a16a400c803124761c6c7e485550526003a00cc2cd070e181c3c2856504e24ed4357400d800200146f1800d1db9005698791c900b9003e5e48235005a237c4938026801700041c38785000a00ec004c16d244601ec00c4007800200146f18785070e001c004800b22c6107c995930b071e07ac978880b07be0f94a7f8655073e003a009c9e718fd003e11293ab2c361ce4779400b800e00040028de30f0a0e1c011801302b6002c15093c506861b5484c94c6801700043c2800f000e0014009816b22ea0e7c1c3815b1bc644dc0054013800a008c00480070002378c00982a1017649d4111823d04de038408d830d2695004e0008005001e00240038de30f0a0e1c3fe8311016a004c30f85c1009603c407984270cce071a009c3110f0a061406a8051226e004c07880f3007d004ea4f93bc801f001401180070002378c70e800f02b60052007c023000a000400382a91c3a0a943c2807b00120a4c6f18387003a00bc0148035277a04fc09b81ed0ed61a8c35283b301620864009803d00820f94970800f01ea481429486490a8a15f43b687931206242c460866d02b1010621287a901ee3abc2598624805303c49708028803b00140009047000e008c70e82a5070e50b40048de30f0a097440585650d9e007437b90990ed6167c2cc804125c20f249c780f1037101062cc8785008603c401fc4270e720f944f0952c805b255c4e7898f125a200a014c785008d008e00080051bc6001c01f80290f0a0e1c01182a1073e00249e2802d0686171c4d88269125604ba016c005005205b40038023054200fc0008785070e24941cf816b02861bc46f193c5068600b48e0876504d207fc30f8243008245540bf8625041a13f440c92e127ea) (q (ReplayFast.packedGroup 4 0x5ac1e8834309ee0b34008839f0fd100460008007059a4e8c1ac85f51ee1003e005800d000e00041c38607000a00246f18785208e3b74405802b001e17048f1865d09ce248494a86290da215eca0383cb04de1ecc08e8014801f1e1406a804b00a2109c0cd8010801700040028de3070e1e14005800f0c3d002e00280011bc603ac00080051bc61e141c38edd04e6002c18880d5009601442138011a26e0f92005c0050002378c3c28294801300040028de3278a002c00480050022056c0b6801900020014004800b0022378c07540118002001c0028de30f0a411c76e8175054e1c64345860c801700040028de3278a0044003800500260f44000800900160e1c3038343059a48ec38d87e3073e1eac2aa82e902861e1400b801b1886313460b86770f6e301a00dc7931206242444d88d90f86111c60a812b0e79004e0088001000a378c1c3800700123b7415382a10e061e1400b8607006617140cc857b0cca1ba40f281d90996002c09386250bf2004c00d84fd22aa456c31d401ba16a57342d140138c920b2c339829304021e143629013086a0f942128261015e0074129812106d2006c009809d067e1624603401d8036004c0488c4d0cde4ec470c401b8f261a845ff805f04ed002e1c3942d0552002a00bc16d00f6020435a827c8023) (ReplayFast.packedGroup 3 0x8387000a378c003800922c64cac98581eb0006093c17c87190bb61c0c30f4003a65607ac3eb841f22c600941eb84e105de078c2b8950700061f940f382c6801300040028de3278a0014004800700021e141c3800b017600340ad816b09ee00440d88069085a003c110835306fa248448a401182b60e1c15083430daa078ca63400f817606c4034842d04420d4c8d593cf279a18f409e400d8012001400580bb0002378c3c283871dba495c93a8223054208f413780e100e6046ca42813f269600e48ce400b800a00040038785070e002c303800d001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43136 : (runProg 6 (evenMask 217) (s43136,get4 s43136 0) p43136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h52 h54 h64 h84 h90 h94 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have good : Claims4 f s43136 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3441,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z652,(R (R Z4830 u32 32) u96 96),Z652,Z652⟩,⟨Z1490,(R (R Z5603 u32 32) u96 96),Z1490,Z1490⟩,⟨(R u108 Z2224 108),(R Z7014 u52 52),(R u108 Z2224 108),(R u108 Z2224 108)⟩⟩,⟨⟨Z164,Z3661,Z164,Z164⟩,⟨(R u65 Z843 65),(R Z5052 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1754,(R Z5741 u124 124),Z1754,Z1754⟩,⟨(R u57 Z2524 57),(R Z7250 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z339 7),Z3858,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1064,(R (R Z5188 u84 84) u124 124),Z1064,Z1064⟩,⟨Z1879,Z6715,Z1879,Z1879⟩,⟨Z2738,(R Z7520 u52 52),Z2738,Z2738⟩⟩,⟨⟨Z514,(R (R Z4426 u32 32) u96 96),Z514,Z514⟩,⟨Z1235,Z5494,Z1235,Z1235⟩,⟨Z2036,Z6851,Z2036,Z2036⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7761 u28 28) u52 52),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3498,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z702 u94 94) u110 110),(R Z4896 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u127 Z1594 127),(R (R Z5621 u32 32) u96 96),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R u108 Z2292 108) u124 124),Z7071,(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3713,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u90 Z895 90),(R Z5103 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1773,(R (R Z5800 u112 112) u124 124),Z1773,Z1773⟩,⟨Z2589,(R Z7292 u52 52),Z2589,Z2589⟩⟩,⟨⟨Z386,Z3895,Z386,Z386⟩,⟨(R Z1098 u54 54),(R (R Z5241 u32 32) u96 96),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1919,Z6742,Z1919,Z1919⟩,⟨Z2829,(R Z7603 u52 52),Z2829,Z2829⟩⟩,⟨⟨Z543,(R (R Z4448 u32 32) u96 96),Z543,Z543⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5521,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2079 u120 120),Z6886,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u128 (R u127 Z3243 127) 128),(R Z7840 u52 52),(R u128 (R u127 Z3243 127) 128),(R u128 (R u127 Z3243 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3528,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z739 71),(R Z4964 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),(R (R (R Z5640 u32 32) u96 96) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7135 u28 28) u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨Z296,Z3762,Z296,Z296⟩,⟨Z935,(R (R (R Z5121 u32 32) u84 84) u96 96),Z935,Z935⟩,⟨Z1815,(R Z5855 u124 124),Z1815,Z1815⟩,⟨Z2640,Z7406,Z2640,Z2640⟩⟩,⟨⟨Z436,(R (R Z4072 u32 32) u96 96),Z436,Z436⟩,⟨(R u7 Z1135 7),Z5303,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1957,Z6774,Z1957,Z1957⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7650 u28 28) u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u108 Z581 108),(R Z4548 u124 124),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R Z1366 u28 28),(R Z5552 u112 112),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2121 121),Z6910,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3611,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z783 u32 32),(R (R (R Z4989 u32 32) u96 96) u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1730,(R Z5687 u112 112),Z1730,Z1730⟩,⟨(R u127 Z2441 127),Z7193,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 Z321 71),Z3821,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z982,(R Z5151 u84 84),Z982,Z982⟩,⟨Z1851,(R Z6095 u52 52),Z1851,Z1851⟩,⟨Z2660,Z7454,Z2660,Z2660⟩⟩,⟨⟨(R u90 Z478 90),(R (R Z4202 u32 32) u96 96),(R u90 Z478 90),(R u90 Z478 90)⟩,⟨(R u71 Z1172 71),(R (R (R Z5436 u32 32) u96 96) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1995 7),Z6813,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),(R Z7710 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z621,(R Z4756 u84 84),Z621,Z621⟩,⟨Z1390,(R (R Z5584 u120 120) u124 124),Z1390,Z1390⟩,⟨Z2189,Z6960,Z2189,Z2189⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3447,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z657,(R (R (R Z4835 u32 32) u96 96) u120 120),Z657,Z657⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5608 u32 32) u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2230,Z7030,Z2230,Z2230⟩⟩,⟨⟨(R Z188 u84 84),Z3670,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u65 Z851 65),(R Z5061 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1758,Z5757,Z1758,Z1758⟩,⟨(R u121 Z2542 121),(R Z7256 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3862,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1073,Z5218,Z1073,Z1073⟩,⟨Z1894,Z6725,Z1894,Z1894⟩,⟨Z2757,Z7541,Z2757,Z2757⟩⟩,⟨⟨Z520,(R (R Z4430 u32 32) u96 96),Z520,Z520⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5506 u120 120) u124 124),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2044,(R Z6861 u52 52),Z2044,Z2044⟩,⟨(R u121 Z3059 121),Z7777,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3505,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z707 7),(R Z4907 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1600 u96 96),(R (R Z5626 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2310,Z7079,Z2310,Z2310⟩⟩,⟨⟨Z269,Z3733,Z269,Z269⟩,⟨(R u90 Z908 90),(R (R Z5108 u84 84) u112 112),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1789,(R Z5817 u112 112),Z1789,Z1789⟩,⟨(R (R Z2607 u118 118) u122 122),Z7299,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u1 Z398 1),Z3939,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1102 u54 54),(R (R (R Z5245 u32 32) u96 96) u124 124),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1923,Z6747,Z1923,Z1923⟩,⟨(R Z2850 u63 63),Z7612,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z547,(R (R Z4453 u32 32) u96 96),Z547,Z547⟩,⟨Z1341,(R Z5530 u124 124),Z1341,Z1341⟩,⟨Z2083,Z6890,Z2083,Z2083⟩,⟨(R u128 (R u127 Z3247 127) 128),(R Z7852 u52 52),(R u128 (R u127 Z3247 127) 128),(R u128 (R u127 Z3247 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3547,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z746 71),(R Z4976 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R (R (R Z5645 u32 32) u96 96) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2401,(R Z7150 u52 52),Z2401,Z2401⟩⟩,⟨⟨(R u7 Z305 7),Z3778,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z943,(R (R (R (R Z5125 u32 32) u84 84) u96 96) u124 124),Z943,Z943⟩,⟨Z1819,(R (R Z5869 u120 120) u124 124),Z1819,Z1819⟩,⟨Z2645,(R Z7421 u52 52),Z2645,Z2645⟩⟩,⟨⟨Z458,(R Z4131 u84 84),Z458,Z458⟩,⟨(R u7 Z1143 7),(R (R Z5418 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1973 u118 118),(R Z6783 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2938 57),(R Z7671 u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z586,(R Z4594 u112 112),Z586,Z586⟩,⟨Z1372,Z5562,Z1372,Z1372⟩,⟨(R u121 Z2128 121),Z6919,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3632,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z806 u112 112),(R Z5010 u124 124),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1735,(R (R Z5705 u120 120) u124 124),Z1735,Z1735⟩,⟨(R Z2449 u112 112),(R Z7200 u52 52),(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u71 Z326 71),Z3825,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1023,(R Z5166 u84 84),Z1023,Z1023⟩,⟨(R u108 Z1855 108),(R Z6341 u52 52),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2664,Z7469,Z2664,Z2664⟩⟩,⟨⟨(R u90 Z482 90),Z4238,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1182,(R (R (R Z5440 u32 32) u96 96) u120 120),Z1182,Z1182⟩,⟨(R u71 Z2010 71),(R Z6829 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),(R Z7725 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z629,(R Z4782 u124 124),Z629,Z629⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R Z5590 u32 32) u96 96),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨Z2206,Z6975,Z2206,Z2206⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3456,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z669,Z4864,Z669,Z669⟩,⟨(R u62 Z1520 62),(R (R Z5612 u32 32) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2235,Z7048,Z2235,Z2235⟩⟩,⟨⟨(R Z192 u84 84),Z3677,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z859,(R Z5069 u84 84),Z859,Z859⟩,⟨Z1762,(R Z5768 u112 112),Z1762,Z1762⟩,⟨(R u121 Z2550 121),Z7267,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3873,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1077,(R Z5232 u120 120),Z1077,Z1077⟩,⟨Z1900,Z6732,Z1900,Z1900⟩,⟨(R (R Z2766 u118 118) u125 125),Z7583,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z526,(R (R Z4435 u32 32) u96 96),Z526,Z526⟩,⟨(R u121 Z1276 121),(R (R Z5512 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2052,(R Z6872 u52 52),Z2052,Z2052⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7801 u52 52),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3512,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z716 7),(R (R Z4924 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1668 1),(R (R (R Z5630 u32 32) u96 96) u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2319 u46 46),Z7100,(R Z2319 u46 46),(R Z2319 u46 46)⟩⟩,⟨⟨Z288,Z3739,Z288,Z288⟩,⟨Z917,(R (R Z5112 u84 84) u120 120),Z917,Z917⟩,⟨Z1794,(R Z5830 u124 124),Z1794,Z1794⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7341 u52 52),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z418 65),Z4010,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1114,(R Z5266 u124 124),Z1114,Z1114⟩,⟨Z1931,(R Z6754 u28 28),Z1931,Z1931⟩,⟨(R u127 Z2865 127),(R Z7621 u52 52),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R (R Z4458 u32 32) u96 96) u120 120),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1358,(R Z5539 u120 120),Z1358,Z1358⟩,⟨(R u57 Z2093 57),Z6894,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z754,(R (R Z4981 u32 32) u96 96),Z754,Z754⟩,⟨Z1713,Z5655,Z1713,Z1713⟩,⟨Z2408,Z7158,Z2408,Z2408⟩⟩,⟨⟨(R u7 Z312 7),Z3786,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z964 u84 84),(R Z5133 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5991 u28 28),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2649,Z7437,Z2649,Z2649⟩⟩,⟨⟨(R Z465 u26 26),(R (R (R Z4139 u32 32) u84 84) u96 96),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u7 Z1149 7),(R Z5424 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1977,Z6790,Z1977,Z1977⟩,⟨(R u57 Z2942 57),(R Z7689 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u108 Z590 108),(R (R Z4662 u112 112) u120 120),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1377,(R Z5567 u112 112),Z1377,Z1377⟩,⟨(R (R Z2159 u44 44) u46 46),Z6924,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3359⟩⟩,⟨⟨⟨Z155,Z3644,Z155,Z155⟩,⟨(R (R Z810 u96 96) u112 112),Z5030,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1743,(R Z5723 u124 124),Z1743,Z1743⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7220,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z3830,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1047,(R (R Z5172 u84 84) u112 112),Z1047,Z1047⟩,⟨(R u108 Z1859 108),Z6503,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z7491 u28 28),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z488,Z4376,Z488,Z488⟩,⟨Z1205,(R Z5462 u124 124),Z1205,Z1205⟩,⟨(R u71 Z2018 71),(R Z6839 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7741 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z637,Z4816,Z637,Z637⟩,⟨Z1458,(R (R Z5594 u32 32) u96 96),Z1458,Z1458⟩,⟨(R Z2212 u44 44),Z6985,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3472,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z680,(R Z4881 u124 124),Z680,Z680⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R Z5617 u32 32) u96 96),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u108 Z2277 108),(R Z7058 u28 28),(R u108 Z2277 108),(R u108 Z2277 108)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3707,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z880,(R Z5093 u84 84),Z880,Z880⟩,⟨Z1767,(R Z5781 u124 124),Z1767,Z1767⟩,⟨(R (R Z2581 u52 52) u54 54),Z7278,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z367 71),Z3877,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1082,(R (R Z5237 u32 32) u96 96),Z1082,Z1082⟩,⟨Z1908,(R Z6738 u28 28),Z1908,Z1908⟩,⟨(R Z2771 u125 125),(R Z7592 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z535,(R (R (R Z4442 u32 32) u96 96) u112 112),Z535,Z535⟩,⟨(R u90 Z1316 90),(R (R Z5516 u32 32) u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2057,(R Z6881 u52 52),Z2057,Z2057⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7821 u52 52),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3521,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z723 7),Z4955,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1680,(R (R (R (R Z5635 u32 32) u96 96) u112 112) u120 120),Z1680,Z1680⟩,⟨Z2334,Z7123,Z2334,Z2334⟩⟩,⟨⟨Z292,Z3757,Z292,Z292⟩,⟨Z924,(R (R (R Z5117 u32 32) u84 84) u96 96),Z924,Z924⟩,⟨Z1805,(R Z5843 u112 112),Z1805,Z1805⟩,⟨Z2633,Z7370,Z2633,Z2633⟩⟩,⟨⟨(R u65 Z427 65),(R Z4044 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5290 u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6761,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2874 u120 120),(R Z7633 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z577,(R (R (R Z4464 u32 32) u96 96) u124 124),Z577,Z577⟩,⟨(R Z1362 u28 28),Z5546,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2112 121),(R Z6899 u52 52),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3598,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z773,(R (R Z4985 u32 32) u96 96),Z773,Z773⟩,⟨Z1723,(R Z5670 u124 124),Z1723,Z1723⟩,⟨(R Z2427 u63 63),Z7181,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u7 Z317 7),Z3803,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z969,(R Z5142 u84 84),Z969,Z969⟩,⟨Z1847,Z6041,Z1847,Z1847⟩,⟨Z2656,(R Z7446 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z470,(R Z4172 u84 84),Z470,Z470⟩,⟨(R u71 Z1165 71),(R (R Z5432 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1987 7),(R Z6804 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),(R (R Z7695 u28 28) u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z599,(R Z4733 u84 84),Z599,Z599⟩,⟨Z1384,(R Z5575 u124 124),Z1384,Z1384⟩,⟨(R u108 Z2166 108),Z6939,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3376⟩⟩,⟨⟨⟨Z160,Z3651,Z160,Z160⟩,⟨(R u1 Z823 1),Z5042,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1750,(R Z5729 u120 120),Z1750,Z1750⟩,⟨(R u57 Z2516 57),Z7241,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z334,Z3837,Z334,Z334⟩,⟨Z1054,(R (R Z5180 u84 84) u120 120),Z1054,Z1054⟩,⟨Z1863,(R (R Z6563 u28 28) u52 52),Z1863,Z1863⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),(R Z7510 u52 52),(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z500,(R (R Z4422 u32 32) u96 96),Z500,Z500⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z5476,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u71 Z2023 71),(R Z6843 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),(R (R Z7752 u28 28) u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z647,(R Z4824 u124 124),Z647,Z647⟩,⟨Z1472,(R (R Z5599 u32 32) u96 96),Z1472,Z1472⟩,⟨(R u108 Z2220 108),(R (R Z6999 u28 28) u52 52),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3443,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z653,(R (R (R Z4831 u32 32) u96 96) u112 112),Z653,Z653⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5604 u32 32) u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u108 Z2225 108),Z7017,(R u108 Z2225 108),(R u108 Z2225 108)⟩⟩,⟨⟨Z166,Z3663,Z166,Z166⟩,⟨(R u65 Z845 65),(R (R Z5054 u120 120) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1755,(R Z5745 u124 124),Z1755,Z1755⟩,⟨(R u121 Z2535 121),(R Z7252 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3859,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1067,(R (R (R Z5190 u84 84) u120 120) u124 124),Z1067,Z1067⟩,⟨Z1883,Z6716,Z1883,Z1883⟩,⟨(R Z2740 u54 54),(R Z7524 u28 28),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z515,(R (R Z4427 u32 32) u96 96),Z515,Z515⟩,⟨(R u57 Z1248 57),(R Z5497 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2038,(R Z6854 u52 52),Z2038,Z2038⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7762 u28 28),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3500,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z703 u94 94) u110 110),(R Z4899 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u127 Z1595 127),(R (R (R Z5622 u32 32) u96 96) u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R (R u108 Z2293 108) u112 112) u124 124),(R Z7072 u28 28),(R (R (R u108 Z2293 108) u112 112) u124 124),(R (R (R u108 Z2293 108) u112 112) u124 124)⟩⟩,⟨⟨Z247,Z3716,Z247,Z247⟩,⟨Z897,(R Z5104 u84 84),Z897,Z897⟩,⟨Z1779,(R Z5805 u124 124),Z1779,Z1779⟩,⟨Z2590,Z7294,Z2590,Z2590⟩⟩,⟨⟨Z387,(R Z3903 u84 84),Z387,Z387⟩,⟨(R Z1099 u54 54),(R (R Z5242 u32 32) u96 96),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1920,Z6743,Z1920,Z1920⟩,⟨Z2832,Z7605,Z2832,Z2832⟩⟩,⟨⟨Z544,(R (R Z4449 u32 32) u96 96),Z544,Z544⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5526,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6887,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u128 (R u127 Z3244 127) 128),(R Z7842 u52 52),(R u128 (R u127 Z3244 127) 128),(R u128 (R u127 Z3244 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3531,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z740 71),(R (R Z4966 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),(R (R (R Z5641 u32 32) u96 96) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7145,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨Z298,Z3763,Z298,Z298⟩,⟨Z938,(R (R (R Z5122 u32 32) u84 84) u96 96),Z938,Z938⟩,⟨Z1816,(R Z5858 u124 124),Z1816,Z1816⟩,⟨Z2642,(R Z7413 u28 28),Z2642,Z2642⟩⟩,⟨⟨Z440,Z4076,Z440,Z440⟩,⟨(R u7 Z1137 7),(R Z5305 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1963,Z6779,Z1963,Z1963⟩,⟨(R u57 Z2934 57),(R Z7665 u52 52),(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨(R u108 Z582 108),Z4556,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1368,(R Z5557 u124 124),Z1368,Z1368⟩,⟨(R u121 Z2123 121),Z6911,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3613,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z785,Z5003,Z785,Z785⟩,⟨Z1731,(R (R Z5691 u112 112) u124 124),Z1731,Z1731⟩,⟨(R u127 Z2443 127),Z7195,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 Z322 71),Z3822,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5155 u84 84) u124 124),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u108 Z1852 108),Z6149,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2661,Z7461,Z2661,Z2661⟩⟩,⟨⟨Z479,(R (R Z4203 u32 32) u96 96),Z479,Z479⟩,⟨(R u71 Z1174 71),(R (R Z5437 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1996 7),(R Z6816 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z7712,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z625,(R Z4762 u84 84),Z625,Z625⟩,⟨Z1391,(R (R Z5587 u32 32) u96 96),Z1391,Z1391⟩,⟨Z2200,Z6964,Z2200,Z2200⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3449,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z658,(R (R (R Z4836 u32 32) u96 96) u124 124),Z658,Z658⟩,⟨(R Z1499 u125 125),(R (R Z5609 u32 32) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2232,Z7042,Z2232,Z2232⟩⟩,⟨⟨Z189,Z3671,Z189,Z189⟩,⟨(R u65 Z853 65),(R Z5062 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1759,(R Z5759 u124 124),Z1759,Z1759⟩,⟨(R u121 Z2544 121),Z7260,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3863,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1074,(R Z5220 u124 124),Z1074,Z1074⟩,⟨Z1895,Z6726,Z1895,Z1895⟩,⟨Z2758,Z7547,Z2758,Z2758⟩⟩,⟨⟨Z522,(R (R Z4431 u32 32) u96 96),Z522,Z522⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5509 u32 32) u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2047,Z6864,Z2047,Z2047⟩,⟨(R u121 Z3060 121),(R Z7789 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z710 7),(R (R (R Z4908 u32 32) u84 84) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,(R (R Z5627 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2313,(R Z7080 u52 52),Z2313,Z2313⟩⟩,⟨⟨Z270,Z3735,Z270,Z270⟩,⟨Z909,(R Z5109 u84 84),Z909,Z909⟩,⟨Z1790,(R Z5818 u112 112),Z1790,Z1790⟩,⟨(R (R Z2608 u118 118) u122 122),Z7300,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u1 Z401 1),(R Z3947 u112 112),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1103,Z5254,Z1103,Z1103⟩,⟨Z1924,Z6749,Z1924,Z1924⟩,⟨(R Z2851 u63 63),Z7613,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z548,(R (R Z4454 u32 32) u96 96),Z548,Z548⟩,⟨Z1352,Z5534,Z1352,Z1352⟩,⟨(R u57 Z2086 57),(R Z6891 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3550,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z748 71),(R Z4977 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2402,Z7152,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z306 7),Z3780,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z956,(R Z5129 u84 84),Z956,Z956⟩,⟨Z1822,Z5957,Z1822,Z1822⟩,⟨Z2646,Z7427,Z2646,Z2646⟩⟩,⟨⟨(R Z461 u26 26),(R Z4136 u84 84),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u7 Z1145 7),Z5420,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6785,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z2939 57),(R Z7685 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4616 u124 124),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1373,(R Z5563 u120 120),Z1373,Z1373⟩,⟨Z2131,Z6920,Z2131,Z2131⟩,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3633,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z807 u96 96) u112 112),(R Z5019 u124 124),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1739,Z5711,Z1739,Z1739⟩,⟨Z2463,Z7201,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z327 71),Z3827,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1032,(R Z5168 u84 84),Z1032,Z1032⟩,⟨Z1856,(R Z6343 u52 52),Z1856,Z1856⟩,⟨Z2665,(R Z7472 u52 52),Z2665,Z2665⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4318 u32 32) u96 96),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1189,(R (R (R Z5441 u32 32) u96 96) u124 124),Z1189,Z1189⟩,⟨(R u71 Z2012 71),Z6831,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7736 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z631,(R (R Z4800 u32 32) u96 96),Z631,Z631⟩,⟨Z1447,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1447,Z1447⟩,⟨Z2207,Z6976,Z2207,Z2207⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3469,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z675 u46 46),Z4870,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1521 u26 26) u32 32),(R (R Z5613 u32 32) u96 96),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2241,Z7050,Z2241,Z2241⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3689,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z864,(R (R Z5071 u84 84) u124 124),Z864,Z864⟩,⟨Z1763,(R Z5770 u112 112),Z1763,Z1763⟩,⟨(R u121 Z2551 121),(R Z7270 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3874,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1078,(R Z5233 u124 124),Z1078,Z1078⟩,⟨Z1902,Z6733,Z1902,Z1902⟩,⟨(R (R Z2767 u118 118) u125 125),Z7585,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z529,(R (R Z4436 u32 32) u96 96),Z529,Z529⟩,⟨(R u121 Z1277 121),(R (R Z5513 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2053,Z6875,Z2053,Z2053⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z7806 u52 52),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3515,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z719 7),(R Z4934 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2320 u46 46),Z7102,(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨Z289,Z3750,Z289,Z289⟩,⟨Z919,(R (R Z5113 u84 84) u124 124),Z919,Z919⟩,⟨Z1796,(R Z5833 u124 124),Z1796,Z1796⟩,⟨Z2613,Z7346,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z421 65),Z4014,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1123 u94 94),(R Z5270 u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1937,Z6756,Z1937,Z1937⟩,⟨(R u127 Z2866 127),Z7624,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z574,(R (R (R Z4461 u32 32) u96 96) u124 124),Z574,Z574⟩,⟨Z1359,(R Z5540 u124 124),Z1359,Z1359⟩,⟨(R u57 Z2095 57),Z6895,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3593,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z758,(R (R Z4982 u32 32) u96 96),Z758,Z758⟩,⟨Z1717,Z5657,Z1717,Z1717⟩,⟨Z2423,(R Z7165 u52 52),Z2423,Z2423⟩⟩,⟨⟨(R u7 Z314 7),Z3787,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z966 u84 84),(R Z5134 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6023 u52 52),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2651,Z7439,Z2651,Z2651⟩⟩,⟨⟨(R Z466 u26 26),(R Z4143 u84 84),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u71 Z1158 71),Z5425,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1981 7),(R Z6791 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2943 57),(R Z7690 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u108 Z591 108),(R (R Z4666 u112 112) u124 124),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1378,(R (R Z5570 u112 112) u124 124),Z1378,Z1378⟩,⟨(R Z2161 u46 46),Z6925,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3372⟩⟩,⟨⟨⟨Z156,Z3645,Z156,Z156⟩,⟨Z811,(R Z5034 u124 124),Z811,Z811⟩,⟨Z1744,Z5726,Z1744,Z1744⟩,⟨Z2507,Z7222,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z331 71),Z3831,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1049,(R (R Z5173 u84 84) u112 112),Z1049,Z1049⟩,⟨Z1860,Z6513,Z1860,Z1860⟩,⟨(R (R Z2715 u84 84) u120 120),Z7494,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z493,Z4392,Z493,Z493⟩,⟨(R Z1206 u32 32),Z5468,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u71 Z2019 71),(R Z6840 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,(R Z7743 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z641,Z4820,Z641,Z641⟩,⟨Z1461,(R (R (R Z5595 u32 32) u96 96) u120 120),Z1461,Z1461⟩,⟨(R u108 Z2216 108),Z6987,(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z683,(R Z4883 u112 112),Z683,Z683⟩,⟨(R Z1579 u63 63),(R (R (R Z5618 u32 32) u96 96) u112 112),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u108 Z2283 108),Z7060,(R u108 Z2283 108),(R u108 Z2283 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3708,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z885 u26 26),(R (R Z5099 u84 84) u120 120),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1768,(R Z5784 u124 124),Z1768,Z1768⟩,⟨(R (R Z2582 u52 52) u54 54),Z7284,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z368 71),Z3878,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1087,(R (R Z5238 u32 32) u96 96),Z1087,Z1087⟩,⟨Z1909,Z6739,Z1909,Z1909⟩,⟨Z2825,(R Z7594 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z538,(R (R Z4445 u32 32) u96 96),Z538,Z538⟩,⟨(R u90 Z1317 90),(R (R Z5517 u32 32) u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2069,(R Z6883 u52 52),Z2069,Z2069⟩,⟨(R u62 Z3183 62),(R Z7825 u52 52),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3522,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z725 7),Z4956,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),(R (R (R (R Z5636 u32 32) u96 96) u112 112) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2336,(R Z7126 u52 52),Z2336,Z2336⟩⟩,⟨⟨Z293,Z3758,Z293,Z293⟩,⟨Z926,(R (R (R Z5118 u32 32) u84 84) u96 96),Z926,Z926⟩,⟨Z1808,(R (R Z5845 u112 112) u124 124),Z1808,Z1808⟩,⟨(R Z2634 u52 52),Z7377,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4069 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5294 u112 112),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6762 u52 52),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2888,Z7636,Z2888,Z2888⟩⟩,⟨⟨Z578,Z4472,Z578,Z578⟩,⟨(R Z1363 u28 28),Z5547,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2115 121),Z6900,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3321⟩⟩,⟨⟨⟨Z87,Z3606,Z87,Z87⟩,⟨Z776,(R (R Z4986 u32 32) u96 96),Z776,Z776⟩,⟨Z1724,Z5674,Z1724,Z1724⟩,⟨Z2438,(R Z7186 u52 52),Z2438,Z2438⟩⟩,⟨⟨(R u71 Z318 71),Z3805,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z971,(R (R Z5145 u84 84) u120 120),Z971,Z971⟩,⟨Z1848,Z6043,Z1848,Z1848⟩,⟨Z2657,(R Z7448 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u90 Z472 90),(R Z4176 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u71 Z1167 71),(R (R Z5433 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1990 7),(R Z6808 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),Z7698,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z609,(R (R Z4738 u32 32) u96 96),Z609,Z609⟩,⟨Z1385,Z5577,Z1385,Z1385⟩,⟨Z2171,Z6941,Z2171,Z2171⟩,Z3378⟩⟩,⟨⟨⟨Z161,Z3653,Z161,Z161⟩,⟨(R u1 Z825 1),(R Z5044 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1751,(R Z5730 u124 124),Z1751,Z1751⟩,⟨(R u57 Z2518 57),Z7243,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z335 7),Z3839,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1056,(R (R Z5181 u84 84) u124 124),Z1056,Z1056⟩,⟨(R u108 Z1864 108),(R Z6623 u52 52),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2719,(R Z7512 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z503,(R (R Z4423 u32 32) u96 96),Z503,Z503⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5479 u124 124),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2024,(R Z6845 u28 28),Z2024,Z2024⟩,⟨(R u57 Z3032 57),(R Z7754 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z649,(R (R Z4826 u32 32) u96 96),Z649,Z649⟩,⟨Z1484,(R (R Z5600 u32 32) u96 96),Z1484,Z1484⟩,⟨(R u108 Z2221 108),Z7002,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3445,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z654,(R (R Z4832 u32 32) u96 96),Z654,Z654⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5605 u32 32) u96 96) u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2226,Z7028,Z2226,Z2226⟩⟩,⟨⟨Z182,Z3665,Z182,Z182⟩,⟨(R u65 Z847 65),(R Z5059 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1756,(R (R Z5750 u120 120) u124 124),Z1756,Z1756⟩,⟨(R u121 Z2538 121),(R Z7254 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3860,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1070,(R (R Z5209 u32 32) u96 96),Z1070,Z1070⟩,⟨Z1888,(R Z6721 u28 28),Z1888,Z1888⟩,⟨(R Z2741 u54 54),(R Z7526 u28 28),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z518,(R (R Z4428 u32 32) u96 96),Z518,Z518⟩,⟨(R u57 Z1251 57),(R Z5500 u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2041,Z6857,Z2041,Z2041⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z7766 u28 28) u52 52),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3501,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R Z4901 u120 120) u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u127 Z1597 127),(R (R (R Z5623 u32 32) u96 96) u124 124),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R (R u108 Z2294 108) u112 112) u124 124),Z7074,(R (R (R u108 Z2294 108) u112 112) u124 124),(R (R (R u108 Z2294 108) u112 112) u124 124)⟩⟩,⟨⟨Z267,Z3718,Z267,Z267⟩,⟨(R u90 Z899 90),(R Z5105 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1787,(R Z5809 u124 124),Z1787,Z1787⟩,⟨Z2596,(R Z7297 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3923 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1100 u54 54),(R (R Z5243 u32 32) u96 96),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1921,Z6745,Z1921,Z1921⟩,⟨Z2848,Z7607,Z2848,Z2848⟩⟩,⟨⟨Z545,(R (R Z4450 u32 32) u96 96),Z545,Z545⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5528,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R (R Z2081 u112 112) u120 120),Z6888,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u128 (R u127 Z3245 127) 128),(R Z7846 u52 52),(R u128 (R u127 Z3245 127) 128),(R u128 (R u127 Z3245 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3534,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z742 71),Z4968,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R (R Z5643 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7146,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z3775,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z940,(R (R (R Z5123 u32 32) u84 84) u96 96),Z940,Z940⟩,⟨Z1817,(R (R Z5860 u120 120) u124 124),Z1817,Z1817⟩,⟨Z2643,Z7416,Z2643,Z2643⟩⟩,⟨⟨Z447,Z4099,Z447,Z447⟩,⟨(R u7 Z1139 7),(R Z5308 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6780,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z2935 57),Z7667,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z583,(R Z4562 u112 112),Z583,Z583⟩,⟨Z1369,(R Z5559 u112 112),Z1369,Z1369⟩,⟨(R u121 Z2125 121),Z6912,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3620,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z795,Z5006,Z795,Z795⟩,⟨Z1732,(R Z5695 u120 120),Z1732,Z1732⟩,⟨(R u127 Z2444 127),Z7197,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u71 Z324 71),Z3823,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5162 u84 84) u120 120),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u108 Z1853 108),Z6151,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2662,Z7463,Z2662,Z2662⟩⟩,⟨⟨(R u90 Z480 90),(R (R Z4204 u32 32) u96 96),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u71 Z1175 71),(R (R Z5438 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1997 7),Z6824,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z7713,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z626,(R (R Z4766 u84 84) u124 124),Z626,Z626⟩,⟨Z1393,(R (R Z5588 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2202,Z6966,Z2202,Z2202⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3452,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z663,Z4855,Z663,Z663⟩,⟨(R u62 Z1509 62),(R (R (R Z5610 u32 32) u96 96) u112 112),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2233,(R Z7043 u28 28),Z2233,Z2233⟩⟩,⟨⟨(R Z190 u84 84),Z3672,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u65 Z854 65),(R Z5063 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1760,Z5764,Z1760,Z1760⟩,⟨(R u121 Z2547 121),Z7265,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3866,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1075,(R (R Z5222 u32 32) u96 96),Z1075,Z1075⟩,⟨Z1897,(R Z6729 u52 52),Z1897,Z1897⟩,⟨Z2761,(R Z7578 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z523,(R (R Z4432 u32 32) u96 96),Z523,Z523⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5510 u32 32) u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2049,(R Z6867 u52 52),Z2049,Z2049⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7798,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3508,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z713 7),(R Z4915 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),(R (R Z5628 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2316 u46 46),Z7088,(R Z2316 u46 46),(R Z2316 u46 46)⟩⟩,⟨⟨Z286,Z3737,Z286,Z286⟩,⟨(R u90 Z910 90),(R Z5110 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1791,(R (R Z5821 u112 112) u124 124),Z1791,Z1791⟩,⟨(R Z2610 u122 122),(R Z7305 u52 52),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u1 Z402 1),(R Z3978 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1105,(R Z5256 u124 124),Z1105,Z1105⟩,⟨Z1925,Z6751,Z1925,Z1925⟩,⟨(R u127 Z2862 127),(R Z7616 u52 52),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z551,(R (R Z4455 u32 32) u96 96),Z551,Z551⟩,⟨Z1353,(R Z5535 u112 112),Z1353,Z1353⟩,⟨(R u57 Z2089 57),Z6892,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z749 71),(R (R Z4979 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,(R (R (R Z5648 u32 32) u96 96) u124 124),Z1706,Z1706⟩,⟨Z2403,Z7153,Z2403,Z2403⟩⟩,⟨⟨(R u7 Z308 7),Z3782,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z958,(R Z5130 u84 84),Z958,Z958⟩,⟨Z1825,Z5959,Z1825,Z1825⟩,⟨Z2647,(R Z7432 u52 52),Z2647,Z2647⟩⟩,⟨⟨Z462,(R (R (R Z4137 u32 32) u84 84) u96 96),Z462,Z462⟩,⟨(R u7 Z1146 7),Z5421,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6786,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z2940 57),(R Z7687 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4650 u112 112),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1375,(R Z5564 u124 124),Z1375,Z1375⟩,⟨Z2136,(R Z6922 u28 28),Z2136,Z2136⟩,Z3355⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3635,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z808 u96 96) u112 112),Z5023,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1740,Z5713,Z1740,Z1740⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7210,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z3828,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1044,(R (R Z5169 u84 84) u120 120),Z1044,Z1044⟩,⟨Z1857,Z6405,Z1857,Z1857⟩,⟨Z2695,Z7474,Z2695,Z2695⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4370 u32 32) u96 96),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1195,(R Z5447 u112 112),Z1195,Z1195⟩,⟨(R u71 Z2013 71),Z6834,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7738 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z632,(R (R Z4813 u32 32) u96 96),Z632,Z632⟩,⟨Z1450,(R (R Z5592 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2209,(R Z6980 u52 52),Z2209,Z2209⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3470,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z678 u46 46),Z4877,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1553,(R (R (R Z5614 u32 32) u96 96) u120 120),Z1553,Z1553⟩,⟨(R u108 Z2270 108),(R Z7051 u52 52),(R u108 Z2270 108),(R u108 Z2270 108)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3691,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z868,(R Z5088 u84 84),Z868,Z868⟩,⟨Z1764,(R (R Z5772 u112 112) u124 124),Z1764,Z1764⟩,⟨Z2556,Z7273,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z365 71),Z3875,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1079,(R (R Z5235 u32 32) u96 96),Z1079,Z1079⟩,⟨Z1903,Z6735,Z1903,Z1903⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7586 u52 52),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z531,(R (R Z4438 u32 32) u96 96),Z531,Z531⟩,⟨(R u121 Z1279 121),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2054,(R Z6876 u52 52),Z2054,Z2054⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7810 u52 52),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨Z35,Z3517,Z35,Z35⟩,⟨(R u7 Z720 7),(R Z4935 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1674 1),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2321,(R Z7105 u52 52),Z2321,Z2321⟩⟩,⟨⟨Z290,Z3754,Z290,Z290⟩,⟨Z921,(R (R (R Z5115 u32 32) u84 84) u96 96),Z921,Z921⟩,⟨Z1797,(R (R Z5835 u120 120) u124 124),Z1797,Z1797⟩,⟨Z2629,(R Z7357 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u65 Z422 65),(R Z4022 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5275 u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6757,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 Z2868 127),(R Z7625 u52 52),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z575,(R (R (R Z4462 u32 32) u96 96) u124 124),Z575,Z575⟩,⟨Z1360,Z5543,Z1360,Z1360⟩,⟨(R u57 Z2097 57),Z6896,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z762,(R (R Z4983 u32 32) u96 96),Z762,Z762⟩,⟨Z1718,(R Z5661 u124 124),Z1718,Z1718⟩,⟨(R Z2425 u63 63),Z7173,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u7 Z315 7),Z3789,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z967 u84 84),(R (R Z5136 u84 84) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1845,Z6029,Z1845,Z1845⟩,⟨Z2652,(R Z7442 u52 52),Z2652,Z2652⟩⟩,⟨⟨Z467,(R Z4154 u84 84),Z467,Z467⟩,⟨(R u71 Z1161 71),(R Z5429 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1984 7),(R Z6796 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2944 57),(R Z7692 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u108 Z592 108),(R Z4685 u124 124),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1379,Z5573,Z1379,Z1379⟩,⟨(R (R Z2162 u44 44) u46 46),Z6933,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3373⟩⟩,⟨⟨⟨Z157,Z3647,Z157,Z157⟩,⟨(R u1 Z814 1),(R Z5036 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,Z5727,Z1746,Z1746⟩,⟨(R u57 Z2509 57),(R Z7225 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z332 71),Z3833,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1051,(R (R (R Z5175 u84 84) u112 112) u120 120),Z1051,Z1051⟩,⟨(R u108 Z1861 108),(R Z6527 u52 52),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R Z2716 u84 84) u124 124),Z7496,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨Z496,Z4408,Z496,Z496⟩,⟨(R Z1207 u32 32),(R Z5471 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u71 Z2021 71),(R Z6841 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3020 57),(R (R Z7746 u28 28) u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z644,Z4821,Z644,Z644⟩,⟨Z1464,(R (R (R Z5596 u32 32) u96 96) u124 124),Z1464,Z1464⟩,⟨(R u108 Z2217 108),(R Z6990 u52 52),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z699 u94 94),Z4890,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1591,(R (R Z5619 u32 32) u96 96),Z1591,Z1591⟩,⟨(R (R (R u108 Z2289 108) u112 112) u124 124),Z7061,(R (R (R u108 Z2289 108) u112 112) u124 124),(R (R (R u108 Z2289 108) u112 112) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3710,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z887,(R (R Z5100 u84 84) u124 124),Z887,Z887⟩,⟨Z1770,(R (R Z5786 u120 120) u124 124),Z1770,Z1770⟩,⟨(R Z2585 u54 54),(R Z7285 u52 52),(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u71 Z369 71),Z3879,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1088,(R (R Z5239 u32 32) u96 96),Z1088,Z1088⟩,⟨Z1911,Z6740,Z1911,Z1911⟩,⟨Z2826,(R (R Z7595 u28 28) u52 52),Z2826,Z2826⟩⟩,⟨⟨Z540,(R (R Z4446 u32 32) u96 96),Z540,Z540⟩,⟨(R u90 Z1322 90),(R (R (R Z5518 u32 32) u96 96) u120 120),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2077 u112 112) u120 120),Z6884,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R Z7830 u52 52),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3524,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z733 71),Z4958,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),(R (R Z5638 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2339,(R Z7130 u28 28),Z2339,Z2339⟩⟩,⟨⟨Z294,Z3759,Z294,Z294⟩,⟨Z928,(R (R (R Z5119 u32 32) u84 84) u96 96),Z928,Z928⟩,⟨Z1813,(R (R Z5848 u112 112) u124 124),Z1813,Z1813⟩,⟨(R Z2635 u52 52),Z7378,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4070 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1129,(R (R Z5296 u112 112) u124 124),Z1129,Z1129⟩,⟨Z1951,Z6763,Z1951,Z1951⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7641 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u108 Z579 108),Z4484,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R Z1364 u28 28),(R Z5548 u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2117 121),Z6901,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3323⟩⟩,⟨⟨⟨Z88,Z3609,Z88,Z88⟩,⟨(R Z779 u32 32),(R (R Z4987 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1726,Z5681,Z1726,Z1726⟩,⟨(R u127 Z2439 127),Z7191,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 Z319 71),Z3806,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z973,(R (R Z5146 u84 84) u124 124),Z973,Z973⟩,⟨(R u108 Z1849 108),Z6073,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2658,(R Z7450 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z473,(R (R Z4182 u84 84) u124 124),Z473,Z473⟩,⟨(R u71 Z1169 71),(R (R Z5434 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1992 7),Z6810,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2948 57),(R Z7703 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z615,Z4745,Z615,Z615⟩,⟨Z1387,(R Z5579 u124 124),Z1387,Z1387⟩,⟨(R u108 Z2177 108),Z6954,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3382⟩⟩,⟨⟨⟨Z162,Z3656,Z162,Z162⟩,⟨(R u1 Z827 1),(R Z5045 u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1752,(R Z5733 u112 112),Z1752,Z1752⟩,⟨(R u57 Z2521 57),(R Z7246 u52 52),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z336 7),Z3840,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1058,(R (R Z5184 u84 84) u120 120),Z1058,Z1058⟩,⟨Z1867,(R Z6683 u52 52),Z1867,Z1867⟩,⟨Z2731,Z7515,Z2731,Z2731⟩⟩,⟨⟨Z506,(R (R Z4424 u32 32) u96 96),Z506,Z506⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5486 u124 124),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2030,(R (R Z6846 u28 28) u52 52),Z2030,Z2030⟩,⟨(R u57 Z3033 57),(R (R Z7757 u28 28) u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z650,(R (R Z4827 u32 32) u96 96),Z650,Z650⟩,⟨Z1485,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1485,Z1485⟩,⟨(R u108 Z2222 108),Z7004,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3446,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z655,(R (R Z4834 u32 32) u96 96),Z655,Z655⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5606 u32 32) u96 96) u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2228,(R Z7029 u52 52),Z2228,Z2228⟩⟩,⟨⟨Z185,Z3666,Z185,Z185⟩,⟨(R u65 Z849 65),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1757,(R Z5754 u112 112),Z1757,Z1757⟩,⟨(R u121 Z2541 121),(R (R Z7255 u28 28) u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3861,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1072,Z5214,Z1072,Z1072⟩,⟨Z1893,Z6723,Z1893,Z1893⟩,⟨(R Z2744 u54 54),(R (R Z7529 u28 28) u52 52),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z519,(R (R Z4429 u32 32) u96 96),Z519,Z519⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5501 u124 124),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2042,Z6858,Z2042,Z2042⟩,⟨(R u121 Z3058 121),Z7776,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3503,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z705,(R Z4904 u84 84),Z705,Z705⟩,⟨(R u127 Z1598 127),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2295,Z7075,Z2295,Z2295⟩⟩,⟨⟨Z268,Z3719,Z268,Z268⟩,⟨(R u90 Z907 90),(R Z5106 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1788,(R (R Z5814 u120 120) u124 124),Z1788,Z1788⟩,⟨Z2602,Z7298,Z2602,Z2602⟩⟩,⟨⟨(R u1 Z392 1),Z3931,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1101 u54 54),(R (R (R Z5244 u32 32) u96 96) u120 120),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z1922,(R Z6746 u52 52),Z1922,Z1922⟩,⟨(R Z2849 u63 63),(R Z7610 u52 52),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z546,(R (R Z4451 u32 32) u96 96),Z546,Z546⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5529 u120 120),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6889,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u128 (R u127 Z3246 127) 128),(R Z7848 u52 52),(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3545,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z745 71),Z4975,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),(R (R (R Z5644 u32 32) u96 96) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2347 u125 125),Z7147,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z3776,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z942,(R (R (R (R Z5124 u32 32) u84 84) u96 96) u120 120),Z942,Z942⟩,⟨Z1818,(R Z5864 u124 124),Z1818,Z1818⟩,⟨Z2644,Z7418,Z2644,Z2644⟩⟩,⟨⟨Z453,(R Z4124 u84 84),Z453,Z453⟩,⟨(R u7 Z1141 7),(R (R Z5310 u120 120) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1972 u110 110),Z6782,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2936 57),Z7668,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u108 Z585 108),(R Z4584 u124 124),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1370,Z5560,Z1370,Z1370⟩,⟨(R u121 Z2126 121),(R Z6915 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3627,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z805 u96 96),Z5007,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1734,(R Z5696 u124 124),Z1734,Z1734⟩,⟨(R u127 Z2446 127),Z7199,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u71 Z325 71),Z3824,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5163 u84 84) u124 124),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1854,Z6331,Z1854,Z1854⟩,⟨Z2663,(R Z7466 u52 52),Z2663,Z2663⟩⟩,⟨⟨Z481,Z4208,Z481,Z481⟩,⟨Z1177,(R (R Z5439 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u71 Z2007 71),(R Z6827 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),Z7718,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z628,(R (R Z4771 u32 32) u96 96),Z628,Z628⟩,⟨(R u90 Z1423 90),(R (R Z5589 u32 32) u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2204,(R Z6969 u52 52),Z2204,Z2204⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3454,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z664,(R Z4857 u124 124),Z664,Z664⟩,⟨(R u62 Z1510 62),(R (R Z5611 u32 32) u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2234,Z7046,Z2234,Z2234⟩⟩,⟨⟨(R Z191 u84 84),Z3675,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u65 Z856 65),(R Z5067 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1761,(R Z5766 u124 124),Z1761,Z1761⟩,⟨(R u121 Z2548 121),Z7266,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3868,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1076,Z5231,Z1076,Z1076⟩,⟨Z1899,Z6731,Z1899,Z1899⟩,⟨Z2764,Z7581,Z2764,Z2764⟩⟩,⟨⟨Z525,(R (R Z4434 u32 32) u96 96),Z525,Z525⟩,⟨(R u121 Z1274 121),(R (R Z5511 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2050,Z6869,Z2050,Z2050⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7800,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3509,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z714 7),(R (R Z4919 u84 84) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),(R (R (R Z5629 u32 32) u96 96) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2318 u46 46),Z7090,(R Z2318 u46 46),(R Z2318 u46 46)⟩⟩,⟨⟨Z287,Z3738,Z287,Z287⟩,⟨(R Z913 u84 84),(R Z5111 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1793,(R Z5826 u124 124),Z1793,Z1793⟩,⟨(R (R Z2611 u118 118) u122 122),Z7325,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3998 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1108,Z5264,Z1108,Z1108⟩,⟨Z1928,Z6753,Z1928,Z1928⟩,⟨Z2864,Z7618,Z2864,Z2864⟩⟩,⟨⟨Z557,(R (R Z4456 u32 32) u96 96),Z557,Z557⟩,⟨Z1355,Z5538,Z1355,Z1355⟩,⟨(R u57 Z2091 57),Z6893,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3574,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z751 71),(R (R Z4980 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,(R (R (R (R Z5650 u32 32) u96 96) u120 120) u124 124),Z1712,Z1712⟩,⟨Z2406,(R Z7156 u52 52),Z2406,Z2406⟩⟩,⟨⟨(R u7 Z309 7),Z3783,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z961,(R (R Z5131 u84 84) u112 112),Z961,Z961⟩,⟨Z1831,(R Z5989 u28 28),Z1831,Z1831⟩,⟨Z2648,(R Z7434 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R Z464 u26 26),(R (R (R Z4138 u32 32) u84 84) u96 96),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u7 Z1148 7),Z5423,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6788,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z2941 57),(R Z7688 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z589,(R Z4654 u112 112),Z589,Z589⟩,⟨Z1376,(R Z5566 u112 112),Z1376,Z1376⟩,⟨(R (R Z2157 u44 44) u46 46),Z6923,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3357⟩⟩,⟨⟨⟨Z141,Z3642,Z141,Z141⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5027 u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1741,(R Z5715 u124 124),Z1741,Z1741⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7217 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z3829,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1046,(R (R Z5170 u84 84) u124 124),Z1046,Z1046⟩,⟨(R u108 Z1858 108),(R Z6443 u52 52),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7481 u52 52),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4372 u32 32) u96 96),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1203 u32 32),Z5459,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u71 Z2016 71),(R Z6837 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7739 u28 28) u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z635,Z4815,Z635,Z635⟩,⟨Z1455,(R (R Z5593 u32 32) u96 96),Z1455,Z1455⟩,⟨(R Z2210 u44 44),(R Z6982 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3471,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z679,Z4879,Z679,Z679⟩,⟨(R Z1574 u32 32),(R (R (R Z5615 u32 32) u96 96) u124 124),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u108 Z2272 108),Z7055,(R u108 Z2272 108),(R u108 Z2272 108)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3696,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z877,(R (R (R Z5089 u32 32) u84 84) u96 96),Z877,Z877⟩,⟨Z1765,(R Z5777 u124 124),Z1765,Z1765⟩,⟨Z2560,(R Z7276 u52 52),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z366 71),Z3876,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1081,(R (R Z5236 u32 32) u96 96),Z1081,Z1081⟩,⟨Z1905,Z6737,Z1905,Z1905⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7590 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z532,(R (R Z4440 u32 32) u96 96),Z532,Z532⟩,⟨(R u121 Z1280 121),(R (R Z5515 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2055,Z6877,Z2055,Z2055⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7817 u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3519,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z722 7),(R (R Z4953 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1675 1),(R (R (R Z5634 u32 32) u96 96) u112 112),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2332,Z7121,Z2332,Z2332⟩⟩,⟨⟨Z291,Z3756,Z291,Z291⟩,⟨Z922,(R (R (R Z5116 u32 32) u84 84) u96 96),Z922,Z922⟩,⟨Z1799,(R (R Z5841 u112 112) u124 124),Z1799,Z1799⟩,⟨Z2632,(R (R Z7360 u28 28) u52 52),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z424 65),(R Z4042 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5288,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6759,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u127 Z2869 127),(R Z7632 u52 52),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u108 Z576 108),(R (R (R Z4463 u32 32) u96 96) u124 124),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1361,Z5545,Z1361,Z1361⟩,⟨(R u57 Z2099 57),Z6898,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3596,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z771,(R (R (R Z4984 u32 32) u96 96) u112 112),Z771,Z771⟩,⟨Z1720,Z5666,Z1720,Z1720⟩,⟨(R Z2426 u63 63),Z7179,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 Z316 7),Z3801,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z968 u84 84),(R (R Z5141 u84 84) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u108 Z1846 108),Z6031,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2655,(R Z7445 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u90 Z469 90),(R (R Z4162 u84 84) u112 112),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u71 Z1163 71),(R (R Z5431 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1986 7),Z6801,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),(R Z7694 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z593,(R Z4687 u124 124),Z593,Z593⟩,⟨Z1381,(R Z5574 u120 120),Z1381,Z1381⟩,⟨(R u108 Z2164 108),Z6938,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3375⟩⟩,⟨⟨⟨Z158,Z3649,Z158,Z158⟩,⟨(R u1 Z817 1),(R (R Z5040 u112 112) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1749,Z5728,Z1749,Z1749⟩,⟨(R u57 Z2512 57),(R Z7238 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z333 71),Z3835,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1053,(R (R (R Z5176 u84 84) u112 112) u124 124),Z1053,Z1053⟩,⟨(R u108 Z1862 108),(R (R Z6561 u28 28) u52 52),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),(R Z7499 u52 52),(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z499,(R (R Z4421 u32 32) u96 96),Z499,Z499⟩,⟨(R (R Z1229 u84 84) u96 96),Z5473,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u71 Z2022 71),(R Z6842 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3021 57),(R Z7749 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z646,Z4822,Z646,Z646⟩,⟨Z1470,(R (R Z5598 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u108 Z2219 108),(R Z6996 u28 28),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z701 u94 94) u110 110),(R Z4892 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u127 Z1592 127),(R (R Z5620 u32 32) u96 96),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R (R u108 Z2291 108) u112 112) u124 124),Z7069,(R (R (R u108 Z2291 108) u112 112) u124 124),(R (R (R u108 Z2291 108) u112 112) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3712,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z888 u26 26),(R (R (R Z5102 u32 32) u84 84) u96 96),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1771,(R Z5794 u124 124),Z1771,Z1771⟩,⟨(R (R Z2586 u52 52) u54 54),Z7286,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z370 71),Z3881,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1090,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1090,Z1090⟩,⟨Z1914,Z6741,Z1914,Z1914⟩,⟨Z2828,Z7598,Z2828,Z2828⟩⟩,⟨⟨Z541,(R (R Z4447 u32 32) u96 96),Z541,Z541⟩,⟨(R u90 Z1328 90),(R (R (R Z5519 u32 32) u96 96) u124 124),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2078 u112 112),Z6885,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u128 (R u127 Z3242 127) 128),(R Z7832 u52 52),(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3527,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z736 71),Z4960,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),(R (R Z5639 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7132 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨Z295,Z3760,Z295,Z295⟩,⟨Z932,(R (R (R (R Z5120 u32 32) u84 84) u96 96) u112 112),Z932,Z932⟩,⟨Z1814,(R (R (R Z5850 u112 112) u120 120) u124 124),Z1814,Z1814⟩,⟨(R Z2637 u52 52),Z7404,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4071 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1132 7),(R Z5301 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1954,Z6764,Z1954,Z1954⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7647 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z580,Z4500,Z580,Z580⟩,⟨(R Z1365 u28 28),(R Z5549 u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2119 121),Z6909,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3326⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3610,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z782 u32 32),(R (R (R Z4988 u32 32) u96 96) u120 120),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1729,(R Z5684 u120 120),Z1729,Z1729⟩,⟨Z2440,(R Z7192 u28 28),Z2440,Z2440⟩⟩,⟨⟨(R u71 Z320 71),Z3818,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z976,(R (R Z5150 u84 84) u112 112),Z976,Z976⟩,⟨Z1850,Z6075,Z1850,Z1850⟩,⟨Z2659,(R (R Z7451 u28 28) u52 52),Z2659,Z2659⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4201 u32 32) u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u71 Z1171 71),(R (R Z5435 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1993 7),Z6811,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z7707,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z620,(R (R (R Z4755 u32 32) u84 84) u96 96),Z620,Z620⟩,⟨Z1389,(R Z5582 u124 124),Z1389,Z1389⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6957 u52 52),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3384⟩⟩,⟨⟨⟨Z163,Z3658,Z163,Z163⟩,⟨(R u65 Z840 65),(R Z5049 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1753,(R (R Z5736 u112 112) u124 124),Z1753,Z1753⟩,⟨(R u57 Z2522 57),(R Z7249 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z337 7),Z3854,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1062,(R (R Z5185 u84 84) u124 124),Z1062,Z1062⟩,⟨Z1871,Z6713,Z1871,Z1871⟩,⟨Z2735,Z7517,Z2735,Z2735⟩⟩,⟨⟨Z512,(R (R Z4425 u32 32) u96 96),Z512,Z512⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z5492 u112 112) u124 124),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2035,(R Z6847 u28 28),Z2035,Z2035⟩,⟨(R u57 Z3034 57),(R Z7760 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z651,(R (R Z4828 u32 32) u96 96),Z651,Z651⟩,⟨Z1487,(R (R Z5602 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u108 Z2223 108),Z7011,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3437⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43136 ok43136)
