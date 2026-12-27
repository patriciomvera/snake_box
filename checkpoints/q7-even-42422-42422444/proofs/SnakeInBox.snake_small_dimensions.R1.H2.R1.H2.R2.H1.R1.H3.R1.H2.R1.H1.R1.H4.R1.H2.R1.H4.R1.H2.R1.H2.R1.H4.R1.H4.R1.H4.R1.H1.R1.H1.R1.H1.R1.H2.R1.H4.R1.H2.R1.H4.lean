import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s21841 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053967664244621352) (lf 90117) (lf 90117)) (node (lf 26940786663433) (lf 5903633718300100444168) (lf 26940786663433) (lf 26940786663433)) (lf 53332690034767) (lf 3506553)) (node (node (lf 221195) (lf 1053936879261270060) (lf 221195) (lf 221195)) (node (lf 11437512780695877238806) (lf 7969660049559096819724) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1925227) (lf 4295393291)) (node (node (lf 1253525) (lf 8634058111277509328950) (lf 1253525) (lf 1253525)) (node (lf 15369543813) (lf 7305658338692754096160) (lf 15369543813) (lf 15369543813)) (lf 14093884496544902529086) (lf 128651921014880)) (node (node (lf 2080595991) (lf 1035940071327137868) (lf 2080595991) (lf 2080595991)) (lf 6375989323) (lf 3424567) (lf 8412616101106624823320))) (node (node (node (lf 1204359) (lf 94566456131628) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 6125039683181291503624) (lf 24741897609229) (lf 24741897609229)) (lf 53332287299617) (lf 3539327)) (node (node (lf 385035) (lf 126450682822708) (lf 385035) (lf 385035)) (node (lf 12416630936) (lf 7453340366678639755276) (lf 12416630936) (lf 12416630936)) (lf 7315693645) (lf 100064618807350)) (node (node (lf 13745439023113) (lf 1026930672914726976) (lf 13745439023113) (lf 13745439023113)) (node (lf 44535120453641) (lf 972867685371740196) (lf 44535120453641) (lf 44535120453641)) (lf 3326217) (lf 126453166309478)) (node (node (lf 1318945) (lf 119855223930970) (lf 1318945) (lf 1318945)) (lf 1769668) (lf 3293511) (lf 1026904285978066968))) (node (node (node (lf 4630814725) (lf 1053936877918748716) (lf 4630814725) (lf 4630814725)) (node (lf 7449485359) (lf 882806691161735176) (lf 7449485359) (lf 7449485359)) (lf 15504007331) (lf 1035911486239457304)) (node (node (lf 1695903) (lf 119853210615860) (lf 1695903) (lf 1695903)) (node (lf 35738356211743) (lf 7305793440084505690132) (lf 35738356211743) (lf 35738356211743)) (lf 1007667) (lf 8456241163)) (node (node (lf 119309428007061) (lf 126450683084864) (lf 119309428007061) (lf 119309428007061)) (node (lf 99740291179273090748661770) (lf 104465953177648) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3326231) (lf 1053925882802274328)) (node (node (lf 11476983971) (lf 126452293746784) (lf 11476983971) (lf 11476983971)) (lf 122060287819926) (lf 3277151) (lf 6442876968))) (node (node (node (lf 1237127) (lf 981879283209945132) (lf 1237127) (lf 1237127)) (node (lf 1499315) (lf 999873890375827464) (lf 1499315) (lf 1499315)) (lf 56631493189671) (lf 8456044555)) (node (node (lf 1543675923) (lf 128650914381876) (lf 1543675923) (lf 1543675923)) (node (lf 15235326147) (lf 999900282413105174) (lf 15235326147) (lf 15235326147)) (lf 8523800679) (lf 1026932871938015243)) (node (node (lf 1794203) (lf 1026930672914923592) (lf 1794203) (lf 1794203)) (node (lf 100344827939109294114947140) (lf 972886383511928902) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 3457321) (lf 918817891967991832)) (node (node (lf 125355869642884) (lf 74775045734408) (lf 125355869642884) (lf 125355869642884)) (lf 51133398278219) (lf 3457387) (lf 109957605818408)))) (node (node (node (node (lf 155659) (lf 128650914381864) (lf 155659) (lf 155659)) (node (lf 10994466657705893576714) (lf 7305586267904576503816) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 12913153249393756454942) (lf 3375485)) (node (node (lf 1269899) (lf 981884780365135924) (lf 1269899) (lf 1269899)) (node (lf 105015777091735) (lf 6272586616372495335436) (lf 105015777091735) (lf 105015777091735)) (lf 109412288176133265261609002) (lf 125351036878859)) (node (node (lf 84022336846697872777953286) (lf 1035927976699232310) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 98531217785703672605851654) (lf 972878685319921696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3195139) (lf 9329115232)) (node (node (lf 6375596055) (lf 1026932873280389196) (lf 6375596055) (lf 6375596055)) (lf 7449862223) (lf 3326271) (lf 8043699234030272217112))) (node (node (node (lf 1335435) (lf 819749696624312364) (lf 1335435) (lf 1335435)) (node (lf 11068532857727317475340) (lf 720650714552205320) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 12986944728738332016672) (lf 83571943735320)) (node (node (lf 1187979) (lf 981894675969933364) (lf 1187979) (lf 1187979)) (node (lf 12416630936) (lf 7969669061156398088212) (lf 12416630936) (lf 12416630936)) (lf 69826438324303) (lf 112159246352448)) (node (node (lf 18143619751945) (lf 112156629106752) (lf 18143619751945) (lf 18143619751945)) (node (lf 48933703852041) (lf 909828290939273254) (lf 48933703852041) (lf 48933703852041)) (lf 3211535) (lf 128650914381835)) (node (node (lf 10625612834976808763408) (lf 1026940570264436826) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 14497120404) (lf 3457357) (lf 83571340410904))) (node (node (node (lf 13221568645) (lf 8043681230626878980140) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 999900281473581064) (lf 4228243495) (lf 4228243495)) (lf 1876069) (lf 83571944390680)) (node (node (lf 3288473613) (lf 119854821228596) (lf 3288473613) (lf 3288473613)) (node (lf 105015575691422) (lf 972858889278717972) (lf 105015575691422) (lf 105015575691422)) (lf 111830139851395718072385586) (lf 1026930675263766600)) (node (node (lf 119309428007049) (lf 125352379449408) (lf 119309428007049) (lf 119309428007049)) (node (lf 129207314784459) (lf 972886377069330480) (lf 129207314784459) (lf 129207314784459)) (lf 3244315) (lf 7379472332187444281368)) (node (node (lf 15235113123) (lf 1035953266674679908) (lf 15235113123) (lf 15235113123)) (lf 1777753) (lf 3440993) (lf 8456142888))) (node (node (node (lf 40134926082057) (lf 981879284820557868) (lf 40134926082057) (lf 40134926082057)) (node (lf 1466515) (lf 5682263784414951669772) (lf 1466515) (lf 1466515)) (lf 13208400238163494748198) (lf 918828887084204043)) (node (node (lf 3422740499) (lf 100062001102902) (lf 3422740499) (lf 3422740499)) (node (lf 1017924579749298371) (lf 882787995705966614) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 2023607) (lf 1026940570868416602)) (node (node (lf 10403094669) (lf 1026930674257133640) (lf 10403094669) (lf 10403094669)) (node (lf 112713566560397) (lf 118759604551760) (lf 112713566560397) (lf 112713566560397)) (lf 3375405) (lf 1035911484024455192)) (node (node (lf 56628540203047) (lf 630578719991365640) (lf 56628540203047) (lf 56628540203047)) (lf 104576584825608357357895706) (lf 3285391) (lf 981896874993221672)))) (node (node (node (node (lf 548883) (lf 900814488306352172) (lf 548883) (lf 548883)) (node (lf 11611234467) (lf 675614718278418440) (lf 11611234467) (lf 11611234467)) (lf 122610177917086) (lf 3473789)) (node (node (lf 9887797105876965343236) (lf 1053942375476805684) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 100617327796375) (lf 7010501415318493364236) (lf 100617327796375) (lf 100617327796375)) (lf 15772434634) (lf 128649974415371)) (node (node (lf 100615582834835) (lf 8634103147273783115830) (lf 100615582834835) (lf 100615582834835)) (node (lf 15503794375) (lf 7969885240535582031904) (lf 15503794375) (lf 15503794375)) (lf 3514795) (lf 125353386246244)) (node (node (lf 12819112095) (lf 1035940072937799756) (lf 12819112095) (lf 12819112095)) (lf 53331750412361) (lf 3440961) (lf 8412697165899917639704))) (node (node (node (lf 1597603) (lf 819749698234925100) (lf 1597603) (lf 1597603)) (node (lf 95119165653132) (lf 7305658325498614562824) (lf 95119165653132) (lf 95119165653132)) (lf 7181475939) (lf 819738704125280280)) (node (node (lf 1695889) (lf 109959216431156) (lf 1695889) (lf 1695889)) (node (lf 12013887643) (lf 7305631310497920057364) (lf 12013887643) (lf 12013887643)) (lf 974965) (lf 125353386082368)) (node (node (lf 101715631349911) (lf 112158239719488) (lf 101715631349911) (lf 101715631349911)) (node (lf 119310502125705) (lf 101166210727974) (lf 119310502125705) (lf 119310502125705)) (lf 3326223) (lf 774702701744554008)) (node (node (lf 1335331) (lf 1053962167626055770) (lf 1335331) (lf 1335331)) (lf 16577667271) (lf 3244369) (lf 94564442800168))) (node (node (node (lf 13221666949) (lf 8633977040986658373676) (lf 13221666949) (lf 13221666949)) (node (lf 12819226795) (lf 882780299124572168) (lf 12819226795) (lf 12819226795)) (lf 13134604257418382426148) (lf 100059182333963)) (node (node (lf 3288604689) (lf 128649974775860) (lf 3288604689) (lf 3288604689)) (node (lf 175926222913568) (lf 828750302432985110) (lf 175926222913568) (lf 175926222913568)) (lf 16510632114) (lf 1035937872303685643)) (node (node (lf 7969822190145161576584) (lf 128650914381888) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8634058124478226456714) (lf 972881985465417790) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3244321) (lf 8412490000317058220056)) (node (node (lf 55528357437477) (lf 125352782266468) (lf 55528357437477) (lf 55528357437477)) (lf 66526426767385) (lf 3391845) (lf 1026920777309929512))) (node (node (node (lf 79791760605869320014209030) (lf 1053936877919010860) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11363716796102272647188) (lf 6272559594774731063308) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 16577781927) (lf 94564442800139)) (node (node (lf 12013723795) (lf 900819989085880374) (lf 12013723795) (lf 12013723795)) (node (lf 125907571876035) (lf 7453223280784909303834) (lf 125907571876035) (lf 125907571876035)) (lf 206716307144792) (lf 119854821228555)) (node (node (lf 10738679948) (lf 1053952272424058952) (lf 10738679948) (lf 10738679948)) (node (lf 112713499443340) (lf 891820483728162884) (lf 112713499443340) (lf 112713499443340)) (lf 3178801) (lf 7379517368183718068248)) (node (node (lf 127005875298467) (lf 6124985639985762959368) (lf 127005875298467) (lf 127005875298467)) (lf 14899962058) (lf 3359091) (lf 119853210615848)))) (node (node (node (node (lf 1138821) (lf 1026915279751774252) (lf 1138821) (lf 1138821)) (node (lf 15771984035) (lf 7305604282303086018568) (lf 15771984035) (lf 15771984035)) (lf 53332690018385) (lf 3383707)) (node (node (lf 112711552835717) (lf 112155286831156) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653869361651925142) (lf 891813890684928012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 129207784521898) (lf 900819990092513334)) (node (node (lf 12282159251) (lf 1035927978309894198) (lf 12282159251) (lf 12282159251)) (node (lf 44535120453701) (lf 101166076002340) (lf 44535120453701) (lf 44535120453701)) (lf 3211529) (lf 125353654730852)) (node (node (lf 14966579355) (lf 1026940568519573594) (lf 14966579355) (lf 14966579355)) (lf 12396576851988690042896) (lf 3162439) (lf 1026904284635856920))) (node (node (node (lf 2483101701) (lf 981879282807078956) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 101164196954120) (lf 1433647) (lf 1433647)) (lf 15369789635) (lf 981868290710913048)) (node (node (lf 1302663) (lf 1035940071326974004) (lf 1302663) (lf 1302663)) (node (lf 11946770586) (lf 7453250299084138692628) (lf 11946770586) (lf 11946770586)) (lf 974947) (lf 128649974513675)) (node (node (lf 119309428007063) (lf 1053962166686400576) (lf 119309428007063) (lf 119309428007063)) (node (lf 14564270217) (lf 7969885243834116915238) (lf 14564270217) (lf 14564270217)) (lf 3211543) (lf 918817891967893528)) (node (node (lf 11208532131) (lf 1053967664244621408) (lf 11208532131) (lf 11208532131)) (lf 14966907031) (lf 3440987) (lf 4295393320))) (node (node (node (lf 188423) (lf 918828888426643500) (lf 188423) (lf 188423)) (node (lf 11215841098488869093392) (lf 7969885227341442498568) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15369789605) (lf 9060483112)) (node (node (lf 10805715085) (lf 125352379449396) (lf 10805715085) (lf 10805715085)) (node (lf 5570617411) (lf 891813891356016662) (lf 5570617411) (lf 5570617411)) (lf 2023543) (lf 109960223506504)) (node (node (lf 1302683) (lf 8633995070778330677320) (lf 1302683) (lf 1302683)) (node (lf 44535388921925) (lf 107764488208452) (lf 44535388921925) (lf 44535388921925)) (lf 3227943) (lf 774702707247513624)) (node (node (lf 94569074278532) (lf 128651317149802) (lf 94569074278532) (lf 94569074278532)) (lf 14564270233) (lf 3457383) (lf 125351036977192))) (node (node (node (lf 900803497552822404) (lf 1026915281496997932) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 34638307581975) (lf 7231790286609372577804) (lf 34638307581975) (lf 34638307581975)) (lf 15504023753) (lf 1053936877918584843)) (node (node (lf 1243006692703223812) (lf 918834387595395126) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 15369576645) (lf 8191210137324945391642) (lf 15369576645) (lf 15369576645)) (lf 893021) (lf 125351037239307)) (node (node (lf 2214846491) (lf 8634058123372137234508) (lf 2214846491) (lf 2214846491)) (node (lf 5436465223) (lf 972886377069412422) (lf 5436465223) (lf 5436465223)) (lf 3424565) (lf 8633895965198249279512)) (node (node (lf 1035927981531652230) (lf 7305577260705321746440) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 6510321755) (lf 3408249) (lf 126450683084840))))) (node (node (node (node (node (lf 155653) (lf 125352379449384) (lf 155653) (lf 155653)) (node (lf 26940786647049) (lf 6124994647185017716744) (lf 26940786647049) (lf 26940786647049)) (lf 69825498701915) (lf 3539321)) (node (node (lf 352267) (lf 94566456688684) (lf 352267) (lf 352267)) (node (lf 101717107957927) (lf 8191020978444014092300) (lf 101717107957927) (lf 101717107957927)) (lf 61030211084363) (lf 109960223064116)) (node (node (lf 1220741) (lf 981884782378696758) (lf 1220741) (lf 1220741)) (node (lf 8412634141899923931268) (lf 891800691847594016) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 14093884496544902398014) (lf 128649974775819)) (node (node (lf 4228112411) (lf 1053954470105055308) (lf 4228112411) (lf 4228112411)) (lf 7449731147) (lf 3522871) (lf 8633977029991542095896))) (node (node (node (lf 1335431) (lf 7379517379178834346028) (lf 1335431) (lf 1335431)) (node (lf 59926672416805) (lf 828750301493461000) (lf 59926672416805) (lf 59926672416805)) (lf 12986944728738600517712) (lf 83571943604235)) (node (node (lf 385055) (lf 128649974513716) (lf 385055) (lf 385055)) (node (lf 1515702) (lf 828744804740546580) (lf 1515702) (lf 1515702)) (lf 7315693613) (lf 100063611633675)) (node (node (lf 18143619768329) (lf 1035937872303685696) (lf 18143619768329) (lf 18143619768329)) (node (lf 48933166964745) (lf 101166210220070) (lf 48933166964745) (lf 48933166964745)) (lf 3178765) (lf 126452293746699)) (node (node (lf 35736342749209) (lf 8486529214475047567450) (lf 35736342749209) (lf 35736342749209)) (lf 1769620) (lf 3342663) (lf 1026904286380720152))) (node (node (node (lf 9463472261) (lf 94566053576748) (lf 9463472261) (lf 9463472261)) (node (lf 3154468903) (lf 891813890416492552) (lf 3154468903) (lf 3154468903)) (lf 15772442819) (lf 1035911484024225803)) (node (node (lf 1695919) (lf 1026940568519524404) (lf 1695919) (lf 1695919)) (node (lf 69823350956087) (lf 882786896194338836) (lf 69823350956087) (lf 69823350956087)) (lf 811091) (lf 981894678989979720)) (node (node (lf 101715631349897) (lf 8053850176) (lf 101715631349897) (lf 101715631349897)) (node (lf 113813212455107) (lf 108863999754288) (lf 113813212455107) (lf 113813212455107)) (lf 3424537) (lf 83570937102360)) (node (node (lf 12013854883) (lf 128650914381920) (lf 12013854883) (lf 12013854883)) (lf 135254830153878) (lf 3318163) (lf 126450682724392))) (node (node (node (lf 1368199) (lf 8412697176895033917484) (lf 1368199) (lf 1368199)) (node (lf 12282388643) (lf 74774173319176) (lf 12282388643) (lf 12282388643)) (lf 61029808136231) (lf 94561490010123)) (node (node (lf 1812111379) (lf 128651317035060) (lf 1812111379) (lf 1812111379)) (node (lf 13624729795) (lf 101165136986134) (lf 13624729795) (lf 13624729795)) (lf 8523800631) (lf 1035940071326973963)) (node (node (lf 14698111123) (lf 1053952271081799752) (lf 14698111123) (lf 14698111123)) (node (lf 100344237589254090412032012) (lf 999907981276201030) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3162411) (lf 981868287690702872)) (node (node (lf 1368103) (lf 107759991914564) (lf 1368103) (lf 1368103)) (lf 52232909840411) (lf 3539307) (lf 1053952271081603112)))) (node (node (node (node (lf 286731) (lf 128651317035048) (lf 286731) (lf 286731)) (node (lf 90068884478223274941366282) (lf 675614716265152520) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 12913288357932668928030) (lf 3391869)) (node (node (lf 1400971) (lf 100062001020980) (lf 1400971) (lf 1400971)) (node (lf 101717107859607) (lf 828747003226963980) (lf 101717107859607) (lf 101717107859607)) (lf 109412288167125515646877738) (lf 126450682724363)) (node (node (lf 10256524826167014998022) (lf 1053942375477149750) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12027736546106405347334) (lf 999900283084193824) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 3252619) (lf 9060728928)) (node (node (lf 6375858207) (lf 1026932873683042380) (lf 6375858207) (lf 6375858207)) (lf 13893198023) (lf 3350935) (lf 8412634115505134338072))) (node (node (node (lf 1597579) (lf 8412535047308448284716) (lf 1597579) (lf 1597579)) (node (lf 11068532859376786243596) (lf 828752500516749320) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 12986944727638820388896) (lf 774702707851493400)) (node (node (lf 1187975) (lf 109957605818420) (lf 1187975) (lf 1187975)) (node (lf 1515672) (lf 8191029990041315360788) (lf 1515672) (lf 1515672)) (lf 13503516619794991923246) (lf 119852807749643)) (node (node (lf 48930482233353) (lf 1026932871938015296) (lf 48930482233353) (lf 48930482233353)) (node (lf 119310502125765) (lf 101166210482214) (lf 119310502125765) (lf 119310502125765)) (lf 3244303) (lf 128652189565034)) (node (node (lf 10625756950164884619280) (lf 8634112174264247173210) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 14967054535) (lf 3490125) (lf 94562295316520))) (node (node (node (lf 11074117765) (lf 900814489917128748) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 101164197462024) (lf 7449468967) (lf 7449468967)) (lf 55531981545509) (lf 83570936971275)) (node (node (lf 2214731785) (lf 119855223881780) (lf 2214731785) (lf 2214731785)) (node (lf 35738356162593) (lf 81371243085844) (lf 35738356162593) (lf 35738356162593)) (lf 2023651) (lf 1026930672914726923)) (node (node (lf 6789122479188201341064) (lf 125352782102592) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 129207314768067) (lf 882809992917844030) (lf 129207314768067) (lf 129207314768067)) (lf 3277083) (lf 7527046284777389129752)) (node (node (lf 8338730055520019054755) (lf 1035953267077333092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 66526963769417) (lf 3490145) (lf 100059853537320))) (node (node (node (lf 79790579942186610048679940) (lf 981879285223211052) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 29140480991253) (lf 5903624713299868942348) (lf 29140480991253) (lf 29140480991253)) (lf 15504007367) (lf 981879282806915083)) (node (node (lf 5570224147) (lf 1026920777310011446) (lf 5570224147) (lf 5570224147)) (node (lf 1613893) (lf 891795194960723990) (lf 1613893) (lf 1613893)) (lf 1693419988264583256) (lf 1026940568519524363)) (node (node (lf 10805747853) (lf 1026930674659786824) (lf 10805747853) (lf 10805747853)) (node (lf 13758972100) (lf 12348932176) (lf 13758972100) (lf 13758972100)) (lf 3391789) (lf 1053925882802372632)) (node (node (lf 88858040197222780681601030) (lf 5534689829625983565832) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 104576584816600607743361050) (lf 3309935) (lf 112156629106728)))) (node (node (node (node (lf 548899) (lf 918828887084269612) (lf 548899) (lf 548899)) (node (lf 129204227498147) (lf 5903651732698609958920) (lf 129204227498147) (lf 129204227498147)) (lf 53332690051161) (lf 3506557)) (node (node (lf 81000834017446539126980612) (lf 100063611633716) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015642742935) (lf 738667312084975628) (lf 105015642742935) (lf 105015642742935)) (lf 15772434602) (lf 128652189450292)) (node (node (lf 10671562903) (lf 1026920778652483638) (lf 10671562903) (lf 10671562903)) (node (lf 15503777987) (lf 999887085589217312) (lf 15503777987) (lf 15503777987)) (lf 3547567) (lf 125352379449355)) (node (node (lf 14966595743) (lf 1053954471044661324) (lf 14966595743) (lf 14966595743)) (lf 53331750395977) (lf 3506497) (lf 8634058094784834912280))) (node (node (node (lf 7158066364012550996100) (lf 819749698637578284) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611226252) (lf 747672310303211528) (lf 11611226252) (lf 11611226252)) (lf 7181492323) (lf 83571943931928)) (node (node (lf 1302667) (lf 109959619084340) (lf 1302667) (lf 1302667)) (node (lf 12752142506) (lf 720657309608706068) (lf 12752142506) (lf 12752142506)) (lf 958563) (lf 125351036977163)) (node (node (lf 119307817394327) (lf 119853210615872) (lf 119307817394327) (lf 119307817394327)) (node (lf 13490512009) (lf 7305793449980110340134) (lf 13490512009) (lf 13490512009)) (lf 3195157) (lf 83566373699608)) (node (node (lf 2617548835) (lf 1053962168028708954) (lf 2617548835) (lf 2617548835)) (lf 14564253847) (lf 3342673) (lf 1053936877918584872))) (node (node (node (lf 13221798021) (lf 900814491527741484) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 882780301137838088) (lf 12819226791) (lf 12819226791)) (lf 13134604253569890156580) (lf 4295294987)) (node (node (lf 5436088337) (lf 8053850164) (lf 5436088337) (lf 5436088337)) (node (lf 4765294659) (lf 7305631311597431685142) (lf 4765294659) (lf 4765294659)) (lf 991349) (lf 1053952273028038728)) (node (node (lf 1269787) (lf 8456699968) (lf 1269787) (lf 1269787)) (node (lf 8634058123378647646346) (lf 999903583229689918) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3277089) (lf 8486276976612030644248)) (node (node (lf 55528894308389) (lf 1053968764695822438) (lf 55528894308389) (lf 55528894308389)) (lf 1777865) (lf 3424613) (lf 1053942375476805672))) (node (node (node (lf 684626317392527492) (lf 94566053838892) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1387172460461588500) (lf 666609713886167052) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 15503777959) (lf 94567328907308)) (node (node (lf 12013756563) (lf 8043699250522946633782) (lf 12013756563) (lf 12013756563)) (node (lf 13758931139) (lf 7453250302382673575962) (lf 13758931139) (lf 13758931139)) (lf 1040507) (lf 119856096542810)) (node (node (lf 10335977612) (lf 109959619477576) (lf 10335977612) (lf 10335977612)) (node (lf 13758922892) (lf 7969885260326791331908) (lf 13758922892) (lf 13758922892)) (lf 3309873) (lf 8043600154838469885976)) (node (node (lf 819750800901554310) (lf 666607514862911496) (lf 819750800901554310) (lf 819750800901554310)) (lf 14899962010) (lf 3424627) (lf 119854821228584)))) (node (node (node (node (lf 1204357) (lf 1035922479140732972) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 693629114774667272) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 53332690018337) (lf 3408255)) (node (node (lf 13758734477) (lf 119852807749684) (lf 13758734477) (lf 13758734477)) (node (lf 9076626847213796245654) (lf 909828289194442764) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7315742821) (lf 100064618610742)) (node (node (lf 6715326495144419672198) (lf 1053942376416755766) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 48933166964805) (lf 891813892295540772) (lf 48933166964805) (lf 48933166964805)) (lf 3227913) (lf 1053968763756265483)) (node (node (lf 12819095703) (lf 1035947767908532314) (lf 12819095703) (lf 12819095703)) (lf 12396644407632502259728) (lf 3211591) (lf 1053925882802733080))) (node (node (node (lf 4630585349) (lf 94564442964012) (lf 4630585349) (lf 4630585349)) (node (lf 3288719403) (lf 891787497708060680) (lf 3288719403) (lf 3288719403)) (lf 15369789603) (lf 83571944194072)) (node (node (lf 1433735) (lf 1053954470104891444) (lf 1433735) (lf 1433735)) (node (lf 104465551409306) (lf 81369229557780) (lf 104465551409306) (lf 104465551409306)) (lf 974931) (lf 9060679744)) (node (node (lf 88520954912905) (lf 119854821228608) (lf 88520954912905) (lf 88520954912905)) (node (lf 972888033719779464) (lf 972868784883367974) (lf 972888033719779464) (lf 972888033719779464)) (lf 3227927) (lf 83569326489624)) (node (node (lf 11476967587) (lf 125352379449440) (lf 11476967587) (lf 11476967587)) (lf 16577716375) (lf 3473755) (lf 109955995041832))) (node (node (node (lf 319495) (lf 8486421102795223040044) (lf 319495) (lf 319495)) (node (lf 11215908654132681310224) (lf 8191246156226359771144) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 15369543845) (lf 125353654517800)) (node (node (lf 10805715081) (lf 125352782102580) (lf 10805715081) (lf 10805715081)) (node (lf 6644359235) (lf 909828289865531414) (lf 6644359235) (lf 6644359235)) (lf 8523817079) (lf 981896878281670732)) (node (node (lf 14698143899) (lf 8412697192288196706376) (lf 14698143899) (lf 14698143899)) (node (lf 44535388921869) (lf 999906881764573252) (lf 44535388921869) (lf 44535388921869)) (lf 3260711) (lf 819738698689445912)) (node (node (lf 125355869642914) (lf 666607519493423112) (lf 125355869642914) (lf 125355869642914)) (lf 1794139) (lf 3359083) (lf 128649974513704))) (node (node (node (lf 900803498022609030) (lf 1035922480349102124) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 65424633159703) (lf 7305577262904345001996) (lf 65424633159703) (lf 65424633159703)) (lf 1892553) (lf 94566053412871)) (node (node (lf 10268876947) (lf 918834387998048310) (lf 10268876947) (lf 10268876947)) (node (lf 13490495621) (lf 7969885237237047148570) (lf 13490495621) (lf 13490495621)) (lf 1711434936395595868) (lf 125353654517856)) (node (node (lf 2214846487) (lf 981896877006602316) (lf 2214846487) (lf 2214846487)) (node (lf 6376005711) (lf 999907975236288582) (lf 6376005711) (lf 6376005711)) (lf 3473717) (lf 7527172385566955733016)) (node (node (lf 8486322024707295297670) (lf 666607517010395144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6241869901) (lf 3424633) (lf 128649974775848))))) (node (node (node (node (node (lf 286725) (lf 125352782102568) (lf 286725) (lf 286725)) (node (lf 1333088032240467976) (lf 828744803935240200) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 69825498701903) (lf 3187075)) (node (node (lf 614411) (lf 100059853537332) (lf 614411) (lf 614411)) (node (lf 101717107957911) (lf 666609718046916620) (lf 101717107957911) (lf 101717107957911)) (lf 61030076604459) (lf 9060483124)) (node (node (lf 30238247673875) (lf 981884782781349942) (lf 30238247673875) (lf 30238247673875)) (node (lf 1630279) (lf 891813892027105312) (lf 1630279) (lf 1630279)) (lf 14093884496544365527102) (lf 9060679776)) (node (node (lf 6375596059) (lf 112158239883340) (lf 6375596059) (lf 6375596059)) (lf 6375989319) (lf 3277119) (lf 900803496411463704))) (node (node (node (lf 1597575) (lf 7527091331768779194412) (lf 1597575) (lf 1597575)) (node (lf 11068262641749675245580) (lf 7305631303900850290696) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 12986944728738600517664) (lf 100064618266635)) (node (node (lf 647199) (lf 8053588020) (lf 647199) (lf 647199)) (node (lf 12416630936) (lf 7305586274501646270484) (lf 12416630936) (lf 12416630936)) (lf 7315497005) (lf 100064014286859)) (node (node (lf 48930482233367) (lf 109959216431168) (lf 48930482233367) (lf 48930482233367)) (node (lf 44535120437257) (lf 855785095410728998) (lf 44535120437257) (lf 44535120437257)) (lf 3195149) (lf 126453166358630)) (node (node (lf 35736342700049) (lf 8634103167064992415834) (lf 35736342700049) (lf 35736342700049)) (lf 14497120404) (lf 3195211) (lf 1035911485635477528))) (node (node (node (lf 10000343173) (lf 94566456229932) (lf 10000343173) (lf 10000343173)) (node (lf 4228243499) (lf 101164197216264) (lf 4228243499) (lf 4228243499)) (lf 15772442787) (lf 1053925884748972056)) (node (node (lf 7600842271574581133446) (lf 1035947767908483124) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 69823350956063) (lf 891794095449096212) (lf 69823350956063) (lf 69823350956063)) (lf 811059) (lf 109960223260744)) (node (node (lf 119307817394313) (lf 8456503360) (lf 119307817394313) (lf 119307817394313)) (node (lf 120410282221763) (lf 12348686384) (lf 120410282221763) (lf 120410282221763)) (lf 3490073) (lf 83571339755544)) (node (node (lf 15235080355) (lf 128651317035104) (lf 15235080355) (lf 15235080355)) (lf 135254427353238) (lf 3342687) (lf 128649974415400))) (node (node (node (lf 1630343) (lf 8486484153190006341676) (lf 1630343) (lf 1630343)) (node (lf 12282388627) (lf 999873891449683976) (lf 12282388627) (lf 12282388627)) (lf 65427854647335) (lf 94562295316491)) (node (node (lf 3422724115) (lf 8456699956) (lf 3422724115) (lf 3422724115)) (node (lf 15235342531) (lf 8191210135125922136086) (lf 15235342531) (lf 15235342531)) (lf 2023655) (lf 112158239719435)) (node (node (lf 10805797013) (lf 109959216627784) (lf 10805797013) (lf 10805797013)) (node (lf 100344827939107644646129676) (lf 108864000081990) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 3195179) (lf 83569326587928)) (node (node (lf 56628003282983) (lf 107760394567748) (lf 56628003282983) (lf 56628003282983)) (lf 104576584825608357357961290) (lf 3244399) (lf 109959216431144)))) (node (node (node (node (lf 548875) (lf 8456699944) (lf 548875) (lf 548875)) (node (lf 10994736874783047434250) (lf 7969669054559328321544) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 14967070927) (lf 3416479)) (node (node (lf 1663115) (lf 1026920777309929524) (lf 1663115) (lf 1663115)) (node (lf 135802102669479) (lf 7453178237092054122508) (lf 135802102669479) (lf 135802102669479)) (lf 109412288176132714901618730) (lf 128649974415367)) (node (node (lf 10256632915856673923078) (lf 100063611977782) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12027736546106338197510) (lf 7305793446681575456800) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 3318163) (lf 1035953265466703883)) (node (node (lf 10805829787) (lf 8634112166567665778764) (lf 10805829787) (lf 10805829787)) (lf 14966972619) (lf 3375425) (lf 8633995044390051610648))) (node (node (node (lf 1335443) (lf 8486322023603420708908) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 828753600028393480) (lf 95119232770189) (lf 95119232770189)) (lf 1859683) (lf 83571943833624)) (node (node (lf 1302673) (lf 1035937872303685684) (lf 1302673) (lf 1302673)) (node (lf 12819259563) (lf 7453178241490100633620) (lf 12819259563) (lf 12819259563)) (lf 13503584176538449985582) (lf 9060483136)) (node (node (lf 10330573015638421454856) (lf 1035940071326974016) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 13490512069) (lf 972878685722574886) (lf 13490512069) (lf 13490512069)) (lf 3260687) (lf 9060728952)) (node (node (lf 10805780625) (lf 1035947769116541018) (lf 10805780625) (lf 10805780625)) (lf 16577716441) (lf 3178833) (lf 900814488306286632))) (node (node (node (lf 13221601413) (lf 8412616112101741101100) (lf 13221601413) (lf 13221601413)) (node (lf 7449600047) (lf 7969849198544423469064) (lf 7449600047) (lf 7449600047)) (lf 59930162274341) (lf 83571944439832)) (node (node (lf 3288473609) (lf 125351037239348) (lf 3288473609) (lf 3288473609)) (node (lf 175926223028272) (lf 7010456384819777716246) (lf 175926223028272) (lf 175926223028272)) (lf 2023603) (lf 1026930675532202056)) (node (node (lf 7969714099905612644488) (lf 126451891093568) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8043708269824413548682) (lf 909831590682116158) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3178785) (lf 8043555118842196099096)) (node (node (lf 1351717) (lf 1053967665184194660) (lf 1351717) (lf 1351717)) (lf 53332287234073) (lf 3514795) (lf 918834384642424872))) (node (node (node (lf 79791760533807327459983364) (lf 1026915279752134700) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1387172460461703204) (lf 6051198665889813790732) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 15504007335) (lf 94564442800135)) (node (node (lf 10134659219) (lf 100064014368822) (lf 10134659219) (lf 10134659219)) (node (lf 55530505183301) (lf 7969885235038023893014) (lf 55530505183301) (lf 55530505183301)) (lf 206716307161204) (lf 1035947767908483083)) (node (node (lf 87971266199692) (lf 1035937873914544200) (lf 87971266199692) (lf 87971266199692)) (node (lf 112713499443340) (lf 122058139615326) (lf 112713499443340) (lf 112713499443340)) (lf 3457325) (lf 83570937200664)) (node (node (lf 88859811084653856798556166) (lf 5682263782215928414216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 104576584825607806998102042) (lf 3342703) (lf 1026932871938015272)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981879282806980652) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772000427) (lf 6125012661583527231496) (lf 15772000427) (lf 15772000427)) (lf 53332690051153) (lf 3539325)) (node (node (lf 11610988677) (lf 100064014286900) (lf 11610988677) (lf 11610988677)) (node (lf 7010591510958326464662) (lf 8191120057635816423436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15772237994) (lf 9060679732)) (node (node (lf 12282175639) (lf 1026920779055136822) (lf 12282175639) (lf 12282175639)) (node (lf 8486430125394151096454) (lf 828753601907441700) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3383707) (lf 125353654681700)) (node (node (lf 10671579287) (lf 1053954471447314508) (lf 10671579287) (lf 10671579287)) (lf 53331750363153) (lf 3522881) (lf 981868289704280088))) (node (node (node (lf 1089541) (lf 900814488306450476) (lf 1089541) (lf 1089541)) (node (lf 95119165653132) (lf 7969741112153366380552) (lf 95119165653132) (lf 95119165653132)) (lf 15504023779) (lf 900803497418096664)) (node (node (lf 1433739) (lf 981896874993221684) (lf 1433739) (lf 1433739)) (node (lf 12752142490) (lf 738671708118220820) (lf 12752142490) (lf 12752142490)) (lf 958547) (lf 126452897726528)) (node (node (lf 101715094462601) (lf 1026940568519524416) (lf 101715094462601) (lf 101715094462601)) (node (lf 119310502109321) (lf 882796791798988838) (lf 119310502109321) (lf 119310502109321)) (lf 3227925) (lf 819738698689347608)) (node (node (lf 2885984291) (lf 119855224127578) (lf 2885984291) (lf 2885984291)) (lf 16577667223) (lf 3359067) (lf 94566053412904))) (node (node (node (lf 1105927) (lf 900814491930394668) (lf 1105927) (lf 1105927)) (node (lf 35737416605737) (lf 7453376393276635529224) (lf 35737416605737) (lf 35737416605737)) (lf 107598678076771388835266596) (lf 109960223064104)) (node (node (lf 5436219409) (lf 8456503348) (lf 5436219409) (lf 5436219409)) (node (lf 5033730115) (lf 7305658333195195957270) (lf 5033730115) (lf 5033730115)) (lf 958565) (lf 109960223457352)) (node (node (lf 10404368998033136959498) (lf 8043699260418551283784) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8634058124478159274122) (lf 104465953570878) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3162407) (lf 8633850929201975492632)) (node (node (lf 55528894341157) (lf 1053968765098475622) (lf 55528894341157) (lf 55528894341157)) (lf 1777817) (lf 3457381) (lf 109955995140136))) (node (node (node (lf 7379382255801213173892) (lf 94566456492076) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1499191) (lf 828743704692031500) (lf 1499191) (lf 1499191)) (lf 1108012517094375590) (lf 1026915279751708683)) (node (node (lf 801725406134829203) (lf 8412634131997808754742) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 15369543875) (lf 891813891624452122) (lf 15369543875) (lf 15369543875)) (lf 1007723) (lf 119855828156506)) (node (node (lf 10738630796) (lf 8412697194487219961932) (lf 10738630796) (lf 10738630796)) (node (lf 1695823) (lf 972885277557784644) (lf 1695823) (lf 1695823)) (lf 3375413) (lf 819738701508034584)) (node (node (lf 1035923583015338118) (lf 828743704423596040) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14698496154) (lf 3252619) (lf 119855223881768)))) (node (node (node (node (lf 1335429) (lf 1053936877918650412) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 7969687068957837836296) (lf 1417261) (lf 1417261)) (lf 53332689952801) (lf 3441023)) (node (node (lf 7527046280383705464964) (lf 6442975284) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076653869361651826838) (lf 999900281742016524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7315742797) (lf 1026920779927552054)) (node (node (lf 1253401) (lf 1053942376819408950) (lf 1253401) (lf 1253401)) (node (lf 40136939708425) (lf 101166076264484) (lf 40136939708425) (lf 40136939708425)) (lf 3260681) (lf 126452897874022)) (node (node (lf 14966579351) (lf 1053962166686449754) (lf 14966579351) (lf 14966579351)) (lf 12396644407632368042000) (lf 3227975) (lf 83570937561112))) (node (node (node (lf 4630618117) (lf 1026915279751872556) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 74772159791112) (lf 3288719399) (lf 3288719399)) (lf 15772475619) (lf 1026904286984699928)) (node (node (lf 1695879) (lf 112158239719476) (lf 1695879) (lf 1695879)) (node (lf 1564735) (lf 891813891221798932) (lf 1564735) (lf 1564735)) (lf 974899) (lf 8053587979)) (node (node (lf 101715631349909) (lf 119855223881792) (lf 101715631349909) (lf 101715631349909)) (node (lf 1663051) (lf 999900283755282474) (lf 1663051) (lf 1663051)) (lf 3277079) (lf 1026904284635398168)) (node (node (lf 12013838499) (lf 125352782102624) (lf 12013838499) (lf 12013838499)) (lf 16577519767) (lf 3490139) (lf 112155286732840))) (node (node (node (lf 581639) (lf 918828890037256236) (lf 581639) (lf 581639)) (node (lf 1466419) (lf 891787500392595464) (lf 1466419) (lf 1466419)) (lf 125909249589412) (lf 9060679720)) (node (node (lf 87970662154376) (lf 126451891093556) (lf 87970662154376) (lf 87970662154376)) (node (lf 13356277955) (lf 101165136740374) (lf 13356277955) (lf 13356277955)) (lf 8121147495) (lf 112159246516300)) (node (node (lf 1269907) (lf 981894677983346760) (lf 1269907) (lf 1269907)) (node (lf 42336231399437) (lf 107764488454212) (lf 42336231399437) (lf 42336231399437)) (lf 3309863) (lf 83567179104280)) (node (node (lf 1026915284114751620) (lf 666607519896076296) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 52233044189267) (lf 3391851) (lf 8456241192))) (node (node (node (lf 1138699) (lf 1035922480751755308) (lf 1138699) (lf 1138699)) (node (lf 11437512784544503578662) (lf 7453151215494289850380) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1876169) (lf 94566053412875)) (node (node (lf 1220755) (lf 981884780768084022) (lf 1220755) (lf 1220755)) (node (lf 15369609413) (lf 828752502127362080) (lf 15369609413) (lf 15369609413)) (lf 69826438225983) (lf 126452897726560)) (node (node (lf 4228128799) (lf 981896877409255500) (lf 4228128799) (lf 4228128799)) (node (lf 7449747535) (lf 118754638495824) (lf 7449747535) (lf 7449747535)) (lf 3522869) (lf 8043681219631762702360)) (node (node (lf 26940786663461) (lf 666607519023661064) (lf 26940786663461) (lf 26940786663461)) (lf 6510321741) (lf 3449251) (lf 8053850152))))) (node (node (node (node (node (lf 548869) (lf 126451891093544) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 7231799291609604079624) (lf 1400875) (lf 1400875)) (lf 69825364451407) (lf 3219847)) (node (node (lf 1155211) (lf 918834384642424884) (lf 1155211) (lf 1155211)) (node (lf 105015777091751) (lf 6051225687487578062860) (lf 105015777091751) (lf 105015777091751)) (lf 109412288176133265261609034) (lf 9328918580)) (node (node (lf 30238650343447) (lf 1026920777310273590) (lf 30238650343447) (lf 30238650343447)) (node (lf 12027628456416746422278) (lf 101165807829024) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 3187075) (lf 8053850123)) (node (node (lf 4228112407) (lf 112158642536524) (lf 4228112407) (lf 4228112407)) (lf 7449731143) (lf 3309887) (lf 900803496814116888))) (node (node (node (lf 1204363) (lf 8043600165833586163756) (lf 1204363) (lf 1204363)) (node (lf 11068532859376786292772) (lf 7969714090555602108424) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 12986944728738600452128) (lf 9060483083)) (node (node (lf 81605370723245044590002182) (lf 8456241204) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416630936) (lf 675621313334919188) (lf 12416630936) (lf 12416630936)) (lf 69826438324327) (lf 109960223064128)) (node (node (lf 48929945346057) (lf 981896874993221696) (lf 48929945346057) (lf 48929945346057)) (node (lf 48933166948361) (lf 891813892429758502) (lf 48933166948361) (lf 48933166948361)) (lf 3162383) (lf 128651921129578)) (node (node (lf 53330676293657) (lf 1026940569861783642) (lf 53330676293657) (lf 53330676293657)) (lf 1605780) (lf 3391821) (lf 1053925883742339096))) (node (node (node (lf 11074084997) (lf 7527172396562072010796) (lf 11074084997) (lf 11074084997)) (node (lf 7449468971) (lf 972878683709308936) (lf 7449468971) (lf 7449468971)) (lf 8634112179769926238370) (lf 1053925885017407512)) (node (node (lf 1187857) (lf 1053962166686400564) (lf 1187857) (lf 1187857)) (node (lf 11732696719070564040734) (lf 909808493958610964) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 679987) (lf 1026930672914726919)) (node (node (lf 119309428072601) (lf 1053967664244621376) (lf 119309428072601) (lf 119309428072601)) (node (lf 129206375243971) (lf 108857020432432) (lf 129206375243971) (lf 129206375243971)) (lf 3195163) (lf 774702702281457688)) (node (node (lf 12013887651) (lf 8456700000) (lf 12013887651) (lf 12013887651)) (lf 135254830006422) (lf 3408225) (lf 8053489704))) (node (node (node (lf 40134926016521) (lf 8634058105779951190060) (lf 40134926016521) (lf 40134926016521)) (node (lf 1466531) (lf 5534689831825006821388) (lf 1466531) (lf 1466531)) (lf 13208400242012121219110) (lf 900814492534374444)) (node (node (lf 1812127763) (lf 981884780365217846) (lf 1812127763) (lf 1812127763)) (node (lf 15235375299) (lf 7305793441184017317910) (lf 15235375299) (lf 15235375299)) (lf 16577781943) (lf 119856096346202)) (node (node (lf 10805797005) (lf 8634103157169387765832) (lf 10805797005) (lf 10805797005)) (node (lf 100344827939109294114897932) (lf 999910180299456586) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 3309867) (lf 1026904284635496472)) (node (node (lf 56628540153895) (lf 5460866824533992112136) (lf 56628540153895) (lf 56628540153895)) (lf 104576584825608357357961242) (lf 3260783) (lf 109959619084328)))) (node (node (node (node (lf 286739) (lf 94562295382060) (lf 286739) (lf 286739)) (node (lf 11745468587) (lf 8191029983444245594120) (lf 11745468587) (lf 11745468587)) (lf 14967070879) (lf 3441021)) (node (node (lf 1155085) (lf 1035927976698888244) (lf 1155085) (lf 1155085)) (node (lf 135802102669463) (lf 6272631652368769122316) (lf 135802102669463) (lf 135802102669463)) (lf 129207851638955) (lf 128651921014836)) (node (node (lf 10256632915856606773254) (lf 100064014630966) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 13893181639) (lf 882793493264105504) (lf 13893181639) (lf 13893181639)) (lf 3449251) (lf 1053967664244621323)) (node (node (lf 10805829783) (lf 1035940072535146572) (lf 10805829783) (lf 10805829783)) (lf 14966972615) (lf 3408193) (lf 918817894920978456))) (node (node (node (lf 1597587) (lf 8633895976193365557292) (lf 1597587) (lf 1597587)) (node (lf 11611226276) (lf 7231871349203642138632) (lf 11611226276) (lf 11611226276)) (lf 6913040483) (lf 83572212269080)) (node (node (lf 1433745) (lf 1053952271081603124) (lf 1433745) (lf 1433745)) (node (lf 12819194011) (lf 828750302298767380) (lf 12819194011) (lf 12819194011)) (lf 13503584176538181550126) (lf 6442975243)) (node (node (lf 10330573015638421438472) (lf 1053954470104891456) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 14564270279) (lf 999900283486847014) (lf 14564270279) (lf 14564270279)) (lf 3293455) (lf 8456699915)) (node (node (lf 88521290481808) (lf 1035947769519194202) (lf 88521290481808) (lf 88521290481808)) (lf 14967054487) (lf 3211601) (lf 981879282806915112))) (node (node (node (lf 11074183301) (lf 8486403088396713525292) (lf 11074183301) (lf 11074183301)) (node (lf 11745452199) (lf 8191210127429340741640) (lf 11745452199) (lf 11745452199)) (lf 13134604257418382426180) (lf 100064618266664)) (node (node (lf 5435957257) (lf 126450683084852) (lf 5435957257) (lf 5435957257)) (node (lf 175926223028256) (lf 8191048005539336503318) (lf 175926223028256) (lf 175926223028256)) (lf 1859763) (lf 1035937874518523976)) (node (node (lf 7969822186296669536392) (lf 126452293746752) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8634004080183119200394) (lf 104465953325118) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3211553) (lf 774702705234247704)) (node (node (lf 29140078370853) (lf 1053967665586847844) (lf 29140078370853) (lf 29140078370853)) (lf 66526963769369) (lf 3375461) (lf 100062001020968))) (node (node (node (lf 79791760605864921497911300) (lf 1035922479141093420) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1387172460461703188) (lf 6124985642184786214924) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 16577781959) (lf 94567060471852)) (node (node (lf 10403111059) (lf 900819987475267638) (lf 10403111059) (lf 10403111059)) (node (lf 13490495683) (lf 972859988790345750) (lf 13490495683) (lf 13490495683)) (lf 1693419988264583256) (lf 119855828107354)) (node (node (lf 10738679956) (lf 1053952272021405768) (lf 10738679956) (lf 10738679956)) (node (lf 13758972044) (lf 7969885257028256448574) (lf 13758972044) (lf 13758972044)) (lf 3522861) (lf 83571339853848)) (node (node (lf 88859811120685952352403462) (lf 5903624711100845686792) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 122610245001371) (lf 3482023) (lf 1053954470104891432)))) (node (node (node (node (lf 1106053) (lf 94564442865708) (lf 1106053) (lf 1106053)) (node (lf 15772016811) (lf 7231817306008113594376) (lf 15772016811) (lf 15772016811)) (lf 53332690051105) (lf 3359103)) (node (node (lf 13758472325) (lf 109955995140148) (lf 13758472325) (lf 13758472325)) (node (lf 9076653869361651925158) (lf 855785093665898508) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 129207784521898) (lf 8053489675)) (node (node (lf 100615985488019) (lf 1035927977907241014) (lf 100615985488019) (lf 100615985488019)) (node (lf 1646665) (lf 7453250307880231714852) (lf 1646665) (lf 1646665)) (lf 3178761) (lf 125352782102539)) (node (node (lf 12819095707) (lf 112158642733132) (lf 12819095707) (lf 12819095707)) (lf 101553310987325458780586000) (lf 3547567) (lf 981868290106933272))) (node (node (node (lf 1409359877) (lf 918828887084367916) (lf 1409359877) (lf 1409359877)) (node (lf 11611177100) (lf 8191102041038283653128) (lf 11611177100) (lf 11611177100)) (lf 15772459235) (lf 918817895927611416)) (node (node (lf 1695883) (lf 112156629106740) (lf 1695883) (lf 1695883)) (node (lf 12752076954) (lf 747678907372978196) (lf 12752076954) (lf 12752076954)) (lf 1007735) (lf 128651921014848)) (node (node (lf 119307280507017) (lf 1035947767908483136) (lf 119307280507017) (lf 119307280507017)) (node (lf 13490495625) (lf 891803991053746214) (lf 13490495625) (lf 13490495625)) (lf 3162391) (lf 83567179005976)) (node (node (lf 2886000675) (lf 1035953265466703968) (lf 2886000675) (lf 2886000675)) (lf 16577716423) (lf 3391835) (lf 94566456066088))) (node (node (node (lf 73735) (lf 8043699245025388494892) (lf 73735) (lf 73735)) (node (lf 91880723694654925561987088) (lf 891787498379329544) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 13134604257418382180388) (lf 112159246352424)) (node (node (lf 9731940489) (lf 1053967664244621364) (lf 9731940489) (lf 9731940489)) (node (lf 5033746499) (lf 891795194289455126) (lf 5033746499) (lf 5033746499)) (lf 958517) (lf 109960491892808)) (node (node (lf 10404368998033136959498) (lf 8412634141893413404744) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1679437) (lf 891820490707484740) (lf 1679437) (lf 1679437)) (lf 3211559) (lf 774702706844860440)) (node (node (lf 125905692565637) (lf 126452293894246) (lf 125905692565637) (lf 125905692565637)) (lf 14564270233) (lf 3539301) (lf 112155286831144))) (node (node (node (lf 900799099506311300) (lf 1026915281094344748) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 30239992635415) (lf 7010429357724455305228) (lf 30239992635415) (lf 30239992635415)) (lf 1892581) (lf 1035922479140667403)) (node (node (lf 1220629) (lf 8633995060882726027318) (lf 1220629) (lf 1220629)) (node (lf 13758963909) (lf 909828290133966874) (lf 13758963909) (lf 13758963909)) (lf 1007707) (lf 125353386082400)) (node (node (lf 1302559) (lf 8486484170782192386124) (lf 1302559) (lf 1302559)) (node (lf 5436465227) (lf 999906875724660804) (lf 5436465227) (lf 5436465227)) (lf 3391797) (lf 8412535036313332006936)) (node (node (lf 1035927981061849222) (lf 7231790284410349322248) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 122060489179290) (lf 3375481) (lf 125351037239336)))) (node (node (node (node (lf 1597573) (lf 94566053478444) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 693629116787933192) (lf 26941055131685) (lf 26941055131685)) (lf 53332555800609) (lf 3473791)) (node (node (lf 253969) (lf 125351036977204) (lf 253969) (lf 253969)) (node (lf 9076653868811560468630) (lf 101164465897484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7315742765) (lf 1035927978913873974)) (node (node (lf 18143619768341) (lf 100064014827574) (lf 18143619768341) (lf 18143619768341)) (node (lf 48933703852103) (lf 7969885242734605287460) (lf 48933703852103) (lf 48933703852103)) (lf 3293449) (lf 126451891093515)) (node (node (lf 14966841503) (lf 119854821277786) (lf 14966841503) (lf 14966841503)) (lf 14564237461) (lf 3260743) (lf 8634103130781108699160))) (node (node (node (lf 2483200005) (lf 1035922479140831276) (lf 2483200005) (lf 2483200005)) (node (lf 4228259887) (lf 74774173057032) (lf 4228259887) (lf 4228259887)) (lf 15504007363) (lf 1026904284635267083)) (node (node (lf 1433759) (lf 112158642372660) (lf 1433759) (lf 1433759)) (node (lf 35738356211759) (lf 101165002522644) (lf 35738356211759) (lf 35738356211759)) (lf 1007715) (lf 9060728896)) (node (node (lf 119307817394325) (lf 125351037239360) (lf 119307817394325) (lf 119307817394325)) (node (lf 58829979623499) (lf 7969885246033140170794) (lf 58829979623499) (lf 58829979623499)) (lf 3293463) (lf 1035911484024356888)) (node (node (lf 15235063971) (lf 126451891093600) (lf 15235063971) (lf 15235063971)) (lf 135254830153926) (lf 3162463) (lf 119852807651368))) (node (node (node (lf 1122439) (lf 918828890439909420) (lf 1122439) (lf 1122439)) (node (lf 3691421747) (lf 972852292208951304) (lf 3691421747) (lf 3691421747)) (lf 1892455) (lf 8053391371)) (node (node (lf 1204243) (lf 126452293746740) (lf 1204243) (lf 1204243)) (node (lf 13624713411) (lf 972878684648833046) (lf 13624713411) (lf 13624713411)) (lf 8121147447) (lf 112159514951756)) (node (node (lf 14698111123) (lf 981894678385999944) (lf 14698111123) (lf 14698111123)) (node (lf 44535388872717) (lf 108863999836230) (lf 44535388872717) (lf 44535388872717)) (lf 3326247) (lf 900803493190074392)) (node (node (lf 125355399856260) (lf 74774643081224) (lf 125355399856260) (lf 125355399856260)) (lf 52233044189259) (lf 3441003) (lf 918844280247222312))) (node (node (node (lf 106507) (lf 1053936878858616876) (lf 106507) (lf 106507)) (node (lf 11437512784544503578646) (lf 666609716033650700) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15436906696) (lf 94566456066059)) (node (node (lf 10268876933) (lf 8412697182392592056374) (lf 10268876933) (lf 10268876933)) (node (lf 13758931077) (lf 828753601639006240) (lf 13758931077) (lf 13758931077)) (lf 14093884496544902529118) (lf 126450683084811)) (node (node (lf 6375612447) (lf 1026932871938179148) (lf 6375612447) (lf 6375612447)) (lf 5302214727) (lf 3359031) (lf 900803494800850968)) (node (node (lf 22542605918217) (lf 5682272789415183171592) (lf 22542605918217) (lf 22542605918217)) (lf 1826911) (lf 3473785) (lf 8456503336))))))
set_option maxRecDepth 524288 in
private def p21841 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9b626b826c841b020c10644ed89a613b227fc4f309fd0fae27b83ea87cf13dc1f345e989ee2e2a278c4d309e1140627985008a0b13cc282445789aa115a227c4d5089d114626a8450881304c420445458bfa15122c0c5fd0b01150e2fe85428ba717f42e945cd8c1a182a2d3c60d0b4d15ae306856a8a6b17d429a45978c0a30e22cac5970b2915f62cb857c8adf165c2b745cb8b9a172a2dec5cd0b7916ae2e685aa8bc317bc2f045d98bde17622d4c5ef0b5117562f785d48993186426445db8c32176a2c5c58b0bd917162c585c48b67162c2d945c38b8617aa2e0c5e90b81154e2f48552802b181c00a44fb8c2a13ea307c61309f5182e30584fa8be3184427d45098c1e13ea264c5f10991005628480148353032c02b81a897cb016c5f24bfb81ce01645fd4bb981162ee21a6c08d06990276043809c83e7018c0f9434f811a0d3a1a9c08d06a507ee03181fa83ef018c0fb41f580c607d20fcc06303f1086e045821a862b019418a411b80c2046a03ac05f00e901ee02f807a80ef017c03b4b9d80922e725c0c06317013136030818f0262046a0d4c1a900d52f8e22180328adb17bc2b64b29819a2f8a12bc23f01a20b2c12b45878b86161a56dcb2904f22b6a296c1d317211026031818f0516046a088c11101e9029e053852d0bd217042044c4b80be011c03b4c498a5a029a5cfc047173d311e011801d0a1b0ccc03b40938a1a024a61ec5990a2d149e0538c3d0a4d2f961218be48b4b181c2d24351811a0d42622c057014e149c302851700de00140f04355811a0d52621c325072d31060c180811881157613c855c9883039c13c850a8a5f029c29785c30bd612ba61fc05706420c22295c52b014d30f630285ad073114ae295851b00dd14c629880a6987713f4163410b80ae048c0854b99883a2e6261cc527014d30de10e825883c307840f64c3580ae07fc01c806a9867048c0658201047a1572618c2cb04b530be20e839a981313f42574bf1813608d22aec0571812170c2ae81eb001e00145f84c0980ae147c29f8c088b0b17a42c245498a7615225fbc015014e2fdc28445678b86159a616c1db03be30ae0dd82328b47162c2d1450d8a1a029a614c04b045a304e0dd81d88a5314a40534b99814e0e6c5cc85268353304c0d44bfd83722ff2104c0830411306e2698c1a984f09541684c258bf61642611c04b02e530862768c1f89f617e4306860a8ac317bc2b04c1d9762109260dc4db09d9306630d85b78c1a16da2fdc5fd0bf5305e29780a68c2f186430b8bd48a6714cc3038518982b01840cd82890235158e30285628277134c26f813a9757011c5d545598bea1562609c5510a3717d428d4be380b608045f14c0b80b2042a601c1230351142e02c850a827709b45e984ec808b011409d4be3806e01aa292c6070a4914565f182588a071454281456589a614545ea45578106016c0db8c0b0416155c2aac6070ac9148e02d8c0a8a1b149c30285228a0f15542ae85070a1a145c2d08c02982314ac0534c03980601ba607c2d3014e0c24295859d8bea1672606c55d0b861682605c1b703d9302603580030211301e60380a6980b3014053453b8bea14ea603c53b0bea14aa602c52d08de0422285c0a70a56142c29d810e8ae714342b94c03800e0c2229bc6050a6d2fd602c8bf49803016401c80cb02462ffe0358be1814e2f8428b4bfd84a6018c14381f28a9717a42a54bed97da15525fdc18102112fe6302855480e7017c03945478c0e151a2ccc6050b3105560aa80a70a8e2fde303852897eb039c5f9c0a70a56142c29d810a97e304240358bef8a6e2fb630285168a9f153c5f5c6070a652fa6286855c97cf186c2eec60d0bb907862ae80a70a1a14ba0edc1db003a07825f2c1b703d52f8e053857117c318142934bdf80c6094c0dc81f280f3017c03c450f8a1e17ec5c24bdd89b62f242804bdb89c2140428ac6170a2a182630484fa9713136c5c4458385ee0e82289c5130b052f660e181c509a12f2630b851517912f5e26e84ea97ab136c5e24bd38bf215de306857697a317ec287859105992f262fb84ea884f13ec2138bc90c152f3e5d18032979b138c2814bcb834e0b3a2bfc6190afd2f2630685c6835b06b4080816e978f0f5408083a2978b13cc28145798af20b3c28785909787185c30c8574978309bc5d2c4fb174a15e25dfc31305d117ce0f3827c8a8b17cc26445118a2215122dac6190b692ef615a82b704ce086a5ddc5fd0af12ee6127821a976f0bf41b54bb586920daa5d9c423176317ec2fe85c8975f138c161827c837b06f40dd82b8975b0ee407a4bab80be0ce403c4b9785c62e5a5d4c08d07160b8c1aa413b80be036c09d80748a7b167c237c5e90a7911ae18a846b08de134205bc0b7017a00ca5d3c4fb0ba62e962fe860e974706f40df84d09743100c2134b9f81b6017c0a18072973b036c02f8145066a01d22dfc6050b7d2e6e02f833700ed2e6630285ac972f02341c5834c972b13ec166860b0c1a163a5c9c3fb09ee0cfc24e83e509f616d430c86089723134c2768451171f17e42e8c60d0ba1089e11384fb0ada17bc3084b8d89ee0fec19f83ea97170fe41f34b8989da14042fb8b878c32185a5c2c4d3079613c2277c4d309be13ba5c1c4d309de12f41364b818382093c0fd4b7f87fa0d82275c4d309d5) (ReplayFast.packedGroup 6 0x167c1908307000e01b26a0c23d03c1141e28381ec9a7f098415a431b85a60c6c1834d3d836634ee12581ec987330e42d84d398086035c03a433580920cd269bc47319bd34d606080b1026606ba699cbd903e534c61f181569877062c1268c3a9a5f01640c48c169a5b0fbc5cb4d2b830e043a2a4c18101ce047c2a44d2981ae01da693c58b095534960d38d23984a13c2690c5e10b75347e2fc85d1089d347625283609a3713a42684d178942345a68cc431089d345e176844e86cf17c42d483669a2b0fe420183e49a27026c1194b6585860b3a525cb5d14960c745b24d118aee09c2687c509177609b25a6cb4d00dd34362538b6c9a17074422b4d0999861092683c5f917ad3416137857d1a07180c2754019810e0064045802903be08d2680c087011608ca67fc5d50af533f612f826e99f7137c2764cf98862114267bc08d01120fd267ac087011205c2679c087011608d2678c5f10baa113a677c0190052077a289c4df19dd09fe289827e99d715f46754cef84fe13ac289c5130c0533b626984eb0bf217442e684bf08a133ae30184ec99d3093c0e081f499cf2fbc0844bdb809a02720e4c4f3093e129c5ed41c7838e07242684ce584ce338e26881c905713386041823b182d337e0dc81f498c70b746314cdd88c60c2a1c0c0850702165a66dc1270219336620c840a95430d641af8aa099af13842804cd5859e163c2c885770bf62e0a669c04700e9185e30b85f699a32e3c2764cc780c2331a667c43108a90d6e1ad835914f1333660f84ee999731a41834cc99502049c5334cc780ca0f02662c0d914fd330e2e5860e9983022c12880c4997f038407c4cbd81c2039c53445338a6603e265dc275054532e6134803297e701645f94cb780a6116c0ef4cb580a600ca64cc43f09ce1342105c23b036a087c1054aab818602c40fa801d00ed2aa61c58c98954b2aa455583ab1549301e0bd8c07021932ce24482bd1963081c1594caf97761642656c2610565329e04d81748e3f0944164436386c61c7a64cc2e306291c8e227871b8ba6177a386c09b046d1bfe26284548ddb097c2be826c8dc7100c1fc84248c8717e4645436386c617e460d872286c70d8c38685dd0c861c6c33bc49b18e9190e37683630e1a128c33b84a10dc613e42db8643194e1c8c0408085191e1bfa376c6ff19320fe41fe86ed0dc632ae1a48ca982c20fd264cc72309a613cc2e643638dfe32642fc85a70c860d8a653c6ed194b026c368c16102e50d8e042807f194a0e9c17582f905fa1b44371839306c532961fe86e319470bf41d34c9999321b4439184db0dfe0f2c2754ca189d20f1a14cc4e90531326639184db18fe190c17c83a49923097c161827e8d1717c42f0848a8ad3176c2b446439922190c37183fd0dfd190e34581010c86328c3768c9109f203dc0428083194217e42bb85dd04de13140b0848b19320fd2651cc9107f21bfa650c72309b613ac1e483d10b061b42648cc910dfd327e2fd84ec993b085415c4c9b886e124264cc3490e35325e15e82b4992b0ffc6404c9385d60e821e1c4e9022a0f541e14c9199220f3c5e38642992303dc39184db0102021427585f90bee15dc2db8b8719220fa45e286ed057a1a2c0b082b504ba09ba648c72307fe100c64086ec991f100c1f44c8d98de1722645c4db09d532262fc84ea990f069c2154c8585d6113a641c103074d32060b083f2984b30941674c7f879213aa63ec2bd059d31ee10a849298f313ec25b84ea98ef08541594c75810a020c57c4c738bf6177a638cc1f09d531be2fd84ea95f310c42454ae580b616842ce8be91822002c0f64acf809e077a566cacd03022b92566cacf159a062457c4acf830e060c0c58ace95cb06140c18ae4987b0c2461e806e98db10f42484c6b80760c741848c69987a01b25cdc0491735319e0c3827902113196023833900ed2f8e2228be285cb0b942684bed8b460c1a5a6cbed03d92b6e56d8b4c98c70cb418a4c61974a09c262fc32900da14842d9839a98bb067408d4c5b98ae0b2262cc3f90a11315e13082b898ab0f4c2c14c5397d603e219ac33500f1314613685770b1e0b32606cc0d0a2d313e01883029883165c29885170b463102621c32900e131060378c3f800e0c1a2a4cc0b0a92055a61cc51b00dd30ce169830898632e9c22a4c2f8302302a606c5370215302629d8c0a980313ec2ca82ce97bb0b842684bcd80d62fbc5fd4b8b8c1e172c211455b8ab611bc0874b8982462fea14ec4e9053d0a5614a84cd0539186660683088c2b0e24604409380fe024a0f0c05b03c1140e279850288d70194235450780ba141a309c17b180118460678c428c1b0dec617460b847e30c2303c2491881159627985648c0b13cc5c4450d80ca1432085c17b021517f60bd8c328beb0de461f45578486155a2f7c04f03b117b62798bdc8bd713cc5e6406f80ae01ba035c05700d501b602b806c80e3015c038448d89ea1232245c4f50915122627a8488890f13d424343ed89ee0fb21f4c4f707d10f9627b83e488a71354229445589aa11520f5c05b03d5082e041820a82af02040ab430980ba0c221a0c08506810c1e02e8306861b0174186430b80ba0c2a0f7c05b03dd07b602d81ec821f0164087410d80b20432084c0590211024603f809084e3135c138426f89ae09ba139c4d704e5)) (q (ReplayFast.packedGroup 6 0x30442ce830d00220b6c16c850b04f609dc011c4eb099217da00ac05f002e008c00a89fa81d7167c2ce846f18220024605401581d6008c032806300be0f241e58a070e3a356427483a30d42005451881e70cb90056011801501d60f241e58a070e3a356434a84e90d42197413981e70af6158410240eb820a03ac1554105802e008c02f8a4481d7005c011805f148a0504011805f002e297a074c4310936114200ac023002e0054501805f085217242fd8543025e03a40758a47027e288a075c141027a289a074cb850c91010626583c4802b008c00b805f002a280c52f401580be005c52283c9073e050452882d3008203a451e806100be282c0bd8063146606cc4ef89e103fa0344234801481d3017c03f808113d205a450d4015847a01542948c171a8200545f4846508c203a407581eb099204142fb84eb0c9111a602f838714c5008e292802308d228360a082aa8047149400b8023141a0c8c50884f10c02180c2e585950852283c50983a0941f018c50780cb00c601845778b3b1642048c0bd8039036601ac0d4851717f2285416682490ab928560318b3b047a356c0f64a11941a0c8c18e8525002e018c0118b751422284e22d8ace94231974507cb2103fe2cea506c5251406005c0328b78940f13946ac4a0387960f340808648940315dc1394525802e01945628469002e0c741918ac30a4a280451f8ab494032aec5648063156e08f406681b303fe018432b8ab3154e30d428b8bf903da118c5654657817202ac0aa452580c62adc17e845b156a07fc32e865709e20ff45d94469802e2afc00b84691402040400b85249403005c1e6846916d1149632483cb16d111a6032839f072b2d7c048c31d16b1005e032805f01c6005c52183291aca2d84048839f1579024600b806501c6017c5218d6500c22b641c9839501ee04840708a010a2e146429b852501222a64234814b02ce30bc57a446981c6017c03280171486018456c812101ee11a2048c05f00ca290c01b80909403017c0328a4300c22b640908063164e30d458d869f88b628fa00bc69f064a0ca4071806500c2005c08e8a010c7a358c1cf8ae702462c32500c0e30d3e005c03083291402190408e863c940304a40918aa48c8301940308ad302422ac231ec0b9015606ba31bcd1f09e1005e34f801708d218b61ea83a288d30c9419480e30726192431b84f10bf217fc2e885d908d2328c31e446988d218b4320462989b613fa234c4dd085e11a422981ff0c5118b6032806309ca11d4216843d089e126c32240e78692124200bc69f064a0ca40718391072a0c5c07b80170c9213c42fc85f70c0215dc5c385cb01ce10941fc86390c5a09bc12e8161056a0af450040e78c460194031806100aa039c1cf8ae7166627b4500cbd50c9927b613c8249180d039e032806300c22bb459c8d590c9a136427486251789005e0328025002e050409e8b731622039c4f6830281cf01840328aed02f6018c59c845b163e07fc61a85170a6e042c086800901ce09e43098afb16de090c1578b3e93db356417e84e508fd1a7e071806500be1a7c1e483cb079a10843248a25027a0e8a34fc0e300be019452d8a0107220e5452c869f023a05040a389f9144a017c0328061141205ec0708063146227b45f94a0180be019405e80b9010a020452a8a1913ff0fbc208469f80ca038c02f80b901561a7c0d78a248d3f017c071806500c228240bd8a5900c628c41c88393072a1a7c4fc80e1023e35a44f6c24b14b91a7e032805f14b20e7c34f8637034e1aa234fc05f00ca0184504817b06e6018c032805f1462018450481691432020407382a514ba09d4125850a8a93026c1b940e386421a7c0b080e282ab051c0d740e3872a0e4418f832106321a7c1ed806300c2017c0aa80e3145e281c5298a170496283a0aac0b90176018c030805f141a28d46ac8a1d09d2181c1648a4c81c70f6c05c80ab00c2017c02a839f07aa06bc5018549049627b450089eb13fe038c040817902a927b602f8a0f142627b40bd80e1023e35a2507c0550102039c0c081548a93018402f8a11143e27f42a48a289407018c030805f140628544f8854914411a7e05e80b90822017c0318a3714ca118c03280611ade283c1e384e909ca1a7a6b7c0b9017601940308ca105912fd60c08bf48c4b015413c82490c4a301a6b6c5f91ad715dc1364aa3817202ac08e81af154535a65f983d50c45359e6b28a42987b004c0028c3c9a17128c68549f780ca27dc1908325158127de032805f13f20c644fb4aa380c2017c5514bf787f2140a082c107020a2fda6b2c321064a2d5a327c2790c9d358e032806106422bb40918b109ac330d428b81e90b2d314612f8c5098d70b4c6354d5f80ca018c02f831f065228c26aeccff04d9356e0328b7908c62df26acc06500c20f126abc69b0dfa079c32c4d55948e04945024aa3949e2a8c4fa806100be2abe08f8a0495470184527805f1445293e527812302522a8a527caaf02422b422adc55b03dd283e030805f141e09e45274d53858617ac16686218b2a18826a8c16102dd353e2bb826e9a9b1b1431a81a70d4d2a9e0918129154d352e130829e960b0194030805f15b2290c0918b04963308040ff8b189a9307846a3c013061928fe00b802303bd28ee51f84631475351619c807a841b12141064d438a3a) (q (ReplayFast.packedGroup 6 0xf2c1e7878081330bfc04c8372959303041644ac5991a1092561c2ff19052b061e48c92957f134c26a88d8957b005436c4abb8796284a36ac0150da91a9e00a86a6956f0b0c5174ab5802a1b4a559c0c102352ac606183548147028c1684aa797ae237a552c0f704dd27ae26383ea804b00944f54a15840e2852551c49b15f12a6627182c30a01299625c84ea93d702f41aa44b589ca11d2259c9eb096612d42458d2107d527ae304868b0b6a27aa531c2c31121297e6b684f0944f13cc5134a5d89b6296e64f85de9497130c3454093894e292a01ec03d00b6024a52cca010bf1295e08c8ca094ab046407a4a538806150a404c1d3101129464e18403136129365c38702947f129c5894a3d81aa149a51bc01f03bd28d65d884f08c2f185c275448d8866129c2464a3383761172518c57d04dd0b6616c84ee945f30942774a29977609ba513c5cd144b17e460d4a2180b2301a345c4f50d151a0e00a8682943f31cc5eb4a1d89b62e4250dc4d51429286606a8514942b13d424d8a14942f2b8c13c8b30942b10c43454a1389e6284626d8c70941f307c2784a0d89de2252505c4f309ea238a504c4e5038d281e1e78d24940b033c6a1425b81aa096a501c37b19b127fe12282c693fb0f246ac49fb830a34c24fcc38719b927de1fc8c8e8c1b034c306460b81a2182a302c4d30c0915461fc8ba0828b05142a84539833214e24f8c49b199d1c0e16185ea8087010c694456993e201fc04186710df215a438149f3869e0b7c1d349f18ce2075437c49ef88c6141a4f5c4c307d527a61e983a08453075411449e581ee09ca4f1c1b903e515a6114856918e9276e1eb83c08e3b03b41d1469f837207da32bcc7309d519265f7806c84af087c12b4507987a141a320c4d117ba18ee22080328243136c090462583822ee22a8c0db1a8914e61c689fe8a6b03bc60a453388860d1c248452583360b2228cc1b903f511a610a822e88cb1674183446180920cdc03a43958942113a13dc4dd085e347c27641d989422e4209fc4631a7504865e484fe802f06cc2324015802e005415540e5998610aa00ac3d50029038e0ec845c802b050400a40a38b96164a00bc017002a03dc5514017802e0054030805f014628140708469148a0de407181891472017c0308a0500c628b411e80d51ad1038e051805f002e2914031806101c61c14090869b052a0af407241218e0a017c0308a0500c628b413c80e58a861c2a051c0a3019a005c1908b448147005c190806500c6028c1ca8b2b186a1a7c58e40a3802a005c190806115ba0384072403796da2d9c2428b3c802f028c230801500c2019456c812101c2005c5b18189181611840518065002a00dc0308ad9024203846298538802f028c00b80651685005e230806501462d7c1ff801700c609ec59340a388c20194051813f16920ca45a3413f8146005423080370a320484070813f0a662ca228cc06500c22bb41948aea8147195c051412981ee0e9a051c06501462c0c00a80a308c201940308ad301c203dc320806316022ca4072c51917d600dc07c40a3802a118401b806500c601840948535014605ec0be8ad515d62b5c19485251652080428b851917f22fac07c800f01ca07ac28987048a6b118400a812900ca018c0308535166e2bac5a380e10c4914d623080150252032c01b806500c6018429281ab0aa2146c29a863b165232fc56a463b80ca018465f8ad68c4b3034594462381c23022230c05f00ca0184504801514861184512817b01c2047c605853b0aa2295c06981ab0a4b107400b446180ca017c153865714b10a9e1e4814181ee0e8a09ec3c90745005600a89db00ca017c09e8525148504f64ed8015027a1c740a082a6827b017c4fb89fa80ab09d40864015802a0c9402a871d00ca2d7c5068ac4802b01544ed871d002a01945ab8ac100ca2dc40a0806115ce18f409e841d024618ea082c5ff09e10156190831d13b61c740328ac308c200541ff8321063a0e144ed871d07920194031806116b22ba44f289e3166a06241e384e900aa195c587405580aa032c09186230c921894082864c93b71c741ea89db054f00541ff806500c20f1c27482a693c307ac08e82750549277e032806109960f1a4eec57d04e5276e38e806500be0e7c4fa8abd06422afa38ec01507fe331a34ac4ed17a609ba316c0cd040208f42cb8bf30a2e000c0354105820a17b2234c06508d218b4191865d86422da2316cb610c4f0ca45af4523836e0782121c2430a45150e30b8c1a88d3019402f8a43148e0c7c522446583fa350216dcceb19f909de0b08d3e827b2c341908b0e802b0b6c09e839f002a04f413b82db08ca017c234852594820c64522446985b6283409e4465873e0c84032865900d218ec230c141072909de23082db002a0f5413b4461827a0b6c032805f141a290a214c4bd04dd0b6e00a87051ab21a1438584e918361a6c16cc5f90aee33f209fc06500c62ce46af8b36827b04f4032805f13f200543168276827b04f400a813e84f7080432c413f863a0c8409f8ac284ef18ec0348658827f04fc34f8ab4827f018c55b81ff0cb104f600a862d00be04f418f89fa827b017c4ee806313e201844f589db00aa189c38289fb06f204f409f810513f904fe02f80d513e504f6030805f13d602e4055817b035e27ba082c4630496) (ReplayFast.packedGroup 6 0x3214214450f9282190c1fc8ad709b6143a321c64315af31f42a4464389b6190a4a7c3cb167a11423d7c1d50f5d25064a084db18fa250419e84db1562081c6bd49418862126c4a083f910d607545c8850f9752137426f89af0a1e24124a0c431093621d40ea8b910c872ea426e84df1382243c287c2611602295c68d8ac306aa110405b41f199020cf40f88643128202641e0809b0a8a08d449a893f129615240ef82f704ce248428785b89283134c27a833d128224d449f894b1742100c30485650b6a0af44fb8d1502a6130c6bb82b692830bf423b8a3306e635f469a894e8c87190c49bc3c11a25190e64081f1004a0cf449b84db1282190c17f836905ee1c741338ad716fa127c5b68bc7159d2df626d8863109a16e41e58c6e95af13d4436849f167d190e32184db09ea10a41d083a7093e0f24080886309d61d442018601128b069c69d464389ea190c436494189b60bf45198d7a926f134c01284f5011a24dc43c849f0a1217ec5e38c5508522b0c56783690e3a2c345eb802d04ce136432089ca926f13d417e847714660dcc6a784dd10fa190e24f842883e307c404c80250136152438e82111a25151617e854883e313e419e81f10a8a0fe449a893d08ee136c49b84a71662314c2ef8415082617ec63f8b7c8a8b13e426984f5067a24fc4a2893305fa11dc51984db128210cc5988c5317ce177c1ee854483e313e40128ba9067a190c1fc8ad705fa0bfc1b482f713521c744ad84db079613ac68785f911fe177459889a30882139c0f84ad787f20cf46b18207146626a426d8ab189f20e841d383c901ee13ac56b85f894672c9c5588a329ac70fe46b184db1af7353c1b94d63935211dc1b989af1a6b13746a74643804a023419e864305fa0bfc16f836905ee26f41aa84db0186030438e8d63040e189469a83a309f203dc0808ad7159e322269ac0c10162136c1e4839f09d605d40b98603034234d40d782af0b2a2d940a38295120d358e4de8d791ac507c60f884748e3b1c7456a4d79805a099c32082b309ce0b22321c33d1af6081c27c83a1074e35e41e480f7137a2b5c3214d7b86e635ec6bec4db1a9f0e841d383c901ee05a427582b90bf209746a74d7b867a26f46bcc4f907420e9c1e480f70ff135de103868a9aeb134c6384d7382a635c615e82b68853134c2848bbb07420e9c1e480f708522c32630cb0118c135be26d84eb1ad30f241d04d63936e129c6b485f7170e181454c82bd1ac635b626782b29ad32d144db4d63920e357e1308d1a9ab714246a2cbbb0ba609c409484549a77172c2124b3d971e13aa3ffc4f5130a26fc59e89c68ff311dc3fc85f909d6136c69d47f988ee15dc2ee82730ffe2cc443781cf0ff11ffe43a81cf0ffd28a65868509097a28a26a1c4eb039a296269dc4dd138134c626d84dd13212dbe17580f716dd34a60e787f696df2dbc4f84d25897a297a690c4e50c812ebe0e887c09743126c5d0412985d604a2254c3d50f410f661ec83a2890f0b0c12f84ef156e144c2fc85f70c0605ec2bb85dd0afe165459c8487175e0b3425480d1002d107e1618d0f083e104c16786210bd5343e16184ef156e17dc20b8b870bd53376273864099b326f41fe898a99a3014c02783a6999f0b0c2a145b9880616e430e89f717aa325e0a98c969987135c3764b9584aa2e525f3c4a716622f9c66b4a339466086a65fc49f0806314a5e8cbd109d9328626e8c20993f0bac2a44a5b89b6126c52d8b3097672ecc6454c8f89ea3082646c26105750d0e04680c301820d0c01982c904d20aca63ec2eb18eb126c6688d1898c3139460f4a1f8936287c5984c5396622f9c27f4c5184aa314261ec4a30b991eae0ea81d30f5530d65d38d1897d72fac4794c2f96020b2415984cd183f07cc23a4a33887628ca37fc6ff04d9303662d82b69813127424d898a94bb29745984c07893e183a5f5c2bd19592cd627a8817166a233a5e4c4f510d626bc24f84dd161913fe25384e109fd008e12f80228a8b0af45e4854497a707445c84bc984ba0aca5dcc1d515d12e8624f883c970b135c68747b783a61eda5bcc1a118f92dd62518b7383aa2dc621784dd1721206624d849f10312b5e2bb85dd15ae09ba5b7ccff04e52db627984db16192da60d380e496c716546134b5983aa2b8e57184ee8caf081c32b8aa296532764594891a96af2f5c277888e96930af41594b1f963e229a5a3c4a7119d2d1626e84ec9687135c5134b3f89a6308259ec49d16652cee0ea8b3984be09b24eec9dd09f52cde4418b3110f52cd624f8b338be217845984b278062007c5934b318866129c2434b2b893e127440946ed8dda13ea594c4f304be3182593c2e705be038a590ccff04e12c7e25388a0963b127424d897e9637127424d8988962713d445f8895093a3332588c4a104f52c3626b8c7096070e4c0724b0184c23262531ca6311c52bee171838b069d2be63e187c90f8a129c66b4af5936a26b4049895c95df239446e809311612bb648284ef13692bae26d84e113912ba627a843109362b9e5d3845095c7097c6b64add89ca13421e0cc8107812b6652c84ea95af13142454ad5811a0e841d182df15a703f401943c181360844012809917520f042a4871d811a0b7c1cf803302ba05ca1e0c08d07420f0417f82df0e3a00ca567c781159725841e887988f03)))) (q (q (ReplayFast.packedGroup 6 0x11f463282ab0bc61644103822d02e2054c2598af48b23030406182330b2205a462d45e38a1e249c45682bd0586164411681710562346c57a83fb11f116461198169056d15166408099037e0d4c0188b2716360d44061821b05ce03045d4833d0a8a16440188c2f09ea135c2f885e117722cda2c8c03118c21f0a2a2c03104362c9c27a833d0e4610c42c882611602230204cc937037e02644698c811192239420184f5067a207c24f8c5311ba229446988c911ca100c1fc88a7157e173430d870311260984220892c8133178c04d8c810132135c0df802509ea151424d854905d60b7c38e835504ce084406180c1046a0acc16481cd11f62e9c4f848fb81360264012833d04c2152438e8211088223022a2c54501360264012833d134e27444dd8403078208d42a4871d04ce2e8c0de82b309b2054c15e8bc5183227da2f1c1bf1902178a476c90312760b0c4da48c1969222b22f1c4d709ea0cf42f188a71182126c21885910b9a1424304861b0b6a23ec47689eb1a8a0754421888310622856201870293d7131c12f8d15123d23b643988ed121923ee481886911db0754661459189ae16441fc894310e6271c48682c303aa097c2718d45167218742ba8bc507ba13222c8c90310d2267c49d89b504be138c0ea82c31a8a164430e8b65082e2f12460c9a713a226ec4a488770e46244c201849f1173138c5be48a794b623b22f1c4d709ea0cf4130892d00620d540618a3308821f0c24d84310bc614242f88609143617842da8207166e0acc15c81d5057a054c6a289eb114d178e24d833d0bc60bac45682bd0566081c55185df0ba627c40ea886907f221ca456c8a707f2271c5f389be8bc7126c046833d074e0dcc047816905722ef410382bd1546178c2b788a707f208a443948a7935a2f9c4da47c3934e27444dd8877197e2722220c4e708821342391c9a707f226ea1a1c1d503a61ed20f8c8b707f623020dfc1f1190206fc1a982df05ce007c0188351018202c4061802517520cf43918ad5074e0f2408081af0f86136c50f834318c2228626d88a1119e23143b484030caf069c56243438cae0d0a3e1c8a7117e23543b781a707a622cc1768393161d1c8e0f88c81037e0d4c16f801f00620d4406080b1004a1c8c56a83a7079203dc08081af11f622b423b87c3093a22d444c88b70ec222e420181a7147d22b6461889f119a1d9c20181a7084a2ec46b747c389b60cf423b847d09d617e430085dd0a222cc445088cf115a1da43e181a7025f01a409748fb914e22fc46a88db0ede11f40d388b307260aac5834723867a13e428788fb0742136c23b8ad7166231cc63f43438062143c1d083c9143e30bc56b41bf99020d0c018826706aa030c060872304220acc164809b046a06fc68d472399020d0c01883550182030c133801d03e20094046833d14522d5c24d8c85142a0bac17b8c7d0e46126c2698b35157622b250ac4d306e6099c19e83a702d2285415c4c85914e235450d820705660af45e38a070edd2d5e514803106aa030c26984f5011a0cf45ab84db14b6206446188cd0806182428185b5057a27dc0a98bbc96af134c27a88db1042235423b847d093e237c45985cd0796341a514c03106aa0304061801d004a023419e84f91452296c47d8b5705d631f456b87239af210c41038723154531f6218872316612d5e1b98a2900620d5406080c3011a0cf41d083a7079205a450f8bbd19ca0b242738ad7919e0fe44624a5b84ce28ce17e8a3306e60ae40b48ca28687320401283430132026c38e8372868707c4640802511da24b452d881918122b0c56a83c915860cf4476881909a6009427a8509143617ec103834306aa0b7c56b8b569813134c46188db113e2334446840309b62df6161850294b723b447d8a29125a009419e8ac315aa0f2450f8a5b15ae0da438e4ad7958600945d4808d06e60e9c07e816900660b9c49184cd08ea307c3128253056d296e45088cf1a1e223a514c8cb07f22352496c02504c2248c0ae808d158600cc16f837302d20e9a491c2b9056a094410d48ed804a0bf45938a3311da0dcc1aa8261012e0d0a47dc8c307f22332476c2fd164e28cc1b983550572025c0ae80b68fbb134c507464389a628a2287cad707f20ff44be4429920e0fe447f41f1990207c41a982df05ce007c01883510182030c0128ba9067a143c24d843115aa0f24214864309b6296c6448431006217745518207185e17444968d1707a6248a321c64309b2137c268826111d9190e29687dc88530e9c07b849b09ea10a45be864309b2136c26f84d115ae09841fe88fa96fb2df41fc83fd12fa215c26d81d515b12df6218849b089215a456b84db14b62b6424381d510522c044374ad7930e0fec4d0450f990207c428749298726108a493c7f912520fec49947f987f20ff4493450f86a60b7c1d380f70062009400f8ad507920b9c27a833d0a1e10a424e87f915ae136c698847713152b5e24e84eb15b217e40e685770b6e11741378c0912ea2ac62638d148ff312744c38b1d09b6350c22e450f85be0e9c07b82e7067a143c32184d909b6137426f84d119b2098423b89188c870e9c07b8ab115b2081c0e68d4f0469143e19e850f07f20ff459389748a1f13e43fc897f07f626620f8c1f11902143c321494189a6323a321c4310936134c27a85090ba6) (q (ReplayFast.packedGroup 6 0x13fe23b84fe8f1335a41e084f5124e2edc28784d7141d16e607b844c89ff34c458643c189ae229c4d983f90a1217ec1e082f90f062f5c4ea84350c8613aa1e0c9b307f216e20e4c7ff03920bf417c83c11266136c3c4849d093e28a442b8403106e13ac2fb8b8709fe1c0c42d843510491e2626d8783135613ac30085cb0efb287c3c184f90806108c21281a70efa12941c988508efb2f1c3c643c183920be417e87ff0efa0f0427984d7096618245c3878912f6257449d83930f361fe65e387948f370f345b44789880623ec27f833f131e24c421a870311f10f063be81c905f20bf417587ff078213cc26b8993136225444b7840307260d9c213808f0342069c0ba81010f4d1df60e482f905fa1ffc3cd8a330f122db41e783cb178e1df23c4c79b09b60ff43fc87891a1e13ac47985f90bee098421a85dd170e25dc51fc433094e32cc66b4a3387f2135c47d833f142628a61e783cb178e1dea3cdc4db09e6135c1e085090bf613ac3c1c3cf07962f1c3c141c9924e1e6c0e48bb7126724cc24e849f10b924ce43f84a513250726514879b124e135c2798477176e26b42598869136210cc25381c90be20af447685e1126528a63cd87ff124e100c1fc84f309ae11dc5db8609170e28a447d84ff067e263a514c3f909e6135c30485b5170e13ec2be840313a6254427087030a06246c15e8261056a054c46083e68f371ffc493879a8f130f3c5e3878892732d9c5ad835d15391e6e5db89391452127424f879b10ad28a63cd8a1f90ce12944bc49ab90821294497479b8806136c27685f90bee15dc2db8b87178a0af446085e902a60ad4267879a9183131c4604939976e11dc26d84f3127226ac5a184db07fa1fe44bb8433094e13b42fc85f70bba2e1c24485011532081c5f549eb867e314a4d5c3f9168524e626b8bb7078230823ffc7ff138e271443a849f09ea249c26b8bb708ee143c65089c0926f10ec21c8ad3074d23f60e7826c8fff1ffc4ce8861093e23f2499c489125b098465848fd933e136c499847709da266c2fc85f70866129c2ee8b870912335c54c8207057a32b447e47ff924e2edc26b892d0ffe2164439849d126d1ffe26b849f0ffe0cfc49c898487bf306c51383df0bed24e626d833f09e611dc4c084ed0bf217dc2e683df970e0f7c27f47ff89ae24e425984770ffd24e624f84d708ee297449c4435886a357a49cc981126f0fec513492d89ae270c4388bb713060fec2528a26924f0234012838d0a72104448ec0bf033e2ef247dc3f909ea18242da85f10bc2100c4fb8d1502a6130c25d848b0a0623de1038d7091832a941d347b383a61eca453c4f309ee26ca404c1cf16711f0e26f8b0c8c87136c26f891c8b730e9c1d080f70792113632184b7098234121cacc1b05cf2e442fc84c51ad50a9e25e8d5c804b00941ca88e1004a0a9c1ca88bb089a235c2508c8111a2231c1a982e711c6134c45184db08060fe42818d5f14c5113601282a7072a22ec4688c81118e0d4c16f82e706a202c45d4847d08ba22bc62588a711c50e5664082a7004a1f0c1ca89c30782135c1a982e7139a26c44c984a109ee14245dd8d5f1236202459c43958f86320415380251182009464083c1072a26cc4d2897909e6136c2508b3e872b009464083c106a60b9c27b8395132a273c2508b3f09b2137c268826112390e566408025067a0f0447d8395125e12844a343958806306c2a185f90bf60b0c2e885770b6e16e468a825d04c2130c136891111ee11341ca48fb89b613dc59f48c1933a26e44c184f709420fec59f88ad89b627123e1cc81054e0d4c16f82e706a202c45d4802508fa117462587c31362270c4c9896f13b2229e1c9840316ee2dec18e8a608f870d4c16f82e70f3711740e683a7074203dc1e486ff94b213c22c1c4030a050f061fe83f912f10a9e64080250f860a9c46388e111a2235c55f8583103a0f040128d131039160e1fc84a318aa22bc1e58a1311c50a9e49b87c3004a320426b858313b226cc4e289cf0e3a220427b83f90b9a14240ea85f917762e0c15382728b07135c19e84f30b0626c44e1887f139a0fe40ea84a31986182448d85b5125a27dc274815319c9160e19e84db0dfe16443cd83c9079e0f2c1d1858302021e0a3cdc4db16da1e6c251884110ce100c27585f70bf62e1c2dc870304c220ba3cdc4db134a251c453840304c213ac4888a4d0bed164643889b90946164237fc4db09f216441fc89a50dfe0f3c5e387928dff0fe443381d5127213e426d8ad91a1e03dc48083a704c224b422082eb04f626aa2c8c871137207542c883c90746160c080896307a21e6a2c8c59109d603dc2fc83a70ba215dc17586fe914f136c4d28c6f0b711f0e64082fd0a92229a38ec8810946273a2f1c4a304f516464e18ad911a115160ea8d5a845b0ff41fc8974837f07540e987b0813321a459d8902804b320404c835305ce00c41a880c3037e2ea419e8025119222f446988e5093a100c6298c6111b9009664081bf013212cc1a982df05ce007c0188351018600945d4833d0a8a2b541d3822d163616441038c6109ae286c34584331391164606080c303be08d40b48c0c845b040426b84b3067a11dc116849d05561ffc4bd8997131e100c68644b389660fec1fc89848967267c1fe897a845b03040588101035e13d419e847708ba) (ReplayFast.packedGroup 6 0x10b45e380b70e3a21ac3cb81d504360f3c2878c5512be34944a747f389d22c1c0b08bc70782135440a889b118e1d8c25183cf034e232c4f584db116a13ac56185f90bee180c2ee8b870b2a28fc16788c509ff0af464c844109fe0aca3c4cc99088227522edc0990bb61e2457e8bc7072a20e4413874d0f2b0b0c1e781a7145d0e5626d84a303aa0e523c4c5db01322bf444d8889178e1d8c21a8625879e343a2edc099016e176c57e871d10d62bf44d989050862187e0ea84df04be09b42bd857d0baa180c22a8ac109d5176e57e88ca886b20543b183cf0869086e26a81d502b3173c2844099978e02641fc84f716c60f0426a861f09d22c1c0a981590bb6100c37785090c1e2eec2de8b130bd218940e382af098e0a7c10d8061015e230413781af17ba03dc55d81748ddf100c1fc84f711c222943b681a70b52342445e83cd18aa22c230fc09907f213dc5b184d50c3e100c37785090b9a173c30d81d510861c0c41846ef914a22e4449461f81320fe427b85db96c6239426a85090b9e075444145cf8ba62eec2c9c27304da03dc2628415961a0e9a0b2c2eb075102665b187f1078213540b284f3013213a45838161119221a44d886ef03aa0cd407b83a705d627c42e785d5170e176c2f88a3f096626b45618cdc866b2ba4139409982ca13cc19a8161119221a449d89030ff223b404c81d514ba069c20a8592866b2f1c5b182b505721c7c52d8b07057a081c3c480f709ca32044d688c91362129c30f416582ca2da405b81db05462f1c1d18a5b074e0f4c0b0833512ba1fcc3ca880d00d228aa0b2c16516d313a45838161136905960b2880d15fb32040b0840f0e3d20363d788c882cb040415580b703b6059415a82bd1106254c48f88e518a220320b2c16502c22bf449d81a70f292cd624d8b3496cf0f4c1d1471d89361c725b1c4a3093621fa5abc2af053d2d0e1e784f0941f0954401491d89aa283a21ac4a309aa10d40ea891c886b10d466688888133128c26a88c9174a0262082c5d50209249e24d892716692cde27b87c28047137c0114b3589d62e3c67c4b3185da09ea493c1d5175d1fc601689268fd71fac1fd87f09657025c0ba47b783aa1eda3d7c1d30f5d1ede3db88209627100c1fc82b305720af40a98503097617a2587c5d1161b0bac22a4a5d8e062f0c59c479b82de153c05f81911779187e30f84310911187e2ef85e11776187c3cd826e9297252c3d18879135229744024b0799c6248a581c4f5186915be2b785d695eb0d1447d4aef83a21cca576cac305e623ea574ccff19f12b5e27b84f510cd29761fc8a5c95a72f2c657826e957701344ea4ab3978e1daa553c4d515d12a9627a8c069533069c3a64a6189a6284a52ec1a716c613ea1a8c38d06a10f7e1ef8a5c94b30364525c04d02e51c7e15c871f056928a61648bbc941b13cc27a89d8869f0e341a749eb9426232a4efc4d70f86284c4874361834e0b42110c33f06c20d9420c822114960f9206cc16f02e6036404e429d822a0a72499c4f709ea2672453c4f5114d24760d5857d04da130425e8c709233099c15948a984be137c13e48a189ba237a3cdc4bd0a01164e167858f0b2615dc2e58b391206247c2a8890c8f1302cc48e4635802a18d2343c8fb056513fe54c89d487830224014892281c7136c26f84dd123102de05b83c101c5108e343868513a90f06640816107ea0e343c441c987961d7a071c1c9016e0be417e83c1178e1e6c23b80e3084613fc1e583cd0ed9108e51488bc81c71e6c45484ff11520e4c07188e111ca24cc46488dd080627aa071c8b501c6108c2e485fb141a2f5c45040e3916a26ac071840311121d8c408889a9357238c20188c6915322f445f8761110e2264408c1a7156d1e6e4698a610eca1df61e888aa835b04040d68bdb02e50f0605b830105ea09845e384e91abe287c1e0892313aa056405e877c89ff22c44598811115e22a426984a50b5110d627b84f5118d02de05b8c8102c21e6a071c4d3162502de0e483a702060e841e48bc708ee287c21a8a61016e038c22e8bab04ce2f1c6af82a507420f4c1e484d1076213fc49bcaef11c102de1d3810301fa10ec21c8937016e02e43bec41113bd13fe26988b5141629642fc85cd0c02172c59584ff0efa26aa530c8b711a2234c24e8a60953302ec10d4a6189a623540f88a1294b7153c15a819102dd29666458aa6916b0ff41fc88b4949b0ad415b808b11f528ce044808b056d287e05480b3035e33d24eac8fb0066249e0ae892291f7099c65c48f38112021c0b9485b89ae2f023ffcba906a22acc1e3454f82de05cc06c81ae8357180c63c40f981f2153c0d547a98c1216d45c641c9839232040b083f5071a1e243cdc3a1074e0eb408183c11246133c071478985fa0b7c1a745a9867e23ea1e0c267087613420e4c92703920f045db84ff89fe127424f885e89ff22042528994878307243ff83c109fe0bf428789b509ae13dc17c82fd05d617c42d489d9132e220c4b9833f0726347227fc3c1086a143c4da8d6909fd16e60d387a889ff13dc26b899712a62f1c1d087a907a6069c5818972886b249c5db43c187821e2417582fd05f2143c21a83cf07962f1c3c3443589ae13d428485fb0b7213fc3cd8bc9086a2bb23cdc4f509ae18242da85f10b520cfc1b2808f02e6054c58684bb07d5))) (q (ReplayFast.packedGroup 6 0x24d44d486250f2106ae0948099016e0f040d584f907f20f9c5e3822d126a26a437487911586136c1e78d0f09d623fc2fc85f70bba2e1c51f8789134506ae0948099016e0f9c5e381ab1742127c43c88630ea2136c20183cf0cad06ae26984f503560f3c3c087910f4631542d4878a8357134c50884d31295059627a81651742127c41588790f2a1d420b2cc0902ca04ec1e7877682cb134c3e18a13122904ee12f84350f8504a604c80b713a221dc46c84d7093e252409482611226138c161809d134e1c8c2c14129813202dc4a489d110ee236426b849f0e221c5427a87f107ce269c39184030b5217342f889890c36178451f8703139213fc48940998132097413081ab025223444e188711216075409d412983560264134826704ba0afc09483c907460e8407b810102060bac0b285910cde19cc3a7803307a20bbc4254165813204a41e483a3020604041d082bf0356099c3b2842307a20bbc455412984420afc0d5809904c202dc0b28431093613d426a856913be04a4414886110ea20ec01182c307c22f9c24341298862126c094416584420afc0d5809904c209740b08c8107ea0ffc206833d02ca086c07b850284430afc0d588170442235215fc1ab0132234c24d887304ba10c40ea8d450c3a098448687050e1213d4134826709aa0b044e384e3057e267c2598ac300660bcc1d380f704e215d4264894307ba1c0a15fc09d0131086e414887509be0cd20d5c09904d2099c15f81ab07920e8c1d081010206086c3c183cf05de191432388fa84371cac39387a700660f34177896e83570afc04c82610b56086c2e781ab07f224045ac88668357026415f85ab0436173c130825d016e190c0d584eb0e3a128c2fb8867108220bc5c38a14835713540d5857d04da075456b88648b9f098412e816119020fd41c6816501ee190c682421b8b560afc5b1887f141a086c15f887f03aa1c9c5b1872b01320984134826709aa058464083f5081a059407b8103165200cc1fe83451325086e4d883f9043516ae15f84d511c2207425188e3141616ac46383f9142116ae04c82bf11c6207425188e10d1e1a4c134826702c232041fa840d067a05940818c8b15aa00cc2fc83d3068a169c45788bb05da0e4c5bf459183aa2c844f8454585e62efa1a8c3510ffd140e24d81d515d209c219ac4eb0bf217dc2ee8b87154623dc5ea42bf857e10c424d84f50132098412e84d5013a2f1c50f83350a8a0fe410d859107960f3c28187588b230fe424d85ab16da20ca2a2c5450e9a21ac41c8795104d15160ea861f04da24143b9857d09b60f3c681443587921d541d14335978e09841348267099a0cd421a83f9093613d426a8a110fe510d644d88cb1112343c21a4335978e0f241e583cf1ab20e8c1d0875f02060bbc01942c189aa151215fcbc7093613d404c826104ba135404e8591066a07540e98843106219f433d88690eae0fe40d384fb10b6165407b8bcb05a20e8c16082bf07923424072840114310cd6136857b0baa27c417583a701ee126c19a4591813202745e3849b09aa232437788e4813b2f1c50f826104d2099c640816107ea103c3cd8a29020602ec0578033035e0d1404e817082cb0e9c0b9836913e504a60ea861f143a243a04cc165013202dc1f38129126626744e188710946086c1fd8983115a1642094c5cf09360f9c0b28099078213545e387f909b618ec430866f0e9e04a4263825f105213a458381530f52216456183df0f1221ba3d4c4f507f61ea2094c49b09ea04a23fcc0990c7621d2094c129109631541e9885907460fec3aac0f710b504a61e88c750252341231dc5cf0862126c0b281d517220a9e15384508b9f059404c887303aa1c1424d84f507ce1fc41e0821b0b9e12cc2ef861d1586271c51f89bf0c57139426885db887e18ea27fcac31602110401943e782c22c1c139c4e915f9059604c816511a1088626d892682cb026440b81650442136c22a87c08443026446a416591a6026604c84ff07f208842ed83cf02ca0f9c201875509b613dc26a84a304e50f9e44081658132176c1e783c9044213fc1fc849b02ca100c1f38bc70fe20f0431583a30742040c175827b1a421d4a281c74918aa16a43a543e789b6126c27b84d504e7075428185090c1e0af45dd85bd056a09b40a984c707cd059604c85db079e088427f83f909ee05945e3875882cb126c1e484d503aa14245dd85d304e627c407b81648bb713fc04c87f91172100c26d83f90bb6210427586010b9610940d38755978e1d522edc4d50bb522e63fc8881844213fc1fc84f7101a2202432c7c3105d2036251821a8b570fe424d8b3688ab10c424d8bd28443026440683cf08aa08845594455978e1d1a110c4310936026440683cf07960f2427f83f909ee13545e3875f07422a9462a82eb0b5616f428487610ba6088422a480d89fe0fe427b809909aa1fe440e84a31422238a3fcc4ff01320fe427b849b1239185e26d86168fe7333444a4793820a11422edc4a3142513fe04c83c109aa176c2748bc7160e05843f988a70ff2136c3c9886710721d3424d83cf18e213ac1fe85f90bee180c42b85dd170e16545618a3f179613fc432479383aa20341e483cf027a0e845b78792901b136c2518d1b085a075456c84eb01ee17e458783a68ff3176c2748b0702c2229c04c87f31a36) (q (ReplayFast.packedGroup 6 0xf8663d82151ad9096e120825a877f060c4ff43a981360dc217ec49b1a310b9626b8abe8563016c6b0428f849a1852138c05b13d9088602c8c0481d7016407541f188c6186409f41d7864a00ec036410b82462814190846f021600440018cca837b02045fa411189aa30f2071c3fb0a11032661284ec8127100c2f54043916a07c201ec8fb008500de01b82fd08ee00f203cc8f30202287a021c61f006500f60218037046e11646af8043058206f401b80430466083c110823703ae0b040458ce90422116c1478079055611640e68207043a06b425883a101ee0f2404982e919520ec41d583b305ca09741588171159a068401e856f0a1e17b407184ed14be180445988bf0b9610aa01ec57504e2044401e8b5312720b0c47c403d8a0a0dec1d48b41152e2c945aa8aa10192090401e43a991da0b0c201890c8223044452f84ad05862224201888a84e309c41f08939126109c62f983a909fa285c321409387920cf4554802507fe14e415a825d01260efc13889d7132e23942c089d884e310ec52f88be81270ffc1e4845d095a09c416188f11236024c48b44ad8242150c52f82c314c6129c447445d875224944a6809312a10ea607184ed024217e46888568851f04041d341bd837a2af2110c2af059206440b841bd802a132432b8ab4835b00cc0ae8a4c8223335431640fb81f60442099c28f09a1010e01b82fd006e04cc0b080428267026421b817102e604cc22e81bd0bdd04ce04c8133035a18f2021c221013210dc1e4804308ba12b402783a8808702640998c9b017a010a2bcca4f14462abc4fa4221813210dc2bc8221157a04ca2c1c31508220f1a258c2f5074d0c065c384b11789088604c858304421b540994221806e088417ec2fd06e508862c180371916180c2ca8133193602f41108043034205840b8413386020bd464d81330275160e21b857988ba124c6418c128267023410c88fb090e10d41cf81328727022404582b881cb12941c983fd01c915d65a58b5b09fa2d72110c6a70442309c2d44435811a10d214ec4110a72067c15a4297852e0a7415544c9957a1a9c36a80150c0a0b0c34c44ad982604ea21cc19501de046a21ac2df006505ae256858b0b1104ee21b849280872c9c1a640378992191c160809b08ee10e40e68c29074e0e8407b816902020f2415c82b704ba098415e869f0be600dc1df85750b72254a01bc6d5141a05a415b82bd04c2097408082ab02d603dc021808704e2320401284b302760ecc2bc843512a20f8401b45799192234c2ea88e084e30ffc1d5840d0c3615dc138893688770ff452f88a10b0510e6021808708ba10e421d83a70202040c07e82ab0066018c30e457591ca254c27fc57904d910365e285eb081910d6138885b0aea15dc5c3858f086a0b3427f8a51094e12744c745f389e2038c2fc85f70aee2e1c2bf827115f218b444a85f311bd18b6302854307fe00941f8862d0c75195e25386ce8c8f026421b845d1852124a322c25303e916ee2718c90844b16ec2b682248c87239c20188e88c830d3c1fa463b968e23420adc15b07e518b64d58403094e2312264c47705ea0bf40268087099202645ed8437015602b405888fb0c4a0d3464d462582c2346c38f461f890e03f409944c985ea0134021808708b608bc67482110992187c30e84868c3f013430f8043010e0e7c099861d006504ce0ae80f502de04cc52d461f8086021c13088fb0546187600a83e70ca909fe26d827f191517f627385ab09a117b648f89d9132e26d419f8ada87cf0f9c5158b191629175620180368b57098c2d545cf850a1342264cbc705550f9e26483e68b57099401945a9802a19522c8c05b0c590efe1df88d48b0713ac52f86011166172c4944581886612741fe84d70d150f061e0854e8adf243c2b78ada88570e4c215456f938a261c19f89a08ad32c7c451450596d613f45a7450387260d9a27fcae1165e292458587030bf9132610181fd1459121e01980fd074510d62828cd7135a100c4df442381360dba206c4e1122d0f9e5918b1914710f8649d840312850f7e2c0861c87bb02c406081ae8783064c0b743bf94be271a19ac4ed18362282160c43718f50afe16185ec84d30f1462e83be82cb2b0c0b08164845b225c115c4311a2d088600a86668437081c19e848a82cb33dc57a83f48277133c081839f05d223ea094c2c3059902de175827a813b15bc1154099816e026409489bb0dee04ec04e83c902ca25fc1fd899902c20f9c1d183f504ce040c56a4165978e3154565409d8276026405b81290dee1bec4dd816504ba0984466890709be341407b83a715da25fc1fd809d1331059609d8099016e04a44dc886d093e26ec26986f70df61fc41f3899907f625fc4de8ac307be18ac4db413b813202dc09489b910da127c4dd813b04c2241c26f8940827705941e48099016e04a44dc84f510da127c4dd84d30dee1bec3f889bd119a04ec2e685f1120e186c2f08a3f136e139c1d183a10206190209dc4f5093e04ea0b2c099016e04a44dc886d093e26ec2698a13137904a604c80b702522734110821b07f205944d24221879e2f1c3cf421b816e02640948165134a27345e3879f139e136c20184eb0c0225144a341ab880610920b2c0b7013204a44e688d70b9e0f9a094c129013202dc0d58261013a2f1c0b283f90852) (ReplayFast.packedGroup 6 0x53653583d71502053421083b915060dec0bf840a841308ec10447c186f62e623dcca7517fa29b23d4c3ab15011e9e199847315560c52380cbdd1969166e03185a900d629b401a81b9007600cc5ee8a788aab061c230ca750516299a22cc3af15010c6e1208a84841729cc10180d5048233a412c821f14e1051606d8cc513ce052410180390f45050e62380b1066600c42398314808f29cc0a180db00e6036c2308a79070e017c00f804714da1c04537814500f62a0418b831b14fe166c2ce80d50aaa16c41cc839b06ae0d7420c8a8303260e341a784590902082c538470183fa1c0423185a117d234f23d1c0cf00dd1e7e03d8143828629d22f2c0d507350526190831f0632279c5408b9d14f101760a48a6f037203542f2859d0b860e1c02e879508be33a466f8a7104a6338453b818714ce07dc3cdc28b14e91e56190838706151e264f18a6c8f07153c3b9c28714e9148e04185228eaf29c41578a688eab07f431cca6d14fe0526231838701aa1cb44f38a7502922e7c5408a6b0b4a0c7c31c85b08e9b118c1c3859d0ab20c24009813e8e5b03541258201064218622abc1fd043e155a395c3ef1751145624084aa83c308f402d81e1182e14540d881b70b86087453884ab055e120415689228e4f299c38ec3b9150514d629a8a748e2300040058b4c8abb299c664855c8e1706840ba45258a7229a40c1818114ee299c12982930a4918e62ce830a87770ebc540831f14fd07c653a8135826a04e44f38323150104c60f88a6b02620aa20f8c17902fe05f45348a8314ee0eec0f8863914dd07c61dc82af14e229ec21c813513ce04e45408323023a2a140f889f9000e31a20f8c387036e07c4384c20114e5179e382807a8b8309341be831507720ecc22f8a83150213f40c584af140617042f34705826a29d2380c46305a60e1c1864209843e08220a4c14917551bf63a886fb894a1e2a37bc4a30942217a37ac4a10e951bbe1d884d089df0edc5ec41279612288c0938ad0881f13bc48a415b881e056a374c0cb18051b9e1bd86e686bf0ef4268435d86be2b1c1ae8a7e86bf0d7c1ac8a7c8ad3033c61c85688b5f103c5cb45a586f2108418f839a868305ec08642d585aa0d642b484850b5e16941a0456986b215a2373c0cf18bd0a6615582988dbf2fcc0758011060d1b7615c819705651b6e3dc87ab0fb11b1625088468147069c05184248d87052403d46ad8d5a1b7c1fc86da8d5b0fec1fe86e68be717cc38146a185f227a234dc08b0112315a261c08d0116125a20ac4c30829175e17e8c750bae12f4518468b967a0bf2342c4f90c510dc6179834506e119ee5c784528ce71284153466f89be33ac59c46598f8223340e88816837f06fc694886c8c67128c3194657802607b2327c42f19e119360dd850e8c8f126c581464389be032231dc33d18d918e61298d328c670754153463184220ae2316c01d189d188631083a28c53074c153462589d204541e240f9880618a2070c0e102f603e2310c0510741187e21e84928c330e1c4f7461582fa034c29845f38c422d922f7c8030f8e07543da45ed839e074446c45a9807216a22ecc03900d917566aa812b02462b7a170c2e1060516e623684d08b53080c0354581803616022c4c08301022a222c0c02f060515d60d981ec8a9f070412781f282df153c0c7816e8adf2b94184800d00260782140c05900b60a02173c34907e90a9e17384b9054d0b9e17384ec8047135c011456986ee0e62295c4d519da12e425b8ae68a1f014c21a4505939a12844c94217842e083c04c44d980ae14aa264c47318c511761bc831a88b3022c12780c4821f0624087443b819a01ba152c43d18f509ce1fe84a11ae907660ec82a504e60f3c21d8bc70c6510ee0ec82a504e60f3c1e484e9198e0ffc21d8ccf178e18c221dcbc70c9909ce26680bd017210ec1398410854b0a9435d80bb017210ec1d684e90d421cb416482c305462d4221dccc707a61b52152c45d07fe0a9421d86a6854b11740ec80150a0a0a9426c83ff00ca018426489db08b1136631c84030c990a9627484d903b213ac3018595017202ac031806100be04740d38bcb035e0b441528a2315fe2b44100864e8a0b325422e44c980ca01844ed86d888cf0ff42e6445d88ba133405e80b900ca018427484c908ce1a9a264c4e90172117426c84eb0bee2e1c00a84cd017a019403084c908ce1a62264c0bd0172019403087030db2119e4ed8afd0821117627481d908ce132400a80ab017206bc03182a5160a139428281a71a9a1ad41e9845d1659141658583ad1611132623386330c2e0b0c274863088cf13640ec84cb099a02e431284668963058415a44678d7e193437a84eb034e0fe460e43d982020f6222ec4630241116620186c28857133c265829a83b3196438280150d8a11f437b842b0dfa137427685f90ba210bc05e80b908ba119c074845303b21c0417586dd176a104422c446780ca017c0fe81ff1475117625880150d8a11f437b845d08561bf426e84ed0bee2e1c2ff85d9085e119c264870b178a0ffc22c44c9857a098438582b3094e085438044b18d5a1a6c25882c30e1512c621586fd09ba13b42fb857f0d36355c4548684895b098463b445d88561bf400a86c508fa1bdc21784dd0cde128c5e94459802a1b1421dc3d3198d10ae00a847b0d89))))) (q (q (q (ReplayFast.packedGroup 6 0x245348195032e299c53b81230c92319a067ca8514fe02cc03d8a7b001a29bc02d8177077e092c608851b00da000c1d18bf302d902fe53f80b300e600345378177008e06340c889e714d229dc04082490e123112059c0cf01a602fa039c45f00f629ec03989e70666011c535807b14f629fc0068a6f018202b418a8aa9003e0b7453e836d00ea02141ad811d0226299c1388a77032e067c53483f715060f8c4aa407388be01ec53d8a7f001a29bc02d8177018201cc059831515520b7453e808506b6149a039c00d14de09240f481e514ee045c10f80728167117c03d8a7b018202cc06d80eb98c629e206dc12b14fe0034537805b02ee00ec0eb810f0a2e079c29b8597010200245348109032a299a059c07b065e29ea03dc00d14de02cc533819b14ee09240bb819514d2020453f818f14d6034c0ce8a8300b601ec4f383210f8101ee0598a6701b603ac09b807a81d729fc0598a67031e29ac0ce8a83083a2a042ba831f02261dfa06dca7f0166299c0ca8a69010205dc0068a6f00b6063c53580d3033629dc124819d15060c5c3e0407b815a01ea059ca7f01b629ac1bc80d30216279c0598a81015a0ce43618a7481b729fc1bc800d01b629ba059ca7f06f2003453780b314d6036e023818d0322279c5348a77019e181a059ca7f01a6036c092800d14de0d0405980ea84630e24542421f97de01c20b6c3b314cd045e0c8819b14d6048c533410f82560034537805b02ee2ffc0408a69032a065c2ae8a7681d709e453b40cd81a2033405fca6b008e279a059c1770336065c22e8a6680e706440cd819714d61534533400d81d600344f3879b00e5003629e80b301d6063c53580cb033629dc00680bf00d6147c2b9810f03e6153c0dc8a7114da095c539410f8f3603aa059c0eb017e02e40598039007629b453c81b903ea07cc2738291022e1c02075c00d14ce2a1407589e702da0efc118828e81d7299c056804714d6043c07541438ee629da075c07304ea2a1453380ad017e050c53d80eb08be07d400e8031043e01da0a1c0bf02860aee23981f482db2a14533800d02ee02fc4f383bf051e032c0b68a8119b611bc28e807100d60c8c01c8a7b1a6e29b2147ca6b032229dc0c98a83031a29a405f82bb03ea07cc22f8275150a2fec29f85c3051d0aee5358191031a070c0e082ba82db05b4542445d997a302a0b6c9e7024616940b680390aae29b20b6c123001a08c4065817702da01ac0048ce682db0efc02b800d02ee032c1188bcd17fe29a4126819714ed01ce0238073033205b2039c0bf03e602b400e80730286044c4ed8076801b02b405f845d14ce14bc006855b03e6007438280728ab71174230452f88ba299c05680bf023a14f44f38073003a1e6c0f9445d8a5e11744f3853d001914be05680bf03e60074297811d00e6279c29ec3bf150914be05f81f908e629ec05f81f3003a02b400680770a9e29c40418177150a0e1c1238317008e156c535445d88ba117c0238a6b015a11cc5428a7b01d6043e08e812500f60ce454040eb815a2e6c53c8275008e29ac53f838705a6034c18c80eb061229dc2cf8197033e11bc65e810f1505117605680bf03ea07e400e803104ea01cc03b811d043d0c361c38a84843f011c535833917361e9c5408a7914f629fc1a0853d08b9003605f89e7001a337c033ca6d0023080c539400d93ce015c0bb845f08e62a1453d8387001a299c0cd8195033a063c53b8a69150629ac12684fd0102032c297400d950a11cc53d838713ce00341518a74801b29ec542845f02ee09d408685410b460c2c1868067001a0044110824d048e087c53b4575950204ac4f3804714d60494533819502d90efe1df812b95023324095818f14d50efe2ba83bf14d515d605f812314ce29d42ba8a6f051607e40f9847117b115d62e0812314ce0ecc53d80cb02ee015c0cd8a77049a06545348081182215642ce857513f20c3403486568aeb118c2c243bf8b82063c0c6819114ce29a453b83bf14de15d430345c187121694541819d199116961c3838914f6162e1d58a828b0b0ecc53d43bf824629ac02c83bf0aeb033453943bf832229dc1268193150613f41c4818d14d202040bb80bf189214c42c2858b095e117c0fc8ce904ea0efc538423184ea153c5388247010602fc0f981b914da00740fc8177015a08c403b8143062e29ec1c3855b8dbe034c53f423193ce184c1c3823081d705dc126838701d62884041800d14e20c3422f8ce88aaf279c06580bf037234dc66f8a7b08be2a141c38c6b196e29e22a6cb8914d1142e2a7808314e108c62398a7a843f1e0c53840db8b4a16cc2a0404781b629ec0238a8481b70ccc06d879e81e72a141be80d508be08e4061831101e6299c02c818703de29bc1278a7119c2170c25784fd15060eac1d141ef830e016413c81ff1822142c2ac800f03dd07fe004800b0ab503ce18985c08177299c0c48a83030229a422f8a73150a139406180bb016a0f1418981ff0e5629f4242855714da2e8c01980f308d507fe103861e8093117c54082390092014c4f38a6d1992033c19485d90a2e2fe410f8a71049e29bc0ff8574843f29b41038a730462087c10187ac85270b2c2cb854d05161ba4533425982f605f4533829314ed08ee11d821f04b11fc61bc837b14f613bc54147c7823a048c205c11b14cd) (ReplayFast.packedGroup 6 0x1182010c0af19be29b428f85730a2e158c00b810914ee0154533828b081200840be8a6a80ab145c2b1810914ee02bc66f8a6d0a3e15cc29b818700aa008606380af004207ec5c087f114e2331412b8a6a821302bc66f8a6d050e07ec5c081b1041229c2008c039018e004403740f18792005c08e8cc9182a29d2075c201047a033400b80090a361564038809f023a332413a811a819f03341cd40a594f200ec19482010ad229f429085b30a2e14dc19483c904020e2c5548c6314f2033c54183b914ce33240528c0b0a7232f2052c0a50302034c53440df95020c8c5fe869f14ee0a2c5338cc9030e1b7a013c13902360ed42e7402180ae2e0428c8a7114da020c122803917fd005e00b815d14d1005e0138021002e054c017801b11f603d2069c03b016615a41cc8a7d06ae34b2056c0cd03ae132453c409f840202b400281ea80b70e3c1c58a8307c629f200bca8514e6005c5378a7501e200b4145810b03ed005e06f80af0036005c100875513ce143453d4017819a027c06f80c301de29a404080d3005e0424541838901d6279c00b8a7b00b6117c199831480b7011c535805b019a305c2b9852314e209443058a76802f033423180170c7103ae04f805b01de29a404080d31822167460b8be901d629ec2318d47027d03ae04f80ef14d2020406980df018603c401780eb062e11aa075cc4509b2117c01d80ea8213043c02d80cd013e037c0778a690102034c60b857317d2044c53b810913ce011c3058a6a8213027c02d80ef14d202040698c11077229ec084874c8227094453881b7027e045a04fc0df01de29a4069809f030a05e40c18a8314d629dc0238253150a279c5398a6f04020ee453d861902130c8c22c40df81de29a409b8a7b01be061438e40df804e00840048125018a037c5358cc5150a29cc1be812b018e044c53b810914de03bc53480810266078206fca85021e037a099c13714f604940778a69010203c4069802f08be0c541d98bad062e318c1998a81150629e453f807b13cd037e0778a6902f2020406980270042002409280c5018e0424537805b0a6216cc09b8a7b01e200bc06f845f062a2eb418b8a830c1a29fa06fc10914de016c0778a690102034c01380210012049406280c71892152c09b8a7b026629f409580f101be00bc2918a7102ae0f6c1aa848f06bd04de542812b004e00840048125018a031c0848a6f01de29a404080d308c60e1c09b8a6b02f22b946a44137818e011c66281490c32279a099ca850706009c0108009024a0314063810914de016c0778a69010203c406980df026e29ec5d68133150504de542810914de118c09580270042002409280c5018e042453780ef14d2034c06f837f026e2a0c0a1817914d6011c66281490a0e279a0a1c3bb0add04de02d808102670614624854b13f504ae092810914de03c4017812b14f611ac19981318e12279a095c10914de2a143aa8a72824b04940598a7e824b044c53b812514ea0a24098412586ea0424537805b01de29a404080d3182e170c542812507160e3453d84630a2a0092092c0ef14d202040698375021229bc02d8c490a962a14608859d01be29f44fd8a83071e29ec23182d707760c2208bc3b914f5044e07782bd01e20ad2087c0f101de0e241c38a83175a29ea084c79b0211042e27285b8821300b40f940d381a608e401681f301a62a14126814281a7034c53740db831604c41448a76819f0c5c20c837b0b661792053c189030a062c5338a6914ee029c08e8534814f00ec20c86e680f7015c20c837b0166165c2d6861100f60d5c5cb83db014d01de2778a83038607143778a81150a0704538824701060df40598031003a01dc18a84c9066629e44f3805717b20ef45338cc903122f840eb4077950a29c4058838b061e29f424c8485019e01dc4f340cf88320ca44b140c1824605ec00181a8817f0df41268c10815b080421d40a184ca04ca03dc0b314fa0d741bb839680e70c64607400d80f629fa004c177001a29bc53f80b300122a0c0ce819f0332299c53b8a69197a092413c808100e6088403dc37d150901ce0048a83033a299c03989e7008e29ac03d8a7b024a1ea2004c07313ce002418b8a7f016601ec53d800d14de05dc06080ad06f602fc08e8cd300ea29b400f831508be028406d40bf80e6279c0048317015a02fc2f38a66817f29fc1bd807313ce011c5358009062e02cc03d8a7b001a29bc05f819714ee092413c80cf08be2aa453e8085144102fe0068a6f017e034e11e8a72817f29a453f837b016606f2039c00914fe02cc03d8a7b001a29bc0608329064a2a0453c8c630756117c1d98a83150a299c11883bf049607bc0de8a77032e29a2004ca7f00120dec541807b14f61ea40068a6f14fe00241bd8a83033e29dc0ce8a67032629ac0cc8cbd00f629ec1bb8a7d016610840928c670a8216cc1ce83570b5d002653f80b302ee01cc05f8a6b0012279c0698a770336065c0cf8a67197a2a0c0848c0b0a8216cc3064109814229fc059807b14f600345378177015a04740928a810662334c53680db802e29ca069ca7f016601cc05080bf14d60034537805b02ee09240678a67033a1f0454140cf801a29bc53f80b3049207ba050ca7f016600345378081014229a40ca819714ce07bc53b4009817e29ac53f80b3001a29bc06780810002)) (q (ReplayFast.packedGroup 6 0x29ba010c02701620082009c013010629c46748a7508da139c0864013800e299c0c38027018e02bc02389e700ae165c60885170b3a29fc0098a7314f201dc1018a6d1a6e337c53d845f0159004e0038a67030e011c4f38057004e031c2cb8517016202ac054801714e6037453a8283051a004c5368021828a132453d401383721c02008c00703c613a46a54007800e29ec1d98a81008e279c008832914fd00460038a7b07722a0c1d98a81008e279c539802114de009c06380eb0b6229fc1bd84190735001e00385170b320044539802114de08f402389e7004e08045fc801714fe03741bc8307002607ac13a8c4d14e9004602389e7064229fa003c04713ce29cc0108a6f0402009c06380170012001c08d811d03e201c2003c04713ce29cc0108a6f0402009c06380ab0152005c13a84e9000e2a0c1d78a8106460044037807114da00ec0368ba30e0229e2003c23d008e279c1008027070a01240bf8a6b198a0524060809f000e2fb42af4049804e031c02389e700ae29fc19080488043005c00480210f36046a024cc4100020302010c027015e04540108a7b077a34ca010c115023a29cc01380c7015e011c4f380210a2e16a43c44021822a04745398027018e02bc02389e70b3229d409a89e314da080c2d4802108be0c34185402794e6033402a8a7b00b6009c1c780cb1505009e53f805514f6019402389e714e6009c5378201019a00240398a77198229c403d845f04862fe428b804907662a040788c428093011c4f38a73004e29bc1008a7f0012015453d806500e629dc6608a7100f6117c1218bf90a2e01dc53c831100b6299c0c0818914d22a0c04483ab018a012405d407b80b629fc02a8a7b008e279c539802714de0804066807b14ce062454183ab15023324194807118c6029203dca7f001a015453d802714de29cc02389e707660ee45408a830652106407585b1019d01ce02d805500e629ea02dca7f001a015453d806514e6009c537823d008e279c10080cd002e00240538a7100b629e401d832500ee136438885170a3e0214005845f17f216fc2b98a7d155207ac1c58275198229dc13c8a8514ea299c12d811b189a0b0c0a6405b814e29c40458a7f001a015453d806514e6009c537823d008e279c066805700120b7402d8c11010a29f41c58cc1018a29dc079805514f6021453e838b18c5016e0538a71011629fc02a8a7b00ca29cc004807b00b60c5466080c501e629da02dc559008e279c02b8a73019a00340138a6f047a015453d838b14fa021429485470402030c0538a71001202cc53b82c904ea0abc0f58a69001e016c0ab40b394e6009c537823d019a011c4f38057001a015453d838b14fa021429885c504020e3c54183810ae229fc54284fd0c16280c53a8a6b1502051c1ee40a7801a015453d8a73004e29bc11e804713ce08040668057010606dc2918ce11822117c2b3807b155229f41068a8480f7011c4f38a73004e29bc1008a7f0a3601dc53c805514f60c5c19580ea80ef00ec19287a280e7061c0c5872680db005c004811d02360a1453a405d84ea005c004811d020e102a02aca7f14e6009c537804713ce00d63968a84804f29cc066804713ce015c03b8239049e094c5428a7114ee020c53f837d004e29ec190811314da06e402e803508be12bc25584fd090a2a0c53e8cb70a4a01cc53c4035808e279c53980cd00ee08e4542824f14e2094c53b8a7f004e29ec190811314da0df404180090d3e01545358a7502aa037a013c02714fe01dc1278a71150a030c53980cd008e279c264847314f22aa40538a7c804f01dc5428a7314fe093c538808304a629dc11c80b5019a011c4f38317022629b4013803500da29ea01ac31706fa033402389e700f6117c34f80db0372018c02389e7002e00d401d803314f20bc40ef407b8212042a013ca7300ee08e41278a7114fe020c0368a7b021e009a036c04713ce11cc03d806d1505009e53c804713ce29cc53a80cd00ee2a141278a71062e044c5368a7f06fa015c18282d30676009c34f828b14ce11940594027808e279c02b80170012117c23685f5004e16740598a66822700e4101806f0a3e15cc11d410f808e279c1018a6d037232da06dc55509b101de03b8a7e8197032c53a407794e6011c4f3807714f6036c22f847108da2a1412081090216080c5368a7513c6043614184d08217033402389e7018200d4003803b007217d453c8a6d0b42116c0dc8573186e0772084c04713ce145c2cc879481b701dc53d8a73008e279c66f8a6d0072080c060851f0ae6082c542407788e601da065c0db0312299a060c3210f4502fe3e38a6a814f0e0c19282d480f70cb453c832f15020c5c02389e7014e01ea023c0470e1629aa056c379063230ca03bc077057501b61d5838f14e60ee42778a67199202b428b853700d902ce0598253049e29dc5388a85030e020c05f406d83ee07d413a8253021a061c53b405594e60914103808300aa0964065806300ae005c060820314ea29b414582930372299c1ba8109022601b40858a7900a6043a089c37500c6005c01a803b14f2043e21a84c914fa0dfc53d410985960422085c31d064e08c453d858b1501042628e85530dd1030602a825904ea29cc06680170ee629dc165810914ea0a2c146828314ce166c0608ce68213022464640558246) (q (ReplayFast.packedGroup 6 0x76414f4055802a1954367868300ca074c36481cf0cce1b6402a84a705821b4a032c0410d061b5400a865500ca018c02484e708ee1b243428aa701ce1b4a055c4f701c5017e0ec83d71ab10106151800d801a0f4c069400d80821a0c00686d5002a076402f8d4d13fa02e4055869880bf018402f83d502a102e60318061052a0af469140ab95c6073405e400d817202ac0d7800d00ca033a006c06100be048c0928151001a18d2092c0b9015606bc00a869900c2017c0a780f70daa137c16d868282470f5431e86d5002a1a6426f83c909d617e42bb812301ee33f4341412380c2017c0a585790c69039e21e8474817b018c02f861c80831afc35383d30d4e1aec26d80bd01720194030805f0676331c020847d08f60bac20886b10d6a31d458886b701ce1aa2090c219057101460288a4a823b327408dc4cf18f5045e0df8658822b269c20189ba822701fc0428a8c821f012c0ef410d888a084c249410b842a08ca084c02507e1041e3e481d103a62082079c8fb0e3d009e251825503a2009a078c0f11312129443b40f18946128442e40ed89c2100c5e240eb89aa191a06fc3cd025d03762d58033088a346a058c4a10161036e250806c81a707646ac40cf87aa1892066c07f0b11032e1c6829c818f2f5420640c5894608a2060c263088102fe26984d71191013e0278bce8177359c5af40b5820603f42ed40b384a607e2058c4d30a1235d42e984b91a2d02a61e5805b0b8e17242e885fb14ca345a052c025084500d647188e111a200d405480a5016102a647080350152228c46883cf0ed60f0c4488a630c8502c647080350152234464586010b96109401283f91952231a057cc2d046d02b62e884d307fa345c25084bf0b9902a645188d1034e2aca053c3ff158902962018c81118d01a66ba84eb097e347a01ac3ff11c6136c471803511c2238c4518543057a298c2748261056633a414b4049806e11fa01ac8d10d1a1a44347869308be11ec23b88af11c21f1446b83cb191617e42ff86010ba215842e5805b1176012427c8bc70ed601a405481e3014a0bac01a8d0b039a029a024c3cb191618042e58617024209345d98049084a349c30a40a9840a07340e880a78e1a2072052cac3074e0e8407e83ab0bb612d204fc4d3144d027623e803680f70f14076826880ef08640e5407386fa28f2036c1d300d901c626b84f30b9a15945b6858f08360b3a037c5430826105c691406d89ae056202cc4a303aa17442bb859280af016402b812c80d70f3c64540678796322a02ecbe3092d016e1fe892880ab005436a86050db101261e58391080a2eca023c04f184500ee28484bf089d00e625284a110c500d659e8456804f02742284021842a08d200bc4a1093625e2009c2ff074d00460e987f4801f326c1708490801b1754093400b842a125a004c033088a08641a48496800f00cc002c2f3074d000e02684348003000418d8a7280030034000800514de000c3b9804713ce2f7c0334003800a29bc0008003023a29d414382a08007000c00985170ac6001c533818114d200040028a6f14e60abc53887b9036a0822001c001000a29bc004800714ce009c063804713ce015c5ff80030072088453682750015001602389e7000a29b40d98027018e000400780110a2e2fe40f580170ac629cc1048a7103da001c5338009055e0ac40c08a68802f001453681b3001e004428b8bf903d6000401380c7008e279c02b805d0012165a008c00514da06cc02389e70072003c0038a67004e031c058806b00de048c53a8a6b198a01dc0608a7314f229ec0108c6308be350465d81fe800b003c0038a67004e02ac02389e7002e00440918a6b198a00d428b807714f200142af8be90b4600ec041808514e2193453e403b808e279c013800714ce048c5358cc51992031c6978a83075629ec1908c3f018100160078027000e299c02389e70022048c5358cc5006a145c03b8a7900a600144f08a74800b011c4f3807714f2009c05580a9002e06c4002803301820b7453d40358002011c4f3800714ce00440078027018e015c5fc80090b2e01740c08be50ead0046539800f0002001c5338027008e279c004801102f629ac66280130a4216cc01d803514f500ee013800714ce05ec5358cc503122a0c0c08a69001e02ac054804713ce005c010803b01a629e201dc05305ba00cc1db8ba28043009c0038a6702f629ac66281891506011c4f383290f51004e013800714ce05ec5358cc503122a0c063804713ce01c40a483290f5229ea008ca73000e299c023859113cd003e02381308013020c0408756800329cc008804713ce0004101820100aa29b40dc8a6e8003009c063804713ce015c0038a6714ee061c0008c110ab214ec0048a6f04f2016c0078d2a8013004402389e7001200e4536800b8372009c05781f2801300440038a6714ee061c02389e700ae009c06380010b2e145c0058a79015e005c0048bff0f8e29ac4f1802114d9002e02389e700760122000c01114ee001c5338027015e02ac00b8083010a00040058a7114fa004c53681bb0a1e29e402a80490a2e2fe402d89e314dd016e13c81ea80ab009c057804713ce08040f98a6e8093009c063804713ce005c004807700d6331405f40138022001c5338a77008e279c101801314de09e432840138a16004653b80110026) (ReplayFast.packedGroup 6 0x112462a847f00f2079c30f82ad02f1079e5618533017107961a38032825b017c09641e382062caa027c131009d0786299849303bb086401940ff81fe2caa098c031146d000e3168581000502e605c813080e70b44039855083b3135425181d5044d075e0e68468826708540cb40b9843204ca032c3490172019203bc26700ed00ee269803b097212dc678410784c21342034c3cb00d102c653081070a5501a625080b105da01a20e5ca610f6e14aa03bc44500ed05f627a817c81eb001407a41878dfa061c37a41c984c2057407d41c580660c4c1e341c3978e07243b241c1843200f2014c0290056111a0dfcaa9092906ee0dd87ea837b2c6c28241bb87f20ff43f441b989aa30c20dbc2fb074d06d6249849508860d320d7c6f7035d0176019834b00b906ce67b8062836312842518858835f262c2528878835b13cc27b89b4835300e44ba419f8942128c41b419d89aa193a0cdc2f706e5065e15986dd059101a625b8068832b05841a583f48327030c56440e781ce255c252884c82470eac091418789461bea0c2c2e906a200bc1a94179887a2b720a1c1430e860f2c39d414387a20f343fe4141828605020b7c61f027611fa0a0cb610cba291a05dc493092a02340304091817605040488a448287050c522831f1485050e19186268283359418c8a40825f191414d40e1830e25dc1fc898081bf1d841fd876280ab015416f83f4816f326409f8134815f0bac1b3403b89da17e42fd85d10075029e2188c75032603a2011cbc7004501ee67b86ac80ab19041f94023804601ec02a8779079e242a02ac02300f6137c1e483a300aa00d203dc0a700f6008c05786a10ee20f2c3ba40af814e01ec01183c90eee0e8c1d080af0eb501ee01180a707a20f3c03d86a111dd01ee01180a707a20f3c03d40af81ee0bac2eb407b920e23bc24d807b13d202dc48440a78046029c26f84ed0bf217441e480af0eca0f2c3af83a105f20bac17e8766815f137c27685f90aee0f2405740a78046137c27685f90aee029c1e783d107921a8445580af828233f2053c023079e137c27685f90aee17441e483a3074203dc1758cfd05fa2332011c023006a027401180a70fa613c42fc85d11222074c52f86ff098a03dc22982eb074d029e04c8023006a0274053802309be13ac2fc8577028617dc2bf80df015e029416189ce81bf202c3fd880102de1fba053c023014e02744a340a780461f6c26f84eb0bf215dc01a80a583a62ce2011c023014a1cd4053809d0eed029e06f875a814b026404e802301c204bc27886010b9617e42ee84f5014e037c0bc8915120e13e424e84db034e2b1447a83ff0149029e445888d112a069c26d86e3032a2224443810907fa029a0bcc4d30c52245448385cd00de0ff421482bd032e23d2097c4f10bf217742e884f509a61f4424d84310f260bf40e682eb0b9a06443e683fd0f9d038601180e1013a23aa070c7cb110a037e218849b03a61e4a057c4df16722f440fe88a880470274011403f8a9204bc2114023804602bc26f84eb0bee2e1c01f88db119a05e4381403f804602bc26f84eb0c0616542fb857f0bf215dc27a8b3919fa00fc04c814301be1f0c24e8b1d0f16262c1618bca81bf33642dd841f156e03840d287988047137c27585f90ba20bf417580af0bba15dc27a802313d20e9c04c80f7032a06140cd80df0ec208ac3af40df8c0214440d380df156e22ca0cdc8ab045622da0c2c7bd04561eea057c4df09d617e42e8857703360674057892b093a0612057c09b158602ba0c2c19d127e227c27a8184833b137c27585f90ba215dc0cd85dd093610c407482fd039a0bac0c882fd05d6137c4f4843109360674296822d113106763eb822b0fa9066e0cd87d9107a202444f419b81d206663d586db03a2203a0cbc12b0961065624d8b3508621a2c0c9c1cd05d60642011cae305d6112c01141138102044a01dc4d5007501ce1208072826728cc099419197e2086c1d4418f82ba00ca0c4cbc700f7139418883d300f62d9a0c3c3fb07fa266a069c0d3109a127c4b3418587fa1f0a0c1c4db0a010606674822e82fb127419f8b3282f7128424d898c829f053c13b417987fe100c64088c282ef0bbc096416f89b613cc139416d8942119a0b2c215169105663d787be82a30f4c1d240e382a2038c4b34157816a0e8a087c22f021e08ca0aac81900690546071849d12ad053e5bc8d50829b03f4019414b880632044244149812a0c0a070c11f01c1051e2018bf6828b0af450340f581ea004c01941439672073438640239182008a06ec43902dd003600680dc809f003402740f3801a03ca05ac00d01690176006805c827f00342ed4137801a18aa001c00d0005001e0068006826b00342fe4133801a1a1a098c00d035900f6006803c825f003421a412d801a121a095c00d02c9049e00688fa80670034019412580c231ea091cafb07ed039e25186c481c7128424d895881a7128c24d8850819f13cc27b895f02c213cc27a8971098212dc3f3897309da17e42bb811d10aa23f445940bd899e124a05cc2e706920abc24a4065842a35b40054009801a0c0c17381630011018e2688061801a2f8a02fc2f30741015612f80f70d29010625080aa802b28d4212400d801a0aac02f80150caa1a0c03281d30d9211dc02082610082018c0308055057a)))) (q (q (ReplayFast.packedGroup 6 0x29e0e980e707921d0c3a28c8b0bf217742e884db01a613e4032809d0e7a0f4c02e82a70212038c3a0822b014e1ce2071c09d00ca1cf406984f90e86039c1e9805d054e0424071873f1662042c39c40e78e86034c27c809d0e7a038c39f8c9304f5038e3a1809d00061cf2069c09d0e7a034c39c84a10e86027c3a240d380ca027439e87430c661cc404d80d301c603dc22686ff09360734010874081c71cdc3a1809d0e7a034c03286330e62329c38681a1039a335455382bd07c21d02069c743013a1cf403286330e62026c0cd814300b9030e6548c8102c2030c16f834f023a2962061cca501b502e613280fa811713940e240738116070202ec05d0fbe1f94067809d00961f9c60d85f902da1f8202ec7bb0fca00dc3f38c1b0bf217742e8804b0c661eb426d810b0fc6126c053404b92d2012c490896b0d8e1b3436584db183617dc3008603170e172c2ca805d06ae011c4ad896107f203e40e8809f178a034c29982bd058a01cc0d081e3017101764b584db0096033c4ab80e7167e0ff44b0404b81c61b344b48023054a085408b8133193a1b74061810509260434234804b0996110c092805d01de160a08bc0e312d2046c01140e384c225a40718165022d038e4b5896909b613b408b85f90bee0af42db8b871a7e054c4b080e312d6136c27685fb09a604bc04f895707f2011c4ad40e392ce25ac27c80e3008e256c0e883e9090603e2097c0ab04ee256a08bc96b0a8625841ff8c8103a1043e469810f025e233a087c45f113a235446983350bee2e1c087888b0e060ffc08b8023042a0b041f088cd032607a464081b4821f057c08780350936058a087c117042a045c086813b021d057e22f88d3066a17e42ee88d502be00d408b82c1119a075c5b8415f8866129c244815f0c09045e469881702d604bc467809d022e23320b5c4a302c70274466412f88ee000c4664117822e2dc2052c5770149037e155812e80cb019404e876680cb058c03280df0edd0196032876e82c71db40b580350862126c3b68023168a17e42fb85dd170e1dbc253816281bf1d1c3b684db01be05ea0b5c0030ed1037e3b68c1b0bf21d7427980df0ec2060c0f440df82da1d92032c76d0eba05ac03287610a860ffc64080df0942027c3b6406580ca150c3b184030ec9060e60d86030b2a17e427987470222060c3b080470ec60fe43b241838e8e0444130862f06ae037c0b08195029e014415c815981fa0772023c04701b504260e58158808f108c08483ef013a026c386804718590426032810882f700d422a873282d70af416184ad0eb5058e0c1848902bf0af449641598ea21d9c0e7873c825b058408e40eb88f200da06dccab0131031e46e80db01d6275c279894d02b221ec063820708fa27240ec8255100d031e0ac887b13ae26fc09689ad09ae036c07580c709e611f44e484a303aa182427d85b50afa1254136833d1561056606381578582055610a810d021d04d60658494825b031c0b0812d023a21ea096c0db025a11f44e4412d929a03ac26b89d709e6031c655898f094a13ec2be81d5167605540fa891681b7237406d887b006e27244eb84f3101a03ae06389bf03e20fe465589ac81b700dc4e480c713ae13cc46e88070216263c0f880da818f274c075898f093a07c44eb84f3137e02744e484d502da182430d85b502ae286c10389d3131e055c04c809d1392275c09a89ad02c204b408482b9057a0ffc13080c6826b26fc09a8d7313ed055e19e833f195226b2075c09913a6275c27989bf0e42027404d89c901d60fe44d6812b82c204ac1b882b9042207ba075c43101d5055626b8c0109f606842be89e51aa104d64c7840311ba135c4e9817b172612ec0a3412d93ae2534654827702c20cf448b82b707e60b0c2718207042a0ffc4e98bc50c36177404e8aa313910416107823280bb058c02e40b5849a0e2461d84fd02d502c62f780b10bda0d0c40f40b1900617b443b408789c609f41ef85ea8077097c1618ad2802f066436d889f039e20f2001c0030046139c5e38003010e02d417580b1027a005c0b08054802f13c42fc85d105fa18042e581bb0076128400b892f13061e344ca81a7035502d61d380b18006008c08180fd0d3607b2027ccef009d021e001808719ee2b0c01180b1026a0d142a240b1810e33dc0018023158604fc05a815f03ed021e043842d00f2055c05a83c9074e0bac058870d039a19ec27840b18792000c05884a30c6d02c61e4810505fa114c3d98034810f021c5618449000607a4060812d0792134409a825d04ca001401f80f709e217e42e8857704de00d40aa80e9016205641fc8116810f021c046836e800710f46af80028377010c34281ba8007187c0018a09020603f430f854f087a130c636803305c612d2001c47b089207a4636843d0c3e153c1d3800309ca11d43688b968323076c23e803703b503ae24d84d501d62a9c2f882eb039a17840c8417d87f605f20fcc4d713b907de1328a5483eb0af413b41f3913e069c3b341d192d6100c4ad416d89aa05b20acc1590f5e074440a41cb83961cc40e9874682ef0f4c0db817680a3040c02883a683e326fc1fe898e836f040c0db41ef958600f20e5c1d515dd070e0e183cf0ef902c60e580b083db098405b4199889206620f5c211123105de0bb83a08217026c08541e98046) (q (ReplayFast.packedGroup 6 0x2a6c545848f055e2a7c2688a97075a2a7427e8d5f03d21c5a034c07d00a60864019857704de03dc1d1800500c203d40898139091e0284154406180fa014c10c818e802715dc13780f7074e01f4029801301a60332009c05300fa0204042808306d22bcc24b815d00c1001612e826f01ee0014009812680cb068465340558102021437086eb07f60faa029c053008a015433b85df0bf6174c2788ac105f9015602980450046003c014867880a7014c04e870e80a7011402a85df0bf6306c276871709ba014a02ac045004601541b184e7010a020c03284770dc21274245842d020d0196022805506c603ac38b8a25010202142db80470dd627dc37c4055810a020c246809d0e2d014e23b8362809f011426d84ed00890126027809d0d660124340404f809e1ae4029809d0d65014e074871b0ced013e3578045013a1acc010800f0cca09840968c770d821aac15e8a528093074c329404580921ca434b870700a61bc41fc84f709ae013c33e80550b7a183c02286a300fe020c130872f08060b0410a8713026a128454a809b0dc9012634b870700a61bc41fc84f709ae01542de860f0936012202ac081010a27dc3974053809e19f4096872900a6163c2ee86770091014e02286a304ee0af435e8707029e2f2c080864a809f1a5c383804f0de21af4040808500fe020c397865f13ee09540e78224809f1a5c26b86bd043a0114351870701b609dc372872f057a12941fe84f3172a197a022c6970e0e01f4022867d009e0ff41fc86e50de2026c095404f810a020c027872914360122027c6bd025a1bc4027872e808b01fc04180450af615b40628048809f0b0c040808513ee3064049404d82c20654028815b01e5012604e8712808b202432f4043834e1b8a010c00b008612840078021008a212c176827b000621ba022c043001e00841fe804500d2208a022c045015220d46678854808b0ffc022814b10a901161fe80688087003c0f4800b10b2010c1ff8c8110ae100c42f4043801e07a4005882509be13b42fb8b87106e1c0c42f403b821e18a43d84021808a010c250800f178e002c4f4818900422d9c17580f704f621f441687530076206a022c0430942003c00589e903120bac13d883e808707a40078043009a20da021c1e9001e010c5e3800b0e96217c4128b67102603dc01d404383d2003c0268858804307a4007886f036209ec17589e8801f010c319802109460874087800311be178c175800f07f2036c46540438042128c10e84d300860114001872513220ff402485f90bf6026408880ab015a033c4d781b7032a05840398127057101265e38b430f490116021802100062702021cb75004222fc2f182ed05d627a44594021843a01e404c80210062110c0ca81771abe07a400184a3008a010c0e18a60808b13cc2518b7301c22032010c21d013201e4010810301fa00d603980a6804301e410e8099006a0e9c06184a3072a008201ac1e9001b2b0c0f7802d001900ae06183a68043043c45a809e80330dac1b98097009d003e04f800f119613dc6b487dc801f0e841e487dd09ea2ed401a400b809a00a45e3800f00160e9c0b9809b0032139406e83c1078e025416e80528033055c00583a7001e05cc04d8055114e0bac0148023018e12cc04a81bd011d002e01583a1009a2f1c0078051004203f407b8029006e0064154800b0046011402482dd0281002e00c806100160122015c00f023a2f1c007805101fa0e7c0268037003201242a4802101ee00a4011806508fe00ac272813f06260612032c12305520244022c065124a25cc4b288f1007622c2010c04500ea035c0b8400f801e05a411b810301fa02240468033009a00dc098400f874e00a4044804d001e008404a808b016f026c04681ee812b013401b408b8606014c668823680432f1c21c83a3074e0bac1548023141a001417a81bd004205d40c683dd003e00bc018808902c212cc208808b018e023e0ce80e28043023c0b38d390af201943c784a90f3a0ff426a8502801f0e9c026809d0216008400f82df001d00861d3804d0606014c668802080170b7c005408d985608da026c9e905f2006401482fb05de0f4c1d1817701fa049c1088049032e05a408240498066049c318402989d200a45d1809d19a2077a014cbc7013a098402684e9011a012401484d0809301244f481b705de2d9c07e803304c213a40e382b902d208d2046c049018234040bb4049809208ba029c149074d0126679804904c2346c2368053011a04dc04a8236811b13a408c8b5703ed014e0818cf309d202340298bd90299014e0298261016e346a046c2611a36014c04680b7855610aa046c2611a3610fc0c0405382060464679809d04c202dc23f404f811a0792026c2611a3605e42228443009e03ec1e9804d072608540df8053006603bc52b405380a60e9a026cbc702f213a4679804d01be018a026c04f074e013401040fb809e0e8a07cca1f0065013e2748d1b01fa10dc0278cf30206018a077cc9d042a058409a40df8232099401684e901be0a62073c1eb013102be2138b8b03420f240ba83a5011e02ba043c25f14ba0b0c6a981fd010d038e1728989134e27340be89d081a70574053c061092501960328037009501963c280d3014e0192069c787183617e42e8857700ca0e543a4867304da1dec2628c9f08a5) (ReplayFast.packedGroup 6 0x294c39e82bd039204040f380e71586001a009c011079631540014011813a1fdc007c00b0042003c04c8011002613e401d401384c20fe4002802b01fa040c27481b28023007c25080990902008400986030b2a11240078bc70046001400a8859107619b43a7801b003a0af416782cd0a8618140d181a5080e090400885c30956117c62a847e803b1a6c0f34015803e008c00280210d3602640078bc7089200540c3801d0eb1005600f8023000a008434d80990026180c2ca86010b96144413a800f002a067c422801d804e294a00ac3cf190e281c1b081a70086035411f801500ae062c200801c804700845e3844901b609dc0d8819f028a061a00fc021002617e40078bc709a6027c2e684f7000a09dc3ac8875028a211200bc94913a2002c4dd8025002e026400f898901e20ff401181a7178e1e82011c4f3059e3004180858c803f009400b8cab000a1c8c00f82cf0b1e16342db8b87178a12ec575863b07c9007e00f826109d226ec38a81a1034e1e840e480ff00c5007e4dd8913004a2f1c2f981a70f41005e15e82c31226098415a815302ba09dc00287230566005c4dd80250e2a13a40058bc70132018c3d08103027a028a00bc2cb0586244c13089bb004a13cc17288d9002e01043048d09177616d41e485e9118213a45e381c70c422f7407c4017802e0b0c48982610046007c0de402587fe320408a4023857a0b0c2568912802f283c43b400d80420006001800111d6227c49f83cb0016005c57140018006002c012800111b621e438c802309a626f41e5800d15c6180c2fd8595009a001402081af0446009c1664001804a0b0c017825f178e2b3c0068ab705b2144c2fb8603023e15fc000402f821e070c55b8bc703e5009600189150046241c1e580670c02172c48389150d3a2f1c026877700860012000c2d904be137c1408595156e0afc161861704fe04a41c4824102fe03443118000801b322c207400982c20016002800d005e087404e8025133201240068009005e087404e8025126a23fc161841f00e200e462a8bc70f0220443c8402f8016009404e8862804b003401080098016002200fc02508450026004848101310026005800d09b6027400f869b0132003c41c802f0072079c15e80c9178e0022017c00d001e20e4430869b002617e427984d302da173442b806f004f0af40f3401f8016003427984d30d3602744318935134a26646af8bc7088a110c3c8817703de069c1e7800301ca25d2006c00b003e2324006897b013a269c250886903aa06b45c281f9098a03dc0dc82eb05da0544001401f8966003600286f3013a269c00f810b10d2128c46481d5004e14cc0064027919224ec4cf84f3004d007e3798099016e0264018802f003e00fa013c90311da009c12f8a5d082e13fa024c815001e230a01cc1a90072128c42b4003800600a60058098800700dc02580490042012401b804f005201240258003002617dc5c38cab00f2079c15e8533158601cc68988551096213c07688488053012401b804f002617e402580cf0052211c0b6884a809f003c0254049809225744b283f9009e22c426b8261019e014c4298973006e100c02584a303aa183c5c285bd098e12f42f48c97028d014e014804f916223c44b9804912ba249402e808708062592024c00b0dae058404c8195008a014401e404584ce0482012c04701960092020c4f718b1009e05f89030dda232200ec2c70b0e0042009c01d0026007427684dd1836009c075801c804f11f44b6401d805213c427684dd1836006c1e5801d08f621f400789ca803b012c0078854803726f400788748003000460840118002305a004c83915322182002c9b511960014004863310d5002600480059352001423e895e8013004433780291209001600287f5136a13c42fc85d1002626a400489051196074c500805901d203dc43589b3095a24f415e867319aa01944be4009802626a43fa89b5000a13c400485f880270c5c01b4005978e0012004c0a5119500163cb83d11369000602280010bf213b426e836308ee001402280010bf2012427684b9183601fc38b80270cc1001602280010bf2306c33f8029000217e40228cfb000217e402786a4800302740008045000a1be438b8bc700d618fa002c045168a000c1b14001801600043318045001e02743444001800a000400580450bf616dc2bb856b09a601fc041809d1182002402a80c50cd20104335400980a601f41d38161032a040c07e8127024200ca002c0010016169c2b5808500fe020c175809d000a031433484a106ca0ff433840058b4e021403f86750dc212941b283fd0df10006000800b032100060298001003a006c17f8018800301f42bb800500a60004017805f068e110c17982e90762018a000c07d0b6e174402984810102021403f8013098a131c12f806900ea328c1d382eb05ee0024030800104d6114c54386eb055e0fb454980b51521018603483a7010202140308369155a09ac578407580fa014c0ac806980ea01f4034814c80eb01d40448369074d02260428083162e09ac55c407580fe020c547826b000101a6029807d005a11140f040138aee09bc07b8ca300fa001402983a3074e004c10c803300d20da403a806101ea04e41554075810202140ae8af680d301f40298577008a09bc07b83a3000a0204042807f00d2))) (q (ReplayFast.packedGroup 4 0x20340878025000a0004001802309ee044430d800d01da357c00340058016026400c807b0009001e00982c300290016004805100120014022814d01b1000e0058011004a0074001809d0002003c01183f909e601b4003402580160264561853318aa01cc0b7401d8016027400e40238016009404c400580460012012c079001200140228051004600f200cc3f907f60062002c3f50009008e1a58004802f10bc01040018002005a010c001018d007e00080b0803b0004078401b800222f200cc0011309005600088a4802700044494011800221ca007c0011105003600088e4800f000440f40038f6a000604e8007005201e4000821902ed0006003800f001a00a415181db0002000c05e82b3057202cc0c9815d02c201dc1f381b5066e0062007c155005100366af8001001e0574006400f8052001c007844304321a6c0db8032801f00a41308007057205740db80ba801b02e406f4007806e11fc000c00708ee003c23d8000800f09840bc8028800702740078805001e000c0028c950fb2000c002800d191617dc5c3800f0c2e1c0c15e82770fa1000e0068c8b0c02172c00780070fda0044201805b00061f6402183d90e790036008800f079e2f1c39e4007801e20140098c8b001e1f6430085cb18aa0034009800f0cb6004402380050086) (q (ReplayFast.packedGroup 2 0x26251810309ee203426a84f70a12174c20a860f0b7a003400d84031a2a02bc19e835918da005c0dc40078016026400380790012003c2668261024e10f430f8c6d042e0b8c60f400f801602640bc80078042002c04c8079000e002601680310069001e01280050002000c005802309ee01e404c803d0886) (ReplayFast.packedGroup 0 0x9d0006002c0008099004a0014003802309ee007c004880d021d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21841 : (runProg 6 (evenMask 217) (s21841,get4 s21841 0) p21841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h78 h84 h90 h93 h106 h107 h116 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u110 := (R u126 (R u106 (R u78 Z2393 78) 106) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u128 := (R u126 (R (R (R (R (R Z3210 u94 94) u110 110) u118 118) u122 122) u125 125) 126)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u119 := (R u128 (R u120 (R u116 Z2909 116) 120) 128)
  have u104 := (R u128 (R u120 (R u116 Z2921 116) 120) 128)
  have u88 := (R u128 (R u120 (R u116 Z2922 116) 120) 128)
  have good : Claims4 f s21841 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5179 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z976,Z6749,Z976,Z976⟩,Z2403,Z3863⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5309 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1365 u28 28),Z6897,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2719,(R (R Z4263 u90 90) u96 96)⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z5484,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u106 Z1758 106),Z7416,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R Z3233 u64 64),(R Z4658 u112 112)⟩,⟨⟨(R u7 Z716 7),(R Z5733 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u7 Z1992 7),Z3575,Z4843⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5207 u90 90) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,Z6780,Z1082,Z1082⟩,Z2472,Z3886⟩,⟨⟨(R u7 Z309 7),(R (R Z5347 u90 90) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z7003,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,(R u62 Z2789 62),(R Z4362 u124 124)⟩,⟨⟨Z548,(R Z5592 u96 96),Z548,Z548⟩,⟨Z1825,(R Z7557 u104 104),Z1825,Z1825⟩,Z3359,(R Z4704 u124 124)⟩,⟨⟨Z758,(R (R Z5822 u112 112) u127 127),Z758,Z758⟩,(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),Z3649,(R Z4892 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5243 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1139 7),(R Z6840 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 Z2548 121),Z4030⟩,⟨⟨(R u71 Z331 71),(R (R Z5390 u90 90) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1559,Z7145,Z1559,Z1559⟩,(R u57 Z2944 57),(R (R Z4467 u96 96) u127 127)⟩,⟨⟨Z588,(R (R Z5633 u96 96) u112 112),Z588,Z588⟩,⟨Z1894,(R (R Z7688 u28 28) u88 88),Z1894,Z1894⟩,Z3430,(R Z4764 u84 84)⟩,⟨⟨(R u65 Z849 65),(R (R Z5846 u112 112) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u107 (R Z2237 u105 105) 107),Z3754,(R (R (R Z5081 u84 84) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5285 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z6875 u104 104),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,Z2629,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨(R u1 Z389 1),(R (R Z5413 u90 90) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1695 65),(R Z7254 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3029 57),Z4531⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R Z5687 u112 112),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨Z1945,(R Z7750 u28 28),Z1945,Z1945⟩,Z3512,(R Z4788 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6011 u104 104),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2300,Z3806,(R (R Z5131 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5188 u84 84) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1044 u29 29),Z6757,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R Z2423 u43 43),Z3873⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5319 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1373,Z6920,Z1373,Z1373⟩,Z2741,(R Z4291 u90 90)⟩,⟨⟨Z514,(R Z5489 u112 112),Z514,Z514⟩,⟨Z1788,(R Z7449 u28 28),Z1788,Z1788⟩,Z3319,(R (R Z4668 u112 112) u124 124)⟩,⟨⟨(R u7 Z723 7),(R Z5741 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u7 Z1997 7),Z3612,Z4851⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5215 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1101 u30 30),(R Z6792 u119 119),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R Z2479 u64 64),(R Z3978 u84 84)⟩,⟨⟨(R u71 Z318 71),(R Z5355 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),Z7049,(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,Z2839,(R Z4426 u96 96)⟩,⟨⟨Z557,(R (R Z5601 u96 96) u112 112),Z557,Z557⟩,⟨Z1836,(R Z7591 u28 28),Z1836,Z1836⟩,Z3384,(R Z4715 u124 124)⟩,⟨⟨(R Z779 u14 14),(R Z5827 u127 127),(R Z779 u14 14),(R Z779 u14 14)⟩,(R (R (R u106 Z2188 106) u110 110) u122 122),Z3675,(R (R Z4903 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5250,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),(R Z6845 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2560,(R Z4042 u124 124)⟩,⟨⟨(R u7 Z337 7),(R (R Z5395 u90 90) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z7163 u104 104),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u57 Z2948 57),Z4490⟩,⟨⟨Z592,(R (R Z5641 u96 96) u124 124),Z592,Z592⟩,⟨Z1905,(R Z7714 u88 88),Z1905,Z1905⟩,Z3445,Z4772⟩,⟨⟨(R u65 Z856 65),(R Z5855 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2242,Z3760,(R (R (R Z5087 u84 84) u90 90) u127 127)⟩⟩,⟨⟨⟨Z161,(R Z5290 u124 124),Z161,Z161⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6885,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R Z2637 u52 52),Z4211⟩,⟨⟨(R u1 Z401 1),(R (R Z5436 u96 96) u112 112),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1706 u105 105),(R Z7267 u104 104),(R Z1706 u105 105),(R Z1706 u105 105)⟩,(R u121 (R u107 Z3060 107) 121),Z4626⟩,⟨⟨(R u78 Z683 78),(R Z5696 u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1957,(R (R Z7759 u28 28) u104 104),Z1957,Z1957⟩,Z3527,(R Z4794 u90 90)⟩,⟨⟨Z935,(R Z6726 u104 104),Z935,Z935⟩,Z2319,Z3823,(R Z5140 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5196 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1054 93),(R Z6763 u119 119),(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R (R Z2451 u112 112) u127 127),Z3877⟩,⟨⟨(R Z269 u14 14),(R Z5323 u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1381,Z6950,Z1381,Z1381⟩,(R (R (R Z2766 u118 118) u119 119) u125 125),(R Z4299 u90 90)⟩,⟨⟨Z522,Z5495,Z522,Z522⟩,⟨(R u107 Z1799 107),Z7470,(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z3337,(R Z4686 u124 124)⟩,⟨⟨(R u71 Z739 71),(R Z5746 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,Z2035,Z3616,Z4877⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5220 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1125 u88 88) u118 118),Z6811,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,(R u57 Z2512 57),Z3990⟩,⟨⟨(R u71 Z322 71),(R (R Z5361 u90 90) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u93 Z1490 93),Z7075,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u57 Z2933 57),(R Z4446 u96 96)⟩,⟨⟨Z578,(R (R Z5606 u96 96) u124 124),Z578,Z578⟩,⟨Z1853,(R (R Z7596 u28 28) u119 119),Z1853,Z1853⟩,Z3390,(R Z4751 u84 84)⟩,⟨⟨Z811,(R Z5833 u124 124),Z811,Z811⟩,(R u107 Z2223 107),Z3691,(R (R Z5066 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5254,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1169 71),(R Z6858 u104 104),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2582 u52 52),(R Z4131 u84 84)⟩,⟨⟨(R u7 Z342 7),(R (R Z5399 u90 90) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7192 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),Z4495⟩,⟨⟨Z597,(R (R Z5648 u96 96) u124 124),Z597,Z597⟩,⟨Z1921,(R Z7737 u28 28),Z1921,Z1921⟩,Z3471,Z4778⟩,⟨⟨Z877,(R (R Z5862 u124 124) u127 127),Z877,Z877⟩,Z2262,Z3776,(R Z5096 u84 84)⟩⟩,⟨⟨⟨Z166,(R Z5294 u112 112),Z166,Z166⟩,⟨(R Z1312 u28 28),Z6889,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u116 Z2648 116),(R Z4227 u112 112)⟩,⟨⟨(R u65 Z427 65),(R Z5452 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1741,Z7314,Z1741,Z1741⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z4643 u124 124)⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R Z5704 u127 127),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7798 u104 104),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3545,Z4801⟩,⟨⟨Z958,Z6735,Z958,Z958⟩,(R (R (R Z2342 u105 105) u110 110) u125 125),Z3833,(R (R Z5165 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5202 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1067 93),Z6772,(R u93 Z1067 93),(R u93 Z1067 93)⟩,Z2459,Z3881⟩,⟨⟨Z292,(R (R Z5341 u90 90) u96 96),Z292,Z292⟩,⟨Z1390,(R Z6994 u28 28),Z1390,Z1390⟩,(R (R Z2771 u119 119) u125 125),Z4322⟩,⟨⟨(R u107 Z535 107),(R Z5502 u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1819,(R (R Z7512 u28 28) u88 88),Z1819,Z1819⟩,Z3352,(R Z4692 u127 127)⟩,⟨⟨(R u71 Z746 71),(R Z5817 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z2053 u56 56),Z3642,(R Z4883 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5239 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,(R (R Z6829 u28 28) u88 88),Z1129,Z1129⟩,(R u121 Z2541 121),Z4018⟩,⟨⟨(R u71 Z327 71),(R Z5368 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z7112,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R u57 Z2939 57),(R Z4455 u96 96)⟩,⟨⟨Z582,(R Z5628 u96 96),Z582,Z582⟩,⟨(R u116 Z1864 116),Z7614,(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z3424,(R Z4757 u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z5839 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u107 Z2233 107),Z3737,(R (R (R Z5075 u84 84) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5261 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1205 u56 56),Z6865,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u116 Z2590 116),(R (R Z4162 u84 84) u112 112)⟩,⟨⟨(R u71 Z362 71),(R (R Z5406 u90 90) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u1 Z1674 1),(R Z7250 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z3018,(R Z4510 u127 127)⟩,⟨⟨(R u93 (R u78 Z628 78) 93),Z5659,(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨Z1925,(R (R Z7743 u28 28) u104 104),Z1925,Z1925⟩,Z3501,(R Z4783 u127 127)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5871 u124 124) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u106 Z2283 106),Z3789,(R (R Z5121 u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z5302 u127 127),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1358,Z6893,Z1358,Z1358⟩,(R u116 Z2695 116),Z4239⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z5462 u124 124),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u106 Z1752 106),Z7367,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u62 Z3191 62),(R Z4651 u112 112)⟩,⟨⟨(R u7 Z707 7),Z5728,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1984 7),(R Z7823 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3566,Z4809⟩,⟨⟨(R Z968 u84 84),Z6741,(R Z968 u84 84),(R Z968 u84 84)⟩,(R u62 Z2351 62),Z3859,(R (R Z5173 u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5181 u84 84) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z982,Z6751,Z982,Z982⟩,Z2404,Z3864⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5312 u124 124) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1369,Z6898,Z1369,Z1369⟩,Z2722,(R Z4266 u90 90)⟩,⟨⟨(R u106 (R u78 Z484 78) 106),(R Z5486 u124 124),(R u106 (R u78 Z484 78) 106),(R u106 (R u78 Z484 78) 106)⟩,⟨Z1761,(R Z7437 u88 88),Z1761,Z1761⟩,(R Z3234 u64 64),(R Z4659 u112 112)⟩,⟨⟨(R u7 Z719 7),(R Z5734 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u7 Z1993 7),Z3579,Z4845⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5210,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1089,(R Z6783 u28 28),Z1089,Z1089⟩,(R Z2475 u64 64),Z3895⟩,⟨⟨(R u7 Z314 7),(R (R Z5348 u90 90) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R Z7043 u28 28),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,(R u62 Z2790 62),(R Z4363 u124 124)⟩,⟨⟨Z551,(R Z5593 u96 96),Z551,Z551⟩,⟨Z1827,(R (R Z7578 u28 28) u88 88),Z1827,Z1827⟩,Z3372,(R Z4707 u127 127)⟩,⟨⟨Z764,Z5823,Z764,Z764⟩,(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),Z3651,(R Z4893 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5245 u96 96) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),(R Z6841 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2550 121),Z4031⟩,⟨⟨(R u71 Z332 71),(R Z5391 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1560,(R Z7147 u104 104),Z1560,Z1560⟩,(R u57 Z2945 57),Z4482⟩,⟨⟨Z589,(R (R (R Z5636 u96 96) u112 112) u124 124),Z589,Z589⟩,⟨Z1898,(R (R Z7690 u28 28) u88 88),Z1898,Z1898⟩,Z3434,(R (R Z4766 u84 84) u124 124)⟩,⟨⟨(R u65 Z851 65),(R (R Z5848 u112 112) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u107 (R Z2238 u105 105) 107),Z3756,(R (R Z5083 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5286,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z6877 u104 104) u119 119),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2632,(R Z4191 u90 90)⟩,⟨⟨(R u1 Z392 1),(R (R Z5414 u90 90) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1698 65),(R (R Z7256 u28 28) u119 119),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3031 57),Z4535⟩,⟨⟨(R u93 Z644 93),(R Z5689 u112 112),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1946,(R Z7751 u28 28),Z1946,Z1946⟩,Z3517,(R Z4791 u90 90)⟩,⟨⟨Z917,(R Z6609 u104 104),Z917,Z917⟩,Z2310,Z3809,(R Z5134 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5189 u84 84) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1046,(R Z6759 u104 104),Z1046,Z1046⟩,(R Z2426 u43 43),Z3874⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5320 u90 90) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1375,(R Z6922 u28 28),Z1375,Z1375⟩,Z2744,(R Z4295 u90 90)⟩,⟨⟨(R Z515 u43 43),(R Z5490 u112 112),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1790 u43 43),(R Z7450 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z3322,(R (R Z4670 u112 112) u127 127)⟩,⟨⟨(R u7 Z725 7),(R Z5742 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u71 Z2016 71),Z3613,Z4853⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5216,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1102 u30 30),(R Z6796 u28 28),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R Z2480 u64 64),Z3982⟩,⟨⟨(R u71 Z319 71),(R (R Z5356 u90 90) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),Z7050,(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,(R Z2848 u56 56),(R Z4439 u96 96)⟩,⟨⟨Z564,(R Z5602 u96 96),Z564,Z564⟩,⟨Z1846,(R (R Z7592 u28 28) u104 104),Z1846,Z1846⟩,Z3385,(R Z4716 u124 124)⟩,⟨⟨(R Z780 u14 14),Z5828,(R Z780 u14 14),(R Z780 u14 14)⟩,(R u107 Z2220 107),Z3677,(R (R Z5060 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5251 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),(R (R Z6847 u28 28) u119 119),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2570,(R Z4043 u124 124)⟩,⟨⟨(R u7 Z339 7),(R (R Z5396 u90 90) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1614,(R (R Z7166 u104 104) u119 119),Z1614,Z1614⟩,(R u121 Z2955 121),Z4491⟩,⟨⟨Z593,(R (R Z5642 u96 96) u127 127),Z593,Z593⟩,⟨Z1914,(R Z7733 u28 28),Z1914,Z1914⟩,Z3446,Z4773⟩,⟨⟨Z859,(R Z5856 u127 127),Z859,Z859⟩,Z2259,Z3762,(R (R Z5089 u84 84) u96 96)⟩⟩,⟨⟨⟨Z162,(R Z5291 u127 127),Z162,Z162⟩,⟨Z1296,Z6886,Z1296,Z1296⟩,(R u116 Z2642 116),Z4223⟩,⟨⟨(R u1 Z402 1),(R Z5437 u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1712,(R Z7273 u104 104),Z1712,Z1712⟩,(R (R Z3092 u52 52) u64 64),Z4627⟩,⟨⟨(R u78 Z689 78),(R Z5697 u127 127),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z7762 u28 28) u104 104) u119 119),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,Z3528,(R Z4795 u90 90)⟩,⟨⟨Z938,Z6731,Z938,Z938⟩,Z2320,Z3824,(R (R Z5141 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5197 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1056,Z6764,Z1056,Z1056⟩,Z2455,Z3878⟩,⟨⟨Z270,(R (R Z5325 u90 90) u124 124),Z270,Z270⟩,⟨Z1384,(R Z6958 u119 119),Z1384,Z1384⟩,(R (R (R Z2767 u118 118) u119 119) u125 125),(R Z4300 u90 90)⟩,⟨⟨(R u107 Z526 107),(R Z5497 u124 124),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u107 Z1805 107),(R Z7487 u119 119),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z3339,(R Z4687 u124 124)⟩,⟨⟨(R u71 Z740 71),(R Z5748 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,Z2041,Z3618,Z4879⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5221 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z6813 u104 104),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,(R u57 Z2518 57),(R Z3998 u96 96)⟩,⟨⟨(R u71 Z324 71),(R (R Z5362 u90 90) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z7077 u104 104),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R u57 Z2935 57),(R Z4447 u96 96)⟩,⟨⟨Z579,(R (R Z5625 u96 96) u112 112),Z579,Z579⟩,⟨(R u116 Z1854 116),Z7605,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3413,(R (R Z4752 u84 84) u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z5834 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u107 Z2224 107),Z3696,(R Z5069 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5256 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),(R Z6862 u119 119),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2584 u52 52),(R (R Z4139 u84 84) u96 96)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5401 u90 90) u112 112) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u1 Z1663 1),Z7195,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u62 (R u57 Z2966 57) 62),Z4498⟩,⟨⟨Z599,(R (R (R Z5652 u96 96) u124 124) u127 127),Z599,Z599⟩,⟨Z1922,(R Z7738 u28 28),Z1922,Z1922⟩,Z3472,Z4779⟩,⟨⟨Z879,(R Z5864 u124 124),Z879,Z879⟩,(R u107 (R u106 Z2270 106) 107),Z3778,(R Z5098 u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5296 u112 112) u124 124),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6890 u88 88),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u116 Z2649 116),(R Z4228 u112 112)⟩,⟨⟨(R u65 Z430 65),Z5456,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u106 Z1743 106),Z7337,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u62 (R u57 Z3125 57) 62),(R Z4644 u124 124)⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R (R Z5707 u124 124) u127 127),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z7799,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,Z3550,Z4805⟩,⟨⟨(R Z964 u84 84),(R Z6737 u88 88),(R Z964 u84 84),(R Z964 u84 84)⟩,(R (R (R Z2344 u105 105) u110 110) u125 125),Z3837,(R (R Z5170 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5203 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1072,(R Z6774 u104 104),Z1072,Z1072⟩,Z2461,Z3882⟩,⟨⟨(R u78 Z293 78),(R (R Z5344 u90 90) u96 96),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1391,(R Z6995 u28 28),Z1391,Z1391⟩,(R u62 Z2777 62),(R Z4342 u112 112)⟩,⟨⟨Z540,(R Z5504 u124 124),Z540,Z540⟩,⟨Z1820,(R Z7524 u28 28),Z1820,Z1820⟩,Z3353,Z4695⟩,⟨⟨(R u71 Z748 71),(R Z5818 u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z2055 u56 56),Z3644,(R Z4885 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5240 u96 96) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1132 7),(R Z6832 u88 88),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2542 121),(R Z4022 u112 112)⟩,⟨⟨(R u71 Z328 71),(R Z5369 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z7123 u88 88) u104 104),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u57 Z2940 57),(R (R Z4462 u96 96) u124 124)⟩,⟨⟨Z583,(R (R Z5630 u96 96) u124 124),Z583,Z583⟩,⟨(R Z1866 u104 104),(R Z7623 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z3425,(R (R Z4761 u84 84) u112 112)⟩,⟨⟨(R u65 Z843 65),(R (R Z5841 u112 112) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u107 Z2234 107),Z3738,(R (R Z5076 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5263,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1207 u56 56),Z6866,(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R u116 Z2602 116),(R Z4168 u84 84)⟩,⟨⟨(R u71 Z365 71),(R (R Z5407 u90 90) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u1 Z1675 1),(R Z7251 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u57 Z3019 57),Z4524⟩,⟨⟨(R u78 Z629 78),Z5681,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1928,(R Z7745 u28 28),Z1928,Z1928⟩,Z3503,(R Z4784 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5957,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2295,Z3801,(R (R Z5123 u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z5305 u124 124),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1361,Z6894,Z1361,Z1361⟩,(R u120 (R u116 Z2698 116) 120),(R Z4245 u124 124)⟩,⟨⟨(R u78 Z467 78),(R Z5463 u127 127),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u106 Z1753 106),Z7379,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z4652 u112 112)⟩,⟨⟨(R u7 Z710 7),(R Z5730 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1986 7),(R Z7824 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3568,Z4838⟩,⟨⟨Z969,(R Z6743 u104 104),Z969,Z969⟩,(R u62 Z2356 62),Z3860,(R (R Z5174 u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5182 u84 84) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z6754 u28 28),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,Z2409,Z3866⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5314 u90 90) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1370,(R Z6900 u119 119),Z1370,Z1370⟩,Z2735,(R (R Z4286 u90 90) u112 112)⟩,⟨⟨Z496,(R Z5487 u127 127),Z496,Z496⟩,⟨Z1765,(R Z7446 u28 28),Z1765,Z1765⟩,(R Z3235 u64 64),(R (R Z4666 u112 112) u124 124)⟩,⟨⟨(R u7 Z720 7),(R (R Z5736 u112 112) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u7 Z1995 7),Z3610,(R Z4847 u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5211,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1097 u30 30),Z6786,(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R Z2477 u64 64),Z3915⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5350 u90 90) u96 96) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),Z7046,(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,(R u62 Z2792 62),(R Z4367 u127 127)⟩,⟨⟨Z553,(R (R Z5596 u96 96) u124 124),Z553,Z553⟩,⟨Z1831,(R Z7588 u28 28),Z1831,Z1831⟩,Z3373,(R Z4708 u127 127)⟩,⟨⟨Z775,Z5824,Z775,Z775⟩,(R (R u106 (R Z2186 u105 105) 106) u122 122),Z3663,(R Z4897 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5246 u96 96) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1143 7),(R (R Z6843 u28 28) u104 104),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2551 121),Z4034⟩,⟨⟨(R u71 Z333 71),(R Z5392 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1563,(R Z7153 u104 104),Z1563,Z1563⟩,(R u57 Z2946 57),(R Z4486 u112 112)⟩,⟨⟨Z590,(R (R (R Z5637 u96 96) u112 112) u127 127),Z590,Z590⟩,⟨Z1902,(R (R (R Z7692 u28 28) u88 88) u104 104),Z1902,Z1902⟩,Z3437,(R (R Z4767 u84 84) u127 127)⟩,⟨⟨(R u65 Z853 65),(R (R Z5849 u112 112) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u107 (R Z2239 u105 105) 107),Z3757,(R (R Z5084 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5287,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1277 121),(R Z6882 u119 119),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2633,(R Z4203 u96 96)⟩,⟨⟨(R u1 Z395 1),(R (R (R Z5417 u90 90) u124 124) u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u65 Z1701 65),Z7262,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 (R u107 Z3058 107) 121),(R Z4547 u124 124)⟩,⟨⟨(R u78 Z679 78),(R (R Z5691 u112 112) u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1949,(R (R Z7753 u28 28) u119 119),Z1949,Z1949⟩,Z3519,(R (R Z4792 u90 90) u112 112)⟩,⟨⟨Z924,(R Z6611 u104 104),Z924,Z924⟩,Z2316,Z3821,(R (R Z5136 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5192 u84 84) u124 124) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1049 u29 29),Z6760,(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R u107 Z2438 107),Z3875⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5321 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1376,Z6926,Z1376,Z1376⟩,Z2745,(R Z4297 u90 90)⟩,⟨⟨(R Z518 u43 43),(R (R Z5492 u112 112) u124 124),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1791 u43 43),Z7461,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z3326,Z4675⟩,⟨⟨(R u71 Z733 71),Z5743,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u71 Z2018 71),Z3614,Z4855⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5217,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,(R Z6808 u28 28),Z1108,Z1108⟩,Z2507,(R Z3986 u90 90)⟩,⟨⟨(R u71 Z320 71),(R Z5358 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u93 Z1484 93),Z7062,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R Z2849 u56 56),(R (R Z4442 u96 96) u112 112)⟩,⟨⟨(R Z571 u28 28),(R Z5603 u96 96),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u116 Z1847 116),(R Z7593 u28 28),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z3386,(R (R Z4730 u124 124) u127 127)⟩,⟨⟨(R u78 Z795 78),(R Z5830 u124 124),(R u78 Z795 78),(R u78 Z795 78)⟩,(R u107 Z2221 107),Z3689,(R Z5061 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5252,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1149 7),Z6852,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2579,(R Z4046 u127 127)⟩,⟨⟨(R u7 Z340 7),(R (R Z5397 u90 90) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7179,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2957 121),Z4492⟩,⟨⟨Z594,(R (R Z5645 u96 96) u124 124),Z594,Z594⟩,⟨Z1919,(R Z7735 u28 28),Z1919,Z1919⟩,Z3469,Z4776⟩,⟨⟨Z864,(R Z5858 u124 124),Z864,Z864⟩,Z2260,Z3763,(R Z5091 u84 84)⟩⟩,⟨⟨⟨Z163,(R Z5292 u112 112),Z163,Z163⟩,⟨(R (R Z1310 u28 28) u30 30),Z6887,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u116 Z2643 116),(R Z4225 u112 112)⟩,⟨⟨(R u65 Z415 65),(R (R Z5442 u96 96) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1724,Z7274,Z1724,Z1724⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4631⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5701 u127 127),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z7767 u28 28) u119 119),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3531,(R (R Z4797 u90 90) u124 124)⟩,⟨⟨Z940,Z6732,Z940,Z940⟩,Z2321,Z3825,(R Z5142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5200 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1058 93),Z6766,(R u93 Z1058 93),(R u93 Z1058 93)⟩,Z2456,Z3879⟩,⟨⟨(R u78 Z290 78),(R (R Z5326 u90 90) u127 127),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1388,Z6979,Z1388,Z1388⟩,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R Z4306 u90 90) u124 124)⟩,⟨⟨(R u107 Z529 107),(R Z5498 u127 127),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1814,(R Z7491 u28 28),Z1814,Z1814⟩,Z3341,(R Z4688 u124 124)⟩,⟨⟨(R u71 Z742 71),(R Z5749 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2048,Z3619,(R Z4881 u124 124)⟩⟩,⟨⟨⟨Z35,(R Z5235 u96 96),Z35,Z35⟩,⟨(R (R Z1127 u94 94) u118 118),Z6814,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R u121 Z2535 121),Z4002⟩,⟨⟨(R u71 Z325 71),(R Z5365 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z7090 u104 104),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,(R u57 Z2936 57),(R Z4450 u96 96)⟩,⟨⟨Z580,(R Z5626 u96 96),Z580,Z580⟩,⟨Z1859,(R Z7607 u104 104),Z1859,Z1859⟩,Z3415,(R Z4753 u84 84)⟩,⟨⟨(R u1 Z817 1),(R (R Z5837 u124 124) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u107 Z2225 107),Z3733,(R (R Z5071 u84 84) u124 124)⟩⟩,⟨⟨⟨Z88,(R Z5257 u127 127),Z88,Z88⟩,⟨Z1193,Z6863,Z1193,Z1193⟩,Z2585,(R Z4142 u84 84)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5402 u90 90) u112 112) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1666 1),Z7220,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4506 u124 124)⟩,⟨⟨(R Z621 u14 14),Z5655,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1923,(R (R Z7740 u28 28) u119 119),Z1923,Z1923⟩,Z3498,Z4780⟩,⟨⟨Z882,(R Z5865 u127 127),Z882,Z882⟩,(R u107 (R u106 Z2272 106) 107),Z3780,(R (R Z5115 u84 84) u96 96)⟩⟩,⟨⟨⟨Z189,(R (R Z5297 u112 112) u127 127),Z189,Z189⟩,⟨Z1341,(R Z6891 u28 28),Z1341,Z1341⟩,(R Z2665 u119 119),Z4231⟩,⟨⟨(R Z436 u105 105),Z5458,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u106 Z1746 106),(R Z7355 u28 28),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4646 u127 127)⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z5726,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨Z1977,(R Z7808 u104 104),Z1977,Z1977⟩,Z3563,(R Z4806 u112 112)⟩,⟨⟨(R Z966 u84 84),(R Z6738 u28 28),(R Z966 u84 84),(R Z966 u84 84)⟩,(R (R (R Z2346 u105 105) u110 110) u125 125),Z3854,(R (R Z5171 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5204 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,Z6775,Z1076,Z1076⟩,Z2463,Z3883⟩,⟨⟨Z296,(R (R (R Z5345 u90 90) u96 96) u112 112),Z296,Z296⟩,⟨Z1392,(R Z6998 u28 28),Z1392,Z1392⟩,(R u62 Z2780 62),Z4348⟩,⟨⟨Z546,(R Z5505 u127 127),Z546,Z546⟩,⟨Z1822,(R (R Z7526 u28 28) u104 104),Z1822,Z1822⟩,Z3355,(R Z4702 u124 124)⟩,⟨⟨(R u71 Z749 71),(R Z5819 u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z2056 u56 56),Z3645,(R (R Z4887 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5241 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),(R (R Z6834 u88 88) u104 104),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2544 121),Z4026⟩,⟨⟨(R u71 Z329 71),(R (R Z5371 u90 90) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1553,(R Z7130 u28 28),Z1553,Z1553⟩,(R u57 Z2941 57),(R (R Z4463 u96 96) u124 124)⟩,⟨⟨Z584,(R (R Z5631 u96 96) u127 127),Z584,Z584⟩,⟨Z1871,(R Z7649 u28 28),Z1871,Z1871⟩,Z3427,(R Z4762 u84 84)⟩,⟨⟨(R u65 Z845 65),(R (R Z5842 u112 112) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u107 Z2235 107),Z3739,(R (R Z5077 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5266 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1235,(R Z6868 u119 119),Z1235,Z1235⟩,(R (R Z2611 u118 118) u122 122),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R (R Z386 u88 88) u104 104),(R (R Z5410 u90 90) u124 124),(R (R Z386 u88 88) u104 104),(R (R Z386 u88 88) u104 104)⟩,⟨(R u65 Z1689 65),(R (R Z7252 u28 28) u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z3020 57),(R Z4526 u112 112)⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R Z5685 u124 124),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨Z1931,(R (R Z7747 u28 28) u119 119),Z1931,Z1931⟩,Z3505,(R (R Z4786 u90 90) u96 96)⟩,⟨⟨(R Z913 u84 84),Z5959,(R Z913 u84 84),(R Z913 u84 84)⟩,Z2296,Z3803,(R (R (R Z5126 u84 84) u96 96) u127 127)⟩⟩,⟨⟨⟨Z194,(R Z5306 u127 127),Z194,Z194⟩,⟨(R Z1363 u28 28),Z6895,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u120 (R u116 Z2704 116) 120),(R Z4247 u124 124)⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z5481 u112 112),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u106 Z1755 106),(R Z7401 u28 28),(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z3231,(R Z4654 u112 112)⟩,⟨⟨(R u7 Z713 7),(R Z5731 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1987 7),(R (R Z7845 u104 104) u119 119),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3570,Z4841⟩,⟨⟨Z971,(R Z6747 u119 119),Z971,Z971⟩,(R u62 Z2362 62),Z3861,(R (R (R Z5176 u84 84) u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5185 u84 84) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,Z6756,Z1023,Z1023⟩,Z2415,Z3868⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5316 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1372,Z6918,Z1372,Z1372⟩,Z2740,(R (R Z4288 u90 90) u112 112)⟩,⟨⟨Z499,(R Z5488 u112 112),Z499,Z499⟩,⟨(R Z1787 u43 43),(R (R Z7448 u28 28) u104 104),(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z3318,(R (R Z4667 u112 112) u124 124)⟩,⟨⟨(R u7 Z722 7),(R (R Z5737 u112 112) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u7 Z1996 7),Z3611,(R Z4848 u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5214,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1098 u30 30),Z6789,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R Z2478 u64 64),(R Z3947 u112 112)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5351 u90 90) u96 96) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R Z7048 u104 104),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,Z2836,(R Z4422 u96 96)⟩,⟨⟨Z555,(R Z5600 u96 96),Z555,Z555⟩,⟨Z1833,(R Z7590 u28 28),Z1833,Z1833⟩,Z3382,(R Z4714 u124 124)⟩,⟨⟨Z777,(R Z5826 u124 124),Z777,Z777⟩,(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),Z3672,(R Z4899 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5247,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),(R Z6844 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2556,Z4036⟩,⟨⟨Z334,(R Z5393 u90 90),Z334,Z334⟩,⟨(R Z1579 u29 29),(R Z7158 u104 104),(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R u57 Z2947 57),Z4489⟩,⟨⟨Z591,(R Z5639 u96 96),Z591,Z591⟩,⟨Z1903,(R (R Z7713 u88 88) u104 104),Z1903,Z1903⟩,Z3443,(R Z4768 u90 90)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5852 u112 112) u124 124) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u107 (R Z2241 u105 105) 107),Z3759,(R (R (R Z5086 u84 84) u90 90) u124 124)⟩⟩,⟨⟨⟨Z160,Z5288,Z160,Z160⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6884,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R Z2635 u52 52),Z4206⟩,⟨⟨(R u1 Z398 1),(R Z5435 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1704 65),Z7265,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z3059 121),(R Z4624 u112 112)⟩,⟨⟨(R u78 Z680 78),Z5694,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1950,(R Z7756 u28 28),Z1950,Z1950⟩,Z3524,(R Z4793 u90 90)⟩,⟨⟨Z926,Z6713,Z926,Z926⟩,Z2318,Z3822,(R (R Z5137 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5195 u90 90) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u93 Z1051 93),Z6761,(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R u107 Z2440 107),Z3876⟩,⟨⟨Z247,(R Z5322 u90 90),Z247,Z247⟩,⟨Z1377,Z6947,Z1377,Z1377⟩,Z2764,(R Z4298 u90 90)⟩,⟨⟨(R Z519 u43 43),(R (R Z5493 u112 112) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u107 Z1796 107),(R Z7463 u104 104),(R u107 Z1796 107),(R u107 Z1796 107)⟩,Z3333,Z4679⟩,⟨⟨(R u71 Z736 71),(R Z5745 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u71 Z2021 71),Z3615,(R Z4857 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5218,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),Z6810,(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,(R u57 Z2509 57),(R Z3988 u90 90)⟩,⟨⟨(R u71 Z321 71),(R Z5359 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u93 Z1487 93),(R Z7072 u28 28),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2850 u56 56),(R (R Z4443 u96 96) u112 112)⟩,⟨⟨(R Z572 u28 28),(R Z5604 u96 96),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u116 Z1852 116),(R Z7594 u28 28),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z3388,(R (R Z4731 u124 124) u127 127)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5831 u127 127),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,(R u107 Z2222 107),Z3690,(R Z5065 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5253,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1167 71),Z6853,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2581 u52 52),(R Z4130 u84 84)⟩,⟨⟨(R u7 Z341 7),(R (R Z5398 u90 90) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7185,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2962 121),Z4494⟩,⟨⟨Z596,(R (R Z5646 u96 96) u127 127),Z596,Z596⟩,⟨Z1920,(R (R Z7736 u28 28) u104 104),Z1920,Z1920⟩,Z3470,(R Z4777 u112 112)⟩,⟨⟨Z875,(R Z5859 u127 127),Z875,Z875⟩,Z2261,Z3775,(R (R Z5095 u84 84) u112 112)⟩⟩,⟨⟨⟨Z164,(R Z5293 u112 112),Z164,Z164⟩,⟨(R (R Z1311 u28 28) u30 30),Z6888,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u116 Z2647 116),(R Z4226 u112 112)⟩,⟨⟨(R u65 Z424 65),(R Z5447 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u106 Z1740 106),(R Z7283 u104 104),(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R (R Z3094 u28 28) u64 64),(R Z4642 u124 124)⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R Z5703 u124 124),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z7778,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,Z3534,(R (R Z4798 u90 90) u127 127)⟩,⟨⟨Z943,Z6733,Z943,Z943⟩,Z2336,Z3830,(R Z5144 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5201 u90 90) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1064 93),Z6771,(R u93 Z1064 93),(R u93 Z1064 93)⟩,Z2458,Z3880⟩,⟨⟨(R u78 Z291 78),(R (R Z5340 u90 90) u96 96),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1389,(R Z6992 u28 28),Z1389,Z1389⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4307 u90 90) u124 124)⟩,⟨⟨Z531,(R Z5501 u124 124),Z531,Z531⟩,⟨Z1818,Z7506,Z1818,Z1818⟩,Z3351,(R Z4691 u127 127)⟩,⟨⟨(R u71 Z745 71),(R (R Z5752 u124 124) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2052,Z3620,(R Z4882 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5236 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z6815,(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,(R u121 Z2538 121),Z4006⟩,⟨⟨(R u71 Z326 71),(R (R Z5366 u90 90) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z7102 u104 104),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R u57 Z2938 57),(R Z4454 u96 96)⟩,⟨⟨Z581,(R Z5627 u96 96),Z581,Z581⟩,⟨(R u116 Z1860 116),(R Z7613 u104 104),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3422,(R (R Z4755 u84 84) u96 96)⟩,⟨⟨(R u1 Z823 1),(R Z5838 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u107 Z2232 107),Z3735,(R (R Z5072 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5260,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1203,(R Z6864 u104 104),Z1203,Z1203⟩,(R Z2586 u52 52),(R Z4146 u84 84)⟩,⟨⟨(R u71 Z361 71),(R Z5404 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u1 Z1672 1),(R Z7241 u88 88),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4508 u124 124)⟩,⟨⟨(R Z625 u29 29),Z5657,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1924,(R Z7741 u28 28),Z1924,Z1924⟩,Z3500,(R Z4782 u124 124)⟩,⟨⟨Z909,(R (R Z5868 u124 124) u127 127),Z909,Z909⟩,(R u107 Z2277 107),Z3783,(R (R Z5116 u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5301 u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1355,Z6892,Z1355,Z1355⟩,(R u120 (R u116 Z2693 116) 120),Z4235⟩,⟨⟨Z440,Z5460,Z440,Z440⟩,⟨(R u106 Z1749 106),(R Z7356 u28 28),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u62 (R u57 Z3130 57) 62),(R Z4650 u112 112)⟩,⟨⟨Z705,Z5727,Z705,Z705⟩,⟨(R u7 Z1981 7),(R Z7809 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3564,Z4807⟩,⟨⟨(R Z967 u84 84),Z6740,(R Z967 u84 84),(R Z967 u84 84)⟩,(R (R Z2347 u105 105) u125 125),Z3858,(R (R Z5172 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5206 u90 90) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,(R Z6778 u119 119),Z1077,Z1077⟩,Z2467,Z3884⟩,⟨⟨(R u7 Z304 7),(R (R Z5346 u90 90) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1393,(R (R Z7000 u28 28) u119 119),Z1393,Z1393⟩,(R u62 Z2781 62),Z4350⟩,⟨⟨Z547,(R (R Z5508 u124 124) u127 127),Z547,Z547⟩,⟨Z1823,Z7548,Z1823,Z1823⟩,Z3357,(R Z4703 u124 124)⟩,⟨⟨(R u71 Z751 71),(R (R Z5821 u112 112) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u106 Z2177 106),Z3647,Z4890⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5242 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1137 7),(R (R Z6838 u88 88) u119 119),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 Z2547 121),Z4027⟩,⟨⟨(R u71 Z330 71),(R (R Z5372 u90 90) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1558,(R (R Z7132 u28 28) u104 104),Z1558,Z1558⟩,(R u57 Z2942 57),(R (R Z4466 u96 96) u127 127)⟩,⟨⟨Z585,(R (R Z5632 u96 96) u112 112),Z585,Z585⟩,⟨Z1879,Z7669,Z1879,Z1879⟩,Z3428,(R Z4763 u84 84)⟩,⟨⟨(R u65 Z847 65),(R (R Z5845 u112 112) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u107 (R Z2236 u105 105) 107),Z3750,(R (R Z5080 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5267 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1239 57),(R Z6874 u104 104),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2613,(R (R Z4183 u84 84) u124 124)⟩,⟨⟨Z387,(R (R Z5411 u90 90) u127 127),Z387,Z387⟩,⟨(R u65 Z1692 65),(R Z7253 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z3022 57),(R Z4528 u112 112)⟩,⟨⟨(R u78 Z632 78),(R Z5686 u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1937,(R (R Z7749 u28 28) u104 104),Z1937,Z1937⟩,Z3506,(R Z4787 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6009 u104 104),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2297,Z3805,(R Z5127 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5308 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1364 u28 28),(R Z6896 u104 104),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R u116 (R Z2716 u84 84) 116) u124 124),(R Z4251 u127 127)⟩,⟨⟨(R u78 Z477 78),Z5482,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u106 Z1756 106),(R Z7413 u28 28),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R Z3232 u64 64),(R Z4655 u112 112)⟩,⟨⟨(R u7 Z714 7),(R Z5732 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u7 Z1990 7),Z3572,(R Z4842 u112 112)⟩,⟨⟨Z973,Z6748,Z973,Z973⟩,Z2401,Z3862,(R (R (R Z5177 u84 84) u112 112) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21841 ok21841)
