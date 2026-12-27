import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s37141 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3482023) (lf 108858631192646) (lf 90117)) (node (lf 12013887651) (lf 8043618180232095678508) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 137999044263958) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720846502) (lf 738667310608580620) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 13490135177) (lf 11543863340) (lf 13490135177) (lf 13490135177)) (node (lf 90068884532267569981440010) (lf 1117010367546572854) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13490512009) (lf 1130512369261789222) (lf 13490512009) (lf 13490512009)) (node (lf 2023603) (lf 909808494495481876) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 136354072715354) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 15034056780) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1130525565817438282) (lf 1728595) (lf 1728595)) (node (lf 3211535) (lf 84669375381530) (lf 3211535) (lf 3211535))) (node (node (lf 8043618171440365453450) (lf 963886878691082324) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 101717107974297) (lf 137997836271624) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832853205) (lf 765686710423339016) (lf 14832853205) (lf 14832853205)) (node (lf 3277119) (lf 7010555475006696325162) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1138823) (lf 16644136967) (lf 1138823) (lf 1138823)) (node (lf 11611185285) (lf 119858310889516) (lf 11611185285) (lf 11611185285)) (node (lf 125907840311491) (lf 1130491477735243802) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407411962027) (lf 7305766414088694906892) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 81000833945388945089052676) (lf 837769590141796359) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 16644489270) (lf 26941055131661) (lf 26941055131661)) (node (lf 129207314784459) (lf 1130534359763107882) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712130775) (lf 93464394285078) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516339626131) (lf 15436144742) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 128657088397396) (lf 12282405043) (lf 12282405043)) (node (lf 48933972369429) (lf 7231754255613330292744) (lf 48933972369429) (lf 48933972369429)) (node (lf 3195163) (lf 87967910264864) (lf 3195163) (lf 3195163))) (node (node (lf 103914386186381) (lf 1835160) (lf 103914386186381) (lf 103914386186381)) (node (lf 105016045559979) (lf 134699301928968) (lf 105016045559979) (lf 105016045559979)) (node (lf 15034212570) (lf 7453340364479616499720) (lf 15034212570) (lf 15034212570)) (node (lf 3162443) (lf 999892582073565226) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 117657945825366) (lf 1409392645) (lf 1409392645)) (node (lf 12282290339) (lf 1116994974249336884) (lf 12282290339) (lf 12282290339)) (node (lf 8412670172896167501956) (lf 1130494776672829472) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15906676909) (lf 6272586620770541846548) (lf 15906676909) (lf 15906676909))) (node (node (lf 385041) (lf 12482723851) (lf 385041) (lf 385041)) (node (lf 103915728511117) (lf 125356808634426) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980237) (lf 1130512370469748792) (lf 13758980237) (lf 13758980237)) (node (lf 2056381) (lf 1071965570347876374) (lf 2056381) (lf 2056381))) (node (node (lf 7822230218758660702340) (lf 1035913686403563548) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1387139475112755220) (lf 128657491050586) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 48934106488855) (lf 74773770190856) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227943) (lf 7010528451209908797478) (lf 3227943) (lf 3227943))) (node (node (lf 2214846487) (lf 98966515908636) (lf 2214846487) (lf 2214846487)) (node (lf 12685058221) (lf 1130496974353940492) (lf 12685058221) (lf 12685058221)) (node (lf 15504007363) (lf 999873891047030792) (lf 15504007363) (lf 15504007363)) (node (lf 3277145) (lf 891813887195267128) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1105927) (lf 136349911965724) (lf 1105927) (lf 1105927)) (node (lf 12416589961) (lf 1117019163505508404) (lf 12416589961) (lf 12416589961)) (node (lf 8486466154191170060422) (lf 1130500274499485732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407344877742) (lf 738671708655091732) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3288473613) (lf 963886877550231636) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 117661166649416) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 1103492972534120516) (lf 7449731143) (lf 7449731143)) (node (lf 3293443) (lf 7305676349792728727578) (lf 3293443) (lf 3293443))) (node (node (lf 101165808427144) (lf 12483493946) (lf 101165808427144) (lf 101165808427144)) (node (lf 93696104730989123407855654) (lf 128658162139236) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232909840411) (lf 738665111585325064) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244337) (lf 855775194571587622) (lf 3244337) (lf 3244337))) (node (node (lf 88521156264080) (lf 1117012564825030684) (lf 88521156264080) (lf 88521156264080)) (node (lf 516145) (lf 1130491477332590612) (lf 516145) (lf 516145)) (node (lf 9003074083391570215076) (lf 666609717644263436) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506533) (lf 999903577189843006) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 155659) (lf 3506547) (lf 1071965570348154950) (lf 155659)) (node (lf 29140078338083) (lf 1117002670293975084) (lf 29140078338083) (lf 29140078338083)) (node (lf 8338874188302428700867) (lf 138000118136854) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 747674509863337996) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 221195) (lf 918833285130780683) (lf 221195) (lf 221195)) (node (lf 129204227498147) (lf 1117012566569861174) (lf 129204227498147) (lf 129204227498147)) (node (lf 50033081294923) (lf 1130534359494672422) (lf 50033081294923) (lf 50033081294923)) (node (lf 1859795) (lf 999880488116797460) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 16644833419) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849709) (lf 1117021364139409484) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839151171) (lf 16442523736) (lf 5839151171) (lf 5839151171)) (node (lf 3326223) (lf 7305676353091263610912) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236557) (lf 136353670168660) (lf 18143888236557) (lf 18143888236557)) (node (lf 136901614297241) (lf 1103473177297993736) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101305037) (lf 7453277314084833198088) (lf 15101305037) (lf 15101305037)) (node (lf 3522881) (lf 828755795830571050) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1204363) (lf 94568200896523) (lf 1204363) (lf 1204363)) (node (lf 15369281669) (lf 125355869110316) (lf 15369281669) (lf 15369281669)) (node (lf 125908377215173) (lf 1130500273828397082) (lf 125908377215173) (lf 125908377215173)) (node (lf 9224444023324234498218) (lf 7453376395475658784780) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 95117487743109) (lf 136351656763446) (lf 95117487743109) (lf 95117487743109)) (node (lf 1351106279510458380) (lf 8633995063081749282874) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1053962173263995018) (lf 1130511270421233712) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16577650871) (lf 101160975794198) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339658901) (lf 136355146457194) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550856883) (lf 1117012568717344854) (lf 12550856883) (lf 12550856883)) (node (lf 1531270608053633044) (lf 5682263782215928414216) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3440925) (lf 7305703376888051138596) (lf 3440925) (lf 3440925))) (node (node (lf 121506840682645) (lf 1053968766843306086) (lf 121506840682645) (lf 121506840682645)) (node (lf 103916399583387) (lf 134699302060040) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101321377) (lf 882780299661443080) (lf 15101321377) (lf 15101321377)) (node (lf 3440973) (lf 855780692129726512) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4630683653) (lf 126454038847590) (lf 4630683653) (lf 4630683653)) (node (lf 15503646887) (lf 1117004869854134324) (lf 15503646887) (lf 15503646887)) (node (lf 56630151028807) (lf 1130507970812559392) (lf 56630151028807) (lf 56630151028807)) (node (lf 1648378493627318318) (lf 7231817312605183361044) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 647199) (lf 1026930675263766600) (lf 647199) (lf 647199)) (node (lf 6936768500368374268044) (lf 1080992565912485946) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832738501) (lf 134702523285560) (lf 14832738501) (lf 14832738501)) (node (lf 1941725) (lf 130849266401302) (lf 1941725) (lf 1941725))) (node (node (lf 10256777031044682629126) (lf 954857689203769388) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002857885867424759972) (lf 136354744500324) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 6789095448238279049224) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162411) (lf 6789194543922755797030) (lf 3162411) (lf 3162411))) (node (node (lf 4228112411) (lf 7527109337371195686940) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 1130507969470382092) (lf 1564735) (lf 1564735)) (node (lf 8634112179769926238370) (lf 5903624713299868942348) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473755) (lf 999900278654959672) (lf 3473755) (lf 3473755)))) (node (node (node (lf 581639) (lf 837764092583575559) (lf 581639) (lf 581639)) (node (lf 101166211170440) (lf 136355549446196) (lf 101166211170440) (lf 101166211170440)) (node (lf 48933166964805) (lf 1130514568150859812) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507124990128) (lf 765693306419363860) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 9731940489) (lf 1026937272333533268) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 1117018065336041544) (lf 7449600047) (lf 7449600047)) (node (lf 16175079629) (lf 134703328591940) (lf 16175079629) (lf 16175079629)) (node (lf 3178761) (lf 828746999737548826) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 981894680130830408) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015777091751) (lf 1080992568865276006) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558295504352788506) (lf 6789149491433807593480) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3473717) (lf 7305793449980110340134) (lf 3473717) (lf 3473717))) (node (node (lf 123156108083344) (lf 125354795368476) (lf 123156108083344) (lf 123156108083344)) (node (lf 401441) (lf 1103478675661520916) (lf 401441) (lf 401441)) (node (lf 61029942616103) (lf 6272586616372495335436) (lf 61029942616103) (lf 61029942616103)) (node (lf 3228009) (lf 1071961172301643838) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 548883) (lf 3187075) (lf 1071967769371410506) (lf 548883)) (node (lf 10773132750418740527108) (lf 8412670155297269645356) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042054213) (lf 134703328296982) (lf 55531042054213) (lf 55531042054213)) (node (lf 197919140249672) (lf 765688908372852748) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 1269899) (lf 1026919677798285323) (lf 1269899) (lf 1269899)) (node (lf 129205167022243) (lf 125356540198966) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829174300739) (lf 1130507971483648042) (lf 58829174300739) (lf 58829174300739)) (node (lf 2040053) (lf 999883785980035094) (lf 2040053) (lf 2040053))) (node (node (lf 1220629) (lf 136354743771236) (lf 1220629) (lf 1220629)) (node (lf 132503030833297) (lf 117661971955796) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916739) (lf 1130534363252768862) (lf 14295916739) (lf 14295916739)) (node (lf 3326229) (lf 828750298272432160) (lf 3326229) (lf 3326229))) (node (node (lf 1279039888305635340) (lf 1035945572240769110) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 16711622809) (lf 1103483072902791176) (lf 16711622809) (lf 16711622809)) (node (lf 14832738461) (lf 7231952413996934955016) (lf 14832738461) (lf 14832738461)) (node (lf 3227973) (lf 855777393594843178) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 100065759117323) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 1117021361991925804) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 1130512368456482842) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177963) (lf 909804097522712588) (lf 16175177963) (lf 16175177963))) (node (node (lf 112711552835717) (lf 954865384644313146) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915728511147) (lf 8634031091878768312378) (lf 103915728511147) (lf 103915728511147)) (node (lf 42336231399437) (lf 138000521166896) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905708437688) (lf 999903577189629974) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 117110136316053) (lf 1966091) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550824083) (lf 1117018066275565654) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269653364932) (lf 666607517547266056) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3178785) (lf 7305793448880598712356) (lf 3178785) (lf 3178785))) (node (node (lf 121506572181645) (lf 15704719466) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224227824150620029098) (lf 1103463281961631756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6913040483) (lf 8191246156226359771144) (lf 6913040483) (lf 6913040483)) (node (lf 3375445) (lf 909823887658270768) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074084997) (lf 16644243595) (lf 11074084997) (lf 11074084997)) (node (lf 12416508069) (lf 1117010367412355124) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821732469624815622) (lf 134700912541728) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507192090799) (lf 8781343814799604269076) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1187975) (lf 13422878792) (lf 1187975) (lf 1187975)) (node (lf 8707709974640019669132) (lf 1117004871196311624) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906480269) (lf 1130512370872401982) (lf 15906480269) (lf 15906480269)) (node (lf 3162371) (lf 7305631313796454940698) (lf 3162371) (lf 3162371))) (node (node (lf 88520954912905) (lf 900818891721736244) (lf 88520954912905) (lf 88520954912905)) (node (lf 9002857885867424645268) (lf 15705309290) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135254360342726) (lf 693629116385280008) (lf 135254360342726) (lf 135254360342726)) (node (lf 3309867) (lf 7305739406784581795878) (lf 3309867) (lf 3309867))) (node (node (lf 6375858207) (lf 8043681221830785957916) (lf 6375858207) (lf 6375858207)) (node (lf 105015844192430) (lf 1130514566540247052) (lf 105015844192430) (lf 105015844192430)) (node (lf 1603338648727339044) (lf 6493920523659648335884) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244383) (lf 882809986475393086) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1122313) (lf 981879286095626284) (lf 1122313) (lf 1122313)) (node (lf 32438747504683) (lf 8486340043499488362550) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933166964745) (lf 1130534359360454692) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023669) (lf 855765298966937620) (lf 2023669) (lf 2023669))) (node (node (lf 10805715081) (lf 981902375571374166) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 136355549610056) (lf 16040468655) (lf 16040468655)) (node (lf 15101141137) (lf 134703462678598) (lf 15101141137) (lf 15101141137)) (node (lf 3293449) (lf 8191210137324945391642) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897410068490) (lf 1053952274168889416) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651925158) (lf 16644882534) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066907) (lf 747672310840082440) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424567) (lf 891803992664358950) (lf 3424567) (lf 3424567))) (node (node (lf 2886000675) (lf 136355549249564) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 1103489670777962516) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526599) (lf 7453178237092054122508) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457387) (lf 999906875724726340) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1138821) (lf 10201653259) (lf 1071978764487688286) (lf 1138821)) (node (lf 15369281699) (lf 1117010366875484204) (lf 15369281699) (lf 15369281699)) (node (lf 97926681115941660810297348) (lf 138003608223766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1630363545429098538) (lf 7305739392490930634764) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 24740152582149) (lf 136351522545716) (lf 24740152582149) (lf 24740152582149)) (node (lf 8633913990596238000266) (lf 1117021362663014454) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99740291179273090748661770) (lf 138000118513706) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986798679) (lf 891803990382395414) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182981046450943836164) (lf 131956831477862) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3691421747) (lf 1117018066141347924) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 5903588682303826657288) (lf 14430134419) (lf 14430134419)) (node (lf 3277079) (lf 882793493800976416) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397517) (lf 1035947771264024666) (lf 88521223397517) (lf 88521223397517)) (node (lf 1414164371814629418) (lf 1103489669972656136) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1576312102153994270) (lf 8191183105831576469512) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3227975) (lf 891806190613872682) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 109961364430920) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 16644407340) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7822338331541218279556) (lf 134700510019610) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175177957) (lf 891794094777614356) (lf 16175177957) (lf 16175177957))) (node (node (lf 7527046280383705464964) (lf 1053944576446644282) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460059277) (lf 1117012566838296634) (lf 103915460059277) (lf 103915460059277)) (node (lf 182524098150412) (lf 1103486374658949176) (lf 182524098150412) (lf 182524098150412)) (node (lf 2056411) (lf 909835981346619414) (lf 2056411) (lf 2056411))) (node (node (lf 117110136283269) (lf 2031627) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339638464533) (lf 16644751446) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653250196) (lf 855758700152012808) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3195173) (lf 909817290588504100) (lf 3195173) (lf 3195173))) (node (node (lf 8117414157133615939724) (lf 6862963500321660567580) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9224227823600260169882) (lf 1103472078054785036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15772459235) (lf 909801898499457032) (lf 15772459235) (lf 15772459235)) (node (lf 3539285) (lf 7453340390867895566392) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221601413) (lf 963856091224653852) (lf 13221601413) (lf 13221601413)) (node (lf 12416508041) (lf 1053965470187470900) (lf 12416508041) (lf 12416508041)) (node (lf 127008023060679) (lf 1130494776941264932) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080995317913796782) (lf 7010483405318030360596) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 95667176423558) (lf 1035940073541779532) (lf 95667176423558) (lf 95667176423558)) (node (lf 3288719399) (lf 1117009269242888264) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 138001460822078) (lf 5302214727) (lf 5302214727)) (node (lf 3227907) (lf 6789149501329412243482) (lf 3227907) (lf 3227907))) (node (node (lf 828750302635262088) (lf 12080840756) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 31339772698647) (lf 8634112179761805312100) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549287205854937160) (lf 720650713075810312) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3506477) (lf 828753597881057318) (lf 3506477) (lf 3506477))) (node (node (lf 88521223381137) (lf 1117009266290098204) (lf 88521223381137) (lf 88521223381137)) (node (lf 105015844192430) (lf 137998105378828) (lf 105015844192430) (lf 105015844192430)) (node (lf 130307497435301) (lf 7305577262904345001996) (lf 130307497435301) (lf 130307497435301)) (node (lf 3514795) (lf 891817186803892286) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188989884648439812) (lf 1053936880133685292) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 58827831861283) (lf 1117002670965063734) (lf 58827831861283) (lf 58827831861283)) (node (lf 57729259970569) (lf 1130504672680280102) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007219) (lf 7453376399873705295892) (lf 2007219) (lf 2007219))) (node (node (lf 1319057) (lf 136353804247126) (lf 1319057) (lf 1319057)) (node (lf 12819226791) (lf 116561923440716) (lf 12819226791) (lf 12819226791)) (node (lf 123158994157712) (lf 138001997692998) (lf 123158994157712) (lf 123158994157712)) (node (lf 3244301) (lf 891797394520850458) (lf 3244301) (lf 3244301))) (node (node (lf 120409073868947) (lf 1035940074682630220) (lf 120409073868947) (lf 120409073868947)) (node (lf 1107989974220161190) (lf 1130480481410842632) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956933029609626) (lf 6789167505832317108232) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3473723) (lf 999890383050309670) (lf 3473723) (lf 3473723))) (node (node (lf 15235063971) (lf 8633886968994110799916) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 1130525562193559572) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941351) (lf 7010483400919983849484) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244399) (lf 8191264204709729747014) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 1071965570348023878) (lf 155653)) (node (lf 15235113123) (lf 8633913990591875072044) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 137999446966294) (lf 15235342531) (lf 15235342531)) (node (lf 1071983720075411622) (lf 8191093036038052151308) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7379382255801213173892) (lf 819754091852234763) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102816082665643) (lf 117659958689846) (lf 102816082665643) (lf 102816082665643)) (node (lf 13490495625) (lf 1130514568285077542) (lf 13490495625) (lf 13490495625)) (node (lf 2056419) (lf 909808495569223700) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 14630469643) (lf 1812127763) (lf 1812127763)) (node (lf 3288702993) (lf 1117018065604477004) (lf 3288702993) (lf 3288702993)) (node (lf 5839167571) (lf 138002266128458) (lf 5839167571) (lf 5839167571)) (node (lf 3244303) (lf 738678305724858400) (lf 3244303) (lf 3244303))) (node (node (lf 981886983751221386) (lf 123159530635348) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 136901614297269) (lf 1130488177992351752) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832853197) (lf 6789194527430081380360) (lf 14832853197) (lf 14832853197)) (node (lf 3309887) (lf 7305703380186586021930) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1204359) (lf 85772108619804) (lf 1204359) (lf 1204359)) (node (lf 15369347237) (lf 136354475638828) (lf 15369347237) (lf 15369347237)) (node (lf 125908377182403) (lf 1130493676758532122) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407411765419) (lf 855760900920426508) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81000834017446539126980612) (lf 837769595577647158) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 1080973874214535226) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314768067) (lf 1130504673351368752) (lf 129207314768067) (lf 129207314768067)) (node (lf 16712130743) (lf 96762929217558) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670547) (lf 15435874315) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550840499) (lf 136355549708372) (lf 12550840499) (lf 12550840499)) (node (lf 48933972254741) (lf 7305541231908302716936) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244315) (lf 6789149506826970382372) (lf 3244315) (lf 3244315))) (node (node (lf 121506572230797) (lf 131956697399396) (lf 121506572230797) (lf 121506572230797)) (node (lf 105016045559963) (lf 137997836812296) (lf 105016045559963) (lf 105016045559963)) (node (lf 15034212566) (lf 855758701897170952) (lf 15034212566) (lf 15034212566)) (node (lf 3195211) (lf 93465468403754) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 15033630855) (lf 2483134469) (lf 2483134469)) (node (lf 15503515811) (lf 102266661453876) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 1130496975696117792) (lf 1630279) (lf 1630279)) (node (lf 15906480301) (lf 6493947549655459119124) (lf 15906480301) (lf 15906480301))) (node (node (lf 647185) (lf 12483387450) (lf 647185) (lf 647185)) (node (lf 130304007577741) (lf 8634112156672061128762) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849541) (lf 1130514569493037112) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007277) (lf 111056580591638) (lf 2007277) (lf 2007277))) (node (node (lf 7822230220957683957892) (lf 136349912072220) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 99517816152213) (lf 136355549757530) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 5903651732698609958920) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260711) (lf 7305676356389798494246) (lf 3260711) (lf 3260711))) (node (node (lf 4228128799) (lf 8486322014807327686684) (lf 4228128799) (lf 4228128799)) (node (lf 12685058205) (lf 1103478675124649996) (lf 12685058205) (lf 12685058205)) (node (lf 15504007331) (lf 1071931485487693832) (lf 15504007331) (lf 15504007331)) (node (lf 3342681) (lf 891813888269008952) (lf 3342681) (lf 3342681)))) (node (node (node (lf 73735) (lf 10469212171) (lf 73735) (lf 73735)) (node (lf 828759099600830600) (lf 126455917625396) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1035945575462789254) (lf 1130504672546062372) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16175194349) (lf 8191093040436098662420) (lf 16175194349) (lf 16175194349))) (node (node (lf 2214731785) (lf 981901276059746388) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 1117012567777820744) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 1130514570298343492) (lf 7449862223) (lf 7449862223)) (node (lf 3318163) (lf 765696604954247194) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 918844285347528776) (lf 1269787) (lf 1269787)) (node (lf 93696104703966975552176150) (lf 136355549839460) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1558297154224275530) (lf 738665112659066888) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309873) (lf 8191210143922015158310) (lf 3309873) (lf 3309873))) (node (node (lf 1008894837687255184) (lf 136354475507740) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 516129) (lf 1103472078591655956) (lf 516129) (lf 516129)) (node (lf 1099008066820014244) (lf 8781316788803793485836) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3539301) (lf 104460584681534) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 286731) (lf 3539315) (lf 999910174259609674) (lf 286731)) (node (lf 55528894275619) (lf 109962706092076) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 138000520839190) (lf 1613893) (lf 1613893)) (node (lf 57731273498697) (lf 7010528436916257636364) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 352267) (lf 954862082686615563) (lf 352267) (lf 352267)) (node (lf 129205167038635) (lf 119858981978166) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829174317131) (lf 1103478677137915946) (lf 58829174317131) (lf 58829174317131)) (node (lf 1859763) (lf 855768595756695574) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 1835019) (lf 12013756563) (lf 12013756563)) (node (lf 16174686383) (lf 128656551526476) (lf 16174686383) (lf 16174686383)) (node (lf 5839151123) (lf 16845176920) (lf 5839151123) (lf 5839151123)) (node (lf 3178773) (lf 765699903489130528) (lf 3178773) (lf 3178773))) (node (node (lf 15944730714125) (lf 14228324436) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622745) (lf 1130494775062216712) (lf 12416622745) (lf 12416622745)) (node (lf 15101304989) (lf 792708307113869320) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 7231979454286396899370) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 94568201674796) (lf 1335435) (lf 1335435)) (node (lf 125906229502117) (lf 1117019162968637484) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853765) (lf 1130504671874973722) (lf 117111478853765) (lf 117111478853765)) (node (lf 9224444023324234301610) (lf 891789697939456012) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293082253) (lf 136351656796214) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351104630041640972) (lf 112162668904506) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8634058123378647646346) (lf 1130512369932877872) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1117028512710705334) (lf 891817184522125334) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 117108525703317) (lf 15704612970) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282388643) (lf 119861129461846) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522401300) (lf 5903624711100845686792) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3473693) (lf 792723700276658212) (lf 3473693) (lf 3473693))) (node (node (lf 103914654638221) (lf 131956831617126) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015911276715) (lf 137997836943368) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101304993) (lf 882780300735184904) (lf 15101304993) (lf 15101304993)) (node (lf 3457357) (lf 882802289893998640) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630814725) (lf 16107372679) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298467) (lf 112162266251316) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687899719) (lf 1103489671583268896) (lf 56630687899719) (lf 56630687899719)) (node (lf 13503516619794991923246) (lf 7305604288900155785236) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647215) (lf 1035937874518523976) (lf 647215) (lf 647215)) (node (lf 8707709976289488486564) (lf 128655343566906) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906480325) (lf 1130534360702631992) (lf 15906480325) (lf 15906480325)) (node (lf 1941693) (lf 6272613645666841002010) (lf 1941693) (lf 1941693))) (node (node (lf 10256777044238822162438) (lf 963864888458526764) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9002857885867424759956) (lf 15302656100) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951430) (lf 7010456377123196321800) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195179) (lf 792724799788285990) (lf 3195179) (lf 3195179))) (node (node (lf 6375596059) (lf 8043618171436002656284) (lf 6375596059) (lf 6375596059)) (node (lf 4228341815) (lf 1103489670241091596) (lf 4228341815) (lf 4228341815)) (node (lf 1876069) (lf 6051198665889813790732) (lf 1876069) (lf 1876069)) (node (lf 3490139) (lf 101162049798200) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122439) (lf 837764098019508268) (lf 1122439) (lf 1122439)) (node (lf 101166882275464) (lf 16107601972) (lf 101166882275464) (lf 101166882275464)) (node (lf 57729259987013) (lf 134701180977188) (lf 57729259987013) (lf 57729259987013)) (node (lf 811059) (lf 792714904183635988) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 136353670029396) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 125357748158536) (lf 11879702699) (lf 11879702699)) (node (lf 15101173905) (lf 138001863475268) (lf 15101173905) (lf 15101173905)) (node (lf 3211529) (lf 828747000811290650) (lf 3211529) (lf 3211529))) (node (node (lf 85231410240267290920763402) (lf 123158725328968) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642841255) (lf 1117021365884239974) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610379350219) (lf 7010510420318724866056) (lf 122610379350219) (lf 122610379350219)) (node (lf 3506485) (lf 7453376409769309945894) (lf 3506485) (lf 3506485))) (node (node (lf 1335331) (lf 1117019161894895644) (lf 1335331) (lf 1335331)) (node (lf 1441185969377509408) (lf 1130500273425743892) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 57731273252903) (lf 6789095450437302304780) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342697) (lf 891820484265033796) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 548899) (lf 3219847) (lf 122052770775128) (lf 548899)) (node (lf 10773348923200854310916) (lf 1117009267363840044) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042086981) (lf 134703462531094) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925227) (lf 7305703363693911605260) (lf 1925227) (lf 1925227))) (node (node (lf 1400971) (lf 1035926879402246196) (lf 1400971) (lf 1400971)) (node (lf 6862972516324592599178) (lf 8634112154473037873206) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829979639883) (lf 1130511270018580522) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007269) (lf 87966836064278) (lf 2007269) (lf 2007269))) (node (node (lf 46732801122323) (lf 136354743804004) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174686353) (lf 119860995244116) (lf 16174686353) (lf 16174686353)) (node (lf 14295916691) (lf 138004682096744) (lf 14295916691) (lf 14295916691)) (node (lf 3162391) (lf 828750299346173984) (lf 3162391) (lf 3162391))) (node (node (lf 1279038238836817932) (lf 1053959970750283862) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1116994424628740248) (lf 1130504670667014152) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1826911) (lf 7305739390291907379208) (lf 1826911) (lf 1826911)) (node (lf 3342661) (lf 7453367404769078444074) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597603) (lf 102264783036474) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 128654404042796) (lf 1368103) (lf 1368103)) (node (lf 125907840311429) (lf 1130514567479771162) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906726117) (lf 999876089399148556) (lf 15906726117) (lf 15906726117))) (node (node (lf 112711552966797) (lf 954865384912748602) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 1117009268303364154) (lf 97318390292621) (lf 97318390292621)) (node (lf 182524098199620) (lf 1130525564072607792) (lf 182524098199620) (lf 182524098199620)) (node (lf 136905708437688) (lf 104460584468502) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 99516339626117) (lf 1966219) (lf 99516339626117) (lf 99516339626117)) (node (lf 6863008549520194945170) (lf 1117019165787209814) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098999269653364884) (lf 666607518621007880) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3211553) (lf 8191237164420267802660) (lf 3211553) (lf 3211553))) (node (node (lf 6936696433977169445004) (lf 16644964504) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9224227824150620029082) (lf 1130484879725854732) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7181475939) (lf 891787499989942280) (lf 7181475939) (lf 7181475939)) (node (lf 3424597) (lf 999895880608448560) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221568645) (lf 1245195) (lf 13221568645) (lf 13221568645)) (node (lf 11208532105) (lf 1117012566435643444) (lf 11208532105) (lf 11208532105)) (node (lf 98531217821735768226848774) (lf 1130525562998865952) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132507192058031) (lf 6125039689778361270292) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433745) (lf 954875280248963148) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488437388) (lf 112163608428616) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793800333) (lf 1130514569895690302) (lf 121509793800333) (lf 121509793800333)) (node (lf 3187075) (lf 720660608680460314) (lf 3187075) (lf 3187075))) (node (node (lf 101715631349909) (lf 963869286505037876) (lf 101715631349909) (lf 101715631349909)) (node (lf 1499191) (lf 16644964576) (lf 1499191) (lf 1499191)) (node (lf 135254830145734) (lf 6493974564656153624584) (lf 135254830145734) (lf 135254830145734)) (node (lf 3375405) (lf 7453313359374526644262) (lf 3375405) (lf 3375405))) (node (node (lf 1318945) (lf 1117002669220233244) (lf 1318945) (lf 1318945)) (node (lf 12819316918) (lf 134699570364428) (lf 12819316918) (lf 12819316918)) (node (lf 1603336999258325028) (lf 6789068428839538032652) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277151) (lf 882809987549134910) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1188959098322862084) (lf 1035922481355735084) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 58827831877675) (lf 8633913996089433210934) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729259986953) (lf 1130496976098770982) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056437) (lf 7305793440084505690132) (lf 2056437) (lf 2056437))) (node (node (lf 11879456905) (lf 123159664713814) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 16107765832) (lf 11745452199) (lf 11745452199)) (node (lf 16174882961) (lf 138001997561926) (lf 16174882961) (lf 16174882961)) (node (lf 3326217) (lf 855768598575562778) (lf 3326217) (lf 3326217))) (node (node (lf 102814874558611) (lf 136352864862280) (lf 102814874558611) (lf 102814874558611)) (node (lf 1107989974287311026) (lf 16108044394) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 122610245001371) (lf 747672311913824264) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522871) (lf 909818390100131878) (lf 3522871) (lf 3522871))) (node (node (lf 11208532131) (lf 16107405340) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 1103490770289606676) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526567) (lf 693631314334793740) (lf 131407143526567) (lf 131407143526567)) (node (lf 3506539) (lf 107759119564868) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1204357) (lf 85771235328007) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 117659287601196) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111478853827) (lf 16845176854) (lf 117111478853827) (lf 117111478853827)) (node (lf 1630361895557480490) (lf 828739303156154380) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 42333143932933) (lf 136351522578484) (lf 42333143932933) (lf 42333143932933)) (node (lf 8633913991695749628042) (lf 128655075131446) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99740291233317385788735498) (lf 1130525563669954602) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986798647) (lf 909818389160312854) (lf 7986798647) (lf 7986798647))) (node (node (lf 86321931657363) (lf 131956831510630) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959857203) (lf 125358553464916) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 6493884492663606050824) (lf 14698569923) (lf 14698569923)) (node (lf 3293463) (lf 891800693055733792) (lf 3293463) (lf 3293463))) (node (node (lf 103914654638235) (lf 136354072821850) (lf 103914654638235) (lf 103914654638235)) (node (lf 1414164371814629402) (lf 1103490769484300296) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195735) (lf 828737105206640648) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260743) (lf 891806191687614506) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409359877) (lf 112160387686476) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 1008906384169156660) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412634141899923931268) (lf 137999044902938) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175177933) (lf 81369766215700) (lf 16175177933) (lf 16175177933))) (node (node (lf 7527046286980976582794) (lf 1053944576715079738) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739125901) (lf 119859250413626) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980293) (lf 1130507972423172152) (lf 13758980293) (lf 13758980293)) (node (lf 2056379) (lf 108857557303318) (lf 2056379) (lf 2056379))) (node (node (lf 6641530511650192507012) (lf 2031755) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1387139475112869924) (lf 15034171482) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1761367) (lf 891787497707847688) (lf 1761367) (lf 1761367)) (node (lf 3227941) (lf 999889283538681892) (lf 3227941) (lf 3227941))) (node (node (lf 8117414155484147122316) (lf 7379472334386467536924) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685107381) (lf 1130493675819008012) (lf 12685107381) (lf 12685107381)) (node (lf 15369789635) (lf 999873890375893000) (lf 15369789635) (lf 15369789635)) (node (lf 3490135) (lf 855785090176237624) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074183301) (lf 1026906486007955484) (lf 11074183301) (lf 11074183301)) (node (lf 12416589989) (lf 136354475704372) (lf 12416589989) (lf 12416589989)) (node (lf 127008023044291) (lf 1103475378200330276) (lf 127008023044291) (lf 127008023044291)) (node (lf 1080995317913796782) (lf 7305631310497920057364) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1187857) (lf 1053954470104891403) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 116561655005256) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 1130534361105285182) (lf 6375989323) (lf 6375989323)) (node (lf 3252619) (lf 7010510430214329516058) (lf 3252619) (lf 3252619))) (node (node (lf 87971199090824) (lf 136351656902710) (lf 87971199090824) (lf 87971199090824)) (node (lf 65424767508503) (lf 1080990369707769956) (lf 65424767508503) (lf 65424767508503)) (node (lf 1549287205854937160) (lf 720650714149552136) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3522861) (lf 8781478932684030279718) (lf 3522861) (lf 3522861))) (node (node (lf 123705863938201) (lf 116558702215196) (lf 123705863938201) (lf 123705863938201)) (node (lf 4228325425) (lf 1130534357749841932) (lf 4228325425) (lf 4228325425)) (node (lf 1099008066820260036) (lf 7453151215494289850380) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3375461) (lf 8781541996272953114686) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1188989885118226438) (lf 131952938418187) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 90067113590792198824411146) (lf 1117004869988352054) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57730333745161) (lf 1130507971215212582) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056439) (lf 891794095985967124) (lf 2056439) (lf 2056439))) (node (node (lf 1450129) (lf 136353804279894) (lf 1450129) (lf 1450129)) (node (lf 16040452263) (lf 117661435084876) (lf 16040452263) (lf 16040452263)) (node (lf 131955087179920) (lf 1130534361642156102) (lf 131955087179920) (lf 131955087179920)) (node (lf 3260685) (lf 891797395594592282) (lf 3260685) (lf 3260685))) (node (node (lf 837755303000948874) (lf 131955086786636) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1515577) (lf 1103463281693196296) (lf 1515577) (lf 1515577)) (node (lf 9224362949183415074970) (lf 7010528434717234380808) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3506491) (lf 91266445148198) (lf 3506491) (lf 3506491))) (node (node (lf 11476983971) (lf 98967589650476) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 134700107366420) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 7305631306099873546252) (lf 131407143297191) (lf 131407143297191)) (node (lf 3285391) (lf 909835983359918150) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 999907975907491910) (lf 286725)) (node (lf 8338730055520019054755) (lf 102266124582956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 137999715434518) (lf 14161633475) (lf 14161633475)) (node (lf 1108012517094375590) (lf 6789149493632830849036) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1138699) (lf 837768490630152203) (lf 1138699) (lf 1138699)) (node (lf 129204361732267) (lf 8486484158687564480566) (lf 129204361732267) (lf 129204361732267)) (node (lf 110514207752328) (lf 137999850078246) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056403) (lf 999880487445659668) (lf 2056403) (lf 2056403))) (node (node (lf 10403094675) (lf 14630871130) (lf 10403094675) (lf 10403094675)) (node (lf 1369121227842879504) (lf 125358016593996) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6107603027) (lf 1130534361910591562) (lf 6107603027) (lf 6107603027)) (node (lf 3260687) (lf 6789149504627947126816) (lf 3260687) (lf 3260687))) (node (node (lf 1286173) (lf 1035944472729141332) (lf 1286173) (lf 1286173)) (node (lf 12416639129) (lf 1130491476527284232) (lf 12416639129) (lf 12416639129)) (node (lf 14832853149) (lf 7010555456314998652936) (lf 14832853149) (lf 14832853149)) (node (lf 3350935) (lf 792726998811541546) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 85772108652572) (lf 1335431) (lf 1335431)) (node (lf 12148056197) (lf 15033794604) (lf 12148056197) (lf 12148056197)) (node (lf 117111747322053) (lf 1130494776270176282) (lf 117111747322053) (lf 117111747322053)) (node (lf 129207851638955) (lf 855760901994168332) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81000834017453136398098442) (lf 1035927978913873974) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055082509) (lf 109963645616186) (lf 26941055082509) (lf 26941055082509)) (node (lf 981896882577490058) (lf 1130507971886301232) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16577781975) (lf 855785088431357974) (lf 16577781975) (lf 16577781975))) (node (node (lf 117110136283283) (lf 15436177510) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 16107864148) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522516036) (lf 630578720528236552) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3277083) (lf 7010528450110397169700) (lf 3277083) (lf 3277083))) (node (node (lf 88521223348365) (lf 136354743910500) (lf 88521223348365) (lf 88521223348365)) (node (lf 103916399648939) (lf 1103503963624030216) (lf 103916399648939) (lf 103916399648939)) (node (lf 14967062742) (lf 855758702970912776) (lf 14967062742) (lf 14967062742)) (node (lf 3342667) (lf 7305739412282139934768) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630618117) (lf 15033630731) (lf 4630618117) (lf 4630618117)) (node (lf 12282355879) (lf 1117002670830846004) (lf 12282355879) (lf 12282355879)) (node (lf 47833655337027) (lf 1130500274231050272) (lf 47833655337027) (lf 47833655337027)) (node (lf 8855504637150434525356) (lf 6789095454835348815892) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 253963) (lf 918844284206678088) (lf 253963) (lf 253963)) (node (lf 103915460010125) (lf 1080990366889197626) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 134702523154488) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007261) (lf 122052099637270) (lf 2007261) (lf 2007261))) (node (node (lf 7822230220957885309060) (lf 10470227996) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103916265447573) (lf 16107913306) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 6125012661583527231496) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3309863) (lf 765703202024013862) (lf 3309863) (lf 3309863))) (node (node (lf 6375612447) (lf 1116992773615435804) (lf 6375612447) (lf 6375612447)) (node (lf 12684992669) (lf 1130500272888872972) (lf 12684992669) (lf 12684992669)) (node (lf 15772442819) (lf 666609712141336588) (lf 15772442819) (lf 15772442819)) (node (lf 3359067) (lf 8781541992974418231352) (lf 3359067) (lf 3359067)))) (node (node (node (lf 188423) (lf 810742494416699403) (lf 188423) (lf 188423)) (node (lf 101166882275492) (lf 1117021362528796724) (lf 101166882275492) (lf 101166882275492)) (node (lf 1035945575395639430) (lf 1130507971080994852) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194289) (lf 6789149498030877360148) (lf 16175194289) (lf 16175194289))) (node (node (lf 3288473609) (lf 981901276328181844) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 136354475868232) (lf 4228243495) (lf 4228243495)) (node (lf 15101173961) (lf 134703328460868) (lf 15101173961) (lf 15101173961)) (node (lf 3326211) (lf 792718202718519322) (lf 3326211) (lf 3326211))) (node (node (lf 50029725442067) (lf 954873082366558280) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015777091763) (lf 16107995236) (lf 105015777091763) (lf 105015777091763)) (node (lf 1558297154224275482) (lf 6272640657369000624136) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3375413) (lf 855775195645329446) (lf 3375413) (lf 3375413))) (node (node (lf 123156108116120) (lf 15033663516) (lf 123156108116120) (lf 123156108116120)) (node (lf 3825606689) (lf 1130494775867523092) (lf 3825606689) (lf 3825606689)) (node (lf 1892455) (lf 891789696731103244) (lf 1892455) (lf 1892455)) (node (lf 3359079) (lf 999903577860980798) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548875) (lf 3252619) (lf 111057654448202) (lf 548875)) (node (lf 55528894341157) (lf 1117004869317263404) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412161093) (lf 138001057775638) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621353597059760200) (lf 7305676342096147333132) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 614411) (lf 981883680853491723) (lf 614411) (lf 614411)) (node (lf 129204361715875) (lf 136354475720758) (lf 129204361715875) (lf 129204361715875)) (node (lf 50032947060803) (lf 1130500274902138922) (lf 50032947060803) (lf 50032947060803)) (node (lf 1728691) (lf 891797393312530454) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 1053967664244621323) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 16644669516) (lf 11879686289) (lf 11879686289)) (node (lf 14430150867) (lf 138004682096728) (lf 14430150867) (lf 14430150867)) (node (lf 3195157) (lf 792721501253402656) (lf 3195157) (lf 3195157))) (node (node (lf 18143888187405) (lf 981902376712224854) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622837) (lf 1130496974085505032) (lf 16711622837) (lf 16711622837)) (node (lf 14832804045) (lf 792708308187611144) (lf 14832804045) (lf 14832804045)) (node (lf 3178821) (lf 7305766430581369323562) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597579) (lf 98966248153140) (lf 1597579) (lf 1597579)) (node (lf 125905692565637) (lf 126455380754476) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907571875973) (lf 1130507970409906202) (lf 125907571875973) (lf 125907571875973)) (node (lf 9224435015574619766954) (lf 891789699013197836) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 112710479126669) (lf 12214255627) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351106279510409228) (lf 8043735281518988918842) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1053962173196812426) (lf 1130514568956166192) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712122612) (lf 909831583300042774) (lf 16712122612) (lf 16712122612))) (node (node (lf 99516071190661) (lf 16644964491) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282388627) (lf 136354475982934) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 7231790284410349322248) (lf 117112149942421) (lf 117112149942421)) (node (lf 3490077) (lf 828752497295687716) (lf 3490077) (lf 3490077))) (node (node (lf 121506840682637) (lf 15436284006) (lf 121506840682637) (lf 121506840682637)) (node (lf 105015911276699) (lf 1103512759717183496) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709958095008) (lf 7453376393276635529224) (lf 123709958095008) (lf 123709958095008)) (node (lf 3490125) (lf 891809489148756016) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9463472261) (lf 16107372555) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 1117009267900710964) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98530627489893313900199942) (lf 1130512368859136032) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1648378493358686254) (lf 7453178241490100633620) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 81605370723245044590002182) (lf 136352864723016) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707655931444491223180) (lf 16107651130) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758931085) (lf 1103489673596534846) (lf 13758931085) (lf 13758931085)) (node (lf 1810621) (lf 6789122479731647971354) (lf 1810621) (lf 1810621))) (node (node (lf 10256777044239291965446) (lf 131952939302956) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9002839869819446395028) (lf 136354878718054) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122060220809414) (lf 7305604282303086018568) (lf 122060220809414) (lf 122060220809414)) (node (lf 3244331) (lf 7010591501604692099110) (lf 3244331) (lf 3244331))) (node (node (lf 4228112407) (lf 8633913981795782049820) (lf 4228112407) (lf 4228112407)) (node (lf 11732412989545260630046) (lf 1103490769752735756) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 57731139018789) (lf 6124985642184786214924) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539291) (lf 1071957873766629432) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1368199) (lf 918828887084204043) (lf 1368199) (lf 1368199)) (node (lf 101166882259080) (lf 16644472884) (lf 101166882259080) (lf 101166882259080)) (node (lf 40136939708425) (lf 134701181108260) (lf 40136939708425) (lf 40136939708425)) (node (lf 679987) (lf 828743701202665492) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 136353670062164) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 1117019164847685704) (lf 11879702695) (lf 11879702695)) (node (lf 16174915729) (lf 1130534361507938372) (lf 16174915729) (lf 16174915729)) (node (lf 3227913) (lf 7305766421785276301338) (lf 3227913) (lf 3227913))) (node (node (lf 85232590831888008332066826) (lf 1026930676404617288) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322663) (lf 136355549855846) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510733439179) (lf 7305658325498614562824) (lf 121510733439179) (lf 121510733439179)) (node (lf 3522869) (lf 891803991590617126) (lf 3522869) (lf 3522869))) (node (node (lf 2617548835) (lf 1117021360918183964) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 1130504671472320532) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 7010456379322219577356) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359083) (lf 891820485338775620) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 1071978764487606360) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 116559775957036) (lf 11611185315) (lf 11611185315)) (node (lf 97926090784102505085681668) (lf 138001997414422) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030076604459) (lf 792710506137124876) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1663115) (lf 1053941275965161483) (lf 1663115) (lf 1663115)) (node (lf 8633859947400709554314) (lf 1117019163639726134) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 58829979607107) (lf 1130512369530224682) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007253) (lf 90165859352598) (lf 2007253) (lf 2007253))) (node (node (lf 46732801187861) (lf 15301640203) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080961229026328720) (lf 136354475966548) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698602707) (lf 5460866824533992112136) (lf 14698602707) (lf 14698602707)) (node (lf 3211543) (lf 855771896036704288) (lf 3211543) (lf 3211543))) (node (node (lf 1279039888305586188) (lf 136353804386390) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1531963) (lf 1103486371437723656) (lf 1531963) (lf 1531963)) (node (lf 52232909938767) (lf 7453313342881852227592) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162439) (lf 882798991359115306) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 102264782405643) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724199971) (lf 136355549380652) (lf 30239724199971) (lf 30239724199971)) (node (lf 125908377182341) (lf 137999044771866) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906726093) (lf 76972793987084) (lf 15906726093) (lf 15906726093))) (node (node (lf 6346382602072256233604) (lf 963872583899070522) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460059301) (lf 117660227125306) (lf 103915460059301) (lf 103915460059301)) (node (lf 182524098199564) (lf 138000521297968) (lf 182524098199564) (lf 182524098199564)) (node (lf 16712106168) (lf 891820483057057814) (lf 16712106168) (lf 16712106168))) (node (node (lf 117108525670533) (lf 2031623) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482805) (lf 126458199326806) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 792708304429301768) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244321) (lf 891802892078989348) (lf 3244321) (lf 3244321))) (node (node (lf 8117288054694580748428) (lf 1966232) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9224227824150619963546) (lf 1130488178260787212) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7181492323) (lf 8781541966586139164680) (lf 7181492323) (lf 7181492323)) (node (lf 3473749) (lf 96764003287088) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10000375941) (lf 1245323) (lf 10000375941) (lf 10000375941)) (node (lf 12416589991) (lf 119858847760436) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821735768159698950) (lf 137999447556128) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411994799) (lf 6272613642368306118676) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433739) (lf 1026932874287022156) (lf 1433739) (lf 1433739)) (node (lf 1433647) (lf 8412670170690432434248) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 1130525565012131902) (lf 130305886822541) (lf 130305886822541)) (node (lf 3195139) (lf 7305649328194964455450) (lf 3195139) (lf 3195139))) (node (node (lf 101715094446217) (lf 1035926880543096884) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638441930791) (lf 1966304) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108007568553951430) (lf 6789122469836043321352) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3440941) (lf 828753596807315494) (lf 3440941) (lf 3440941))) (node (node (lf 2214830097) (lf 1117004868243521564) (lf 2214830097) (lf 2214830097)) (node (lf 12819316910) (lf 1130525561656688652) (lf 12819316910) (lf 12819316910)) (node (lf 1603338648727093284) (lf 7010429357724455305228) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3318163) (lf 891817185730150462) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 1035922481624170540) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 32438747488291) (lf 1116994974383554614) (lf 32438747488291) (lf 32438747488291)) (node (lf 57730333745221) (lf 1130500274633703462) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007267) (lf 882786896731209748) (lf 2007267) (lf 2007267))) (node (node (lf 1187977) (lf 1035945571099918422) (lf 1187977) (lf 1187977)) (node (lf 12819226795) (lf 16644636744) (lf 12819226795) (lf 12819226795)) (node (lf 16175079569) (lf 1130525565549002822) (lf 16175079569) (lf 16175079569)) (node (lf 3178765) (lf 7305793443383040573466) (lf 3178765) (lf 3178765))) (node (node (lf 120407060603027) (lf 13423018056) (lf 120407060603027) (lf 120407060603027)) (node (lf 1107986675685277862) (lf 16644915306) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956933029675210) (lf 8781397851398063046664) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3359035) (lf 909818391173873702) (lf 3359035) (lf 3359035))) (node (node (lf 11476967587) (lf 16644276252) (lf 11476967587) (lf 11476967587)) (node (lf 6644392003) (lf 1130514567077117972) (lf 6644392003) (lf 6644392003)) (node (lf 127008828350631) (lf 6272613637970259607564) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539307) (lf 1071964470836527172) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1335429) (lf 117656804573195) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 8412697176895033917484) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907571876035) (lf 134706147213334) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407546245347) (lf 828739304229896204) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 42334217805837) (lf 12080021515) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 136355549462582) (lf 1417261) (lf 1417261)) (node (lf 120410282221763) (lf 134701583761450) (lf 120410282221763) (lf 120410282221763)) (node (lf 7986667575) (lf 91265370996758) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516071190675) (lf 136354877988966) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959873587) (lf 1117019165652992084) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 6789032397843495747592) (lf 14698569875) (lf 14698569875)) (node (lf 3326231) (lf 891800694129475616) (lf 3326231) (lf 3326231))) (node (node (lf 86322065875085) (lf 14630977626) (lf 86322065875085) (lf 86322065875085)) (node (lf 1414164371814563866) (lf 1130512367248523272) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123160269373654) (lf 7231979435594699227144) (lf 123160269373654) (lf 123160269373654)) (node (lf 3293511) (lf 8781541985277836836906) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 116558434197588) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 100067638165556) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8412670170696942895236) (lf 1130534358689366042) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175177901) (lf 81370839957524) (lf 16175177901) (lf 16175177901))) (node (node (lf 7527046286980775231620) (lf 136351925231674) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915728511141) (lf 15033909306) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832738507) (lf 1103489673193881656) (lf 14832738507) (lf 14832738507)) (node (lf 2056429) (lf 999907975236206614) (lf 2056429) (lf 2056429))) (node (node (lf 7822122132367603810436) (lf 900805697582202908) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1387139475112869908) (lf 126458467762266) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 52232775721031) (lf 909801896485765128) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162407) (lf 90166933520420) (lf 3162407) (lf 3162407))) (node (node (lf 8117414157133615890572) (lf 94568469331996) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685107373) (lf 1130494775330652172) (lf 12685107373) (lf 12685107373)) (node (lf 15369789603) (lf 74773770731528) (lf 15369789603) (lf 15369789603)) (node (lf 3178841) (lf 7305793459875714990136) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221666949) (lf 1035913685262712860) (lf 13221666949) (lf 13221666949)) (node (lf 11879620745) (lf 15033860148) (lf 11879620745) (lf 11879620745)) (node (lf 963880284776317062) (lf 1130496975964553252) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 131957436268718) (lf 720657310145576980) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1140957193) (lf 131955086163979) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 8043744296414825070664) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 1103490773510832196) (lf 7449731147) (lf 7449731147)) (node (lf 3260675) (lf 7305658335394219212826) (lf 3260675) (lf 3260675))) (node (node (lf 101165808427156) (lf 12215058486) (lf 101165808427156) (lf 101165808427156)) (node (lf 30239992635415) (lf 1117019166726733924) (lf 30239992635415) (lf 30239992635415)) (node (lf 189121973370952) (lf 6789140484234552836104) (lf 189121973370952) (lf 189121973370952)) (node (lf 3178801) (lf 7305766428382346068006) (lf 3178801) (lf 3178801))) (node (node (lf 123705863938193) (lf 1117010365801742364) (lf 123705863938193) (lf 123705863938193)) (node (lf 4228325409) (lf 137998641578004) (lf 4228325409) (lf 4228325409)) (node (lf 1099008066820260004) (lf 666609716570521612) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3424613) (lf 909831584239665214) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10268778629) (lf 136350985674796) (lf 10268778629) (lf 10268778629)) (node (lf 90068884478223274941366282) (lf 112162400469046) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490512069) (lf 1103489671985922086) (lf 13490512069) (lf 13490512069)) (node (lf 2023651) (lf 8191246162823429537812) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 14362001419) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 119860458373196) (lf 16040583343) (lf 16040583343)) (node (lf 131956429389968) (lf 134703731114058) (lf 131956429389968) (lf 131956429389968)) (node (lf 3293453) (lf 909811793030365210) (lf 3293453) (lf 3293453))) (node (node (lf 981870491076804746) (lf 136353133297740) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 3825655861) (lf 1130484879457419272) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956382669815962) (lf 7305676339897124077576) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522875) (lf 999890383721447462) (lf 3522875) (lf 3522875))) (node (node (lf 12013854883) (lf 8633895976193365557292) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 137998642249748) (lf 15235326147) (lf 15235326147)) (node (lf 135805189808295) (lf 720652912099065868) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309935) (lf 8781560015069509140550) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 548869) (lf 3424627) (lf 8781650087062056714310) (lf 548869)) (node (lf 1351717) (lf 8486403088396713525292) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 137999849668630) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720617126) (lf 7305658327697637818380) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 106507) (lf 900818886352863243) (lf 106507) (lf 106507)) (node (lf 102815948431523) (lf 8634058111277509328950) (lf 102815948431523) (lf 102815948431523)) (node (lf 1663051) (lf 1130525563401519142) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 81370840498196) (lf 2056371) (lf 2056371))) (node (node (lf 12013707411) (lf 16644833415) (lf 12013707411) (lf 12013707411)) (node (lf 11879702701) (lf 1117019165116121164) (lf 11879702701) (lf 11879702701)) (node (lf 6107619411) (lf 138003608223832) (lf 6107619411) (lf 6107619411)) (node (lf 3293455) (lf 747685504979615776) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236565) (lf 131955623657556) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622839) (lf 1130493675550572552) (lf 16711622839) (lf 16711622839)) (node (lf 15101305045) (lf 7305703361494888349704) (lf 15101305045) (lf 15101305045)) (node (lf 3375425) (lf 7010591503803715354666) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597575) (lf 94568201642028) (lf 1597575) (lf 1597575)) (node (lf 15369412773) (lf 1117018063456993324) (lf 15369412773) (lf 15369412773)) (node (lf 125907840344261) (lf 1130496975293464602) (lf 125907840344261) (lf 125907840344261)) (node (lf 9224444023324234498250) (lf 7305793435686459179020) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 81000834017453136196747268) (lf 1035927979182309430) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1351106279510458404) (lf 8043699252721969889338) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1053954476615417994) (lf 1103489672657010736) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577781943) (lf 909828284765110294) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321931657349) (lf 131957099675659) (lf 86321931657349) (lf 86321931657349)) (node (lf 12148170899) (lf 16644735060) (lf 12148170899) (lf 12148170899)) (node (lf 1531272257522515988) (lf 630578721601978376) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3375389) (lf 7305676355290286866468) (lf 3375389) (lf 3375389))) (node (node (lf 103914654638229) (lf 15302066276) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399648923) (lf 1130525561388253192) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101321437) (lf 7305793433487435923464) (lf 15101321437) (lf 15101321437)) (node (lf 3375437) (lf 828759094365454384) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2483200005) (lf 125354526933003) (lf 2483200005) (lf 2483200005)) (node (lf 15503581351) (lf 109963242962996) (lf 15503581351) (lf 15503581351)) (node (lf 47834058006599) (lf 1130504672277626912) (lf 47834058006599) (lf 47834058006599)) (node (lf 1957999) (lf 7010456383720266088468) (lf 1957999) (lf 1957999))) (node (node (lf 385055) (lf 123158725189704) (lf 385055) (lf 385055)) (node (lf 130303739076749) (lf 126456320278586) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849485) (lf 1130525564609478712) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007229) (lf 6980042774) (lf 2007229) (lf 2007229))) (node (node (lf 10256632915856606773254) (lf 900814493675225132) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 103915996881045) (lf 16644784218) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976631495) (lf 6493947543058389352456) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326247) (lf 8781415882289246978086) (lf 3326247) (lf 3326247))) (node (node (lf 2080595991) (lf 100066027552796) (lf 2080595991) (lf 2080595991)) (node (lf 851282596235411612) (lf 1130504670935449612) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 15772442787) (lf 5682263784414951669772) (lf 15772442787) (lf 15772442787)) (node (lf 3440987) (lf 909828285704781880) (lf 3440987) (lf 3440987)))) (node (node (node (lf 319495) (lf 819749699241558060) (lf 319495) (lf 319495)) (node (lf 96768164659336) (lf 128654940913716) (lf 96768164659336) (lf 96768164659336)) (node (lf 1646665) (lf 1103489671851704356) (lf 1646665) (lf 1646665)) (node (lf 16175177905) (lf 747678907909849108) (lf 16175177905) (lf 16175177905))) (node (node (lf 3288604689) (lf 123159530496084) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 15034024008) (lf 7449468967) (lf 7449468967)) (node (lf 16174915785) (lf 1130525565414785092) (lf 16174915785) (lf 16174915785)) (node (lf 3547567) (lf 7305739400187512029210) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 963880281621315656) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107957927) (lf 16644866148) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224209946) (lf 6494001586253917896712) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3424565) (lf 8781505954281794551846) (lf 3424565) (lf 3424565))) (node (node (lf 123156108116112) (lf 1117018062383251484) (lf 123156108116112) (lf 123156108116112)) (node (lf 466977) (lf 1130496974890811412) (lf 466977) (lf 466977)) (node (lf 61029942616135) (lf 76971719704588) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178857) (lf 8781650082664010203198) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 286739) (lf 3449251) (lf 1071967769371279434) (lf 286739)) (node (lf 55528894275589) (lf 112161729380396) (lf 55528894275589) (lf 55528894275589)) (node (lf 55530505183301) (lf 138001460477974) (lf 55530505183301) (lf 55530505183301)) (node (lf 197919140266056) (lf 7453250294686092181516) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 1155211) (lf 981883684142137396) (lf 1155211) (lf 1155211)) (node (lf 129205167055019) (lf 15033876534) (lf 129205167055019) (lf 129205167055019)) (node (lf 58829979623499) (lf 1130504672948715562) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224480056518695862450) (lf 84668301131798) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 945853788618653843) (lf 131956696973323) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 16174686381) (lf 1117010369559838804) (lf 16174686381) (lf 16174686381)) (node (lf 14698586323) (lf 138003608305758) (lf 14698586323) (lf 14698586323)) (node (lf 3227925) (lf 7305739403486046912544) (lf 3227925) (lf 3227925))) (node (node (lf 1279039888305635348) (lf 123159664853078) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 136901614280857) (lf 1130500272620437512) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832803997) (lf 7010591485112017682440) (lf 14832803997) (lf 14832803997)) (node (lf 3195205) (lf 7453340383171314171946) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 98966248185908) (lf 1335443) (lf 1335443)) (node (lf 125906229436549) (lf 1080992564972961836) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377247941) (lf 1130511268944838682) (lf 125908377247941) (lf 125908377247941)) (node (lf 9224444022773874507946) (lf 909804096448970764) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 112710479093893) (lf 12214951990) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292645) (lf 8412670162993851039802) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 134701986283568) (lf 1679437) (lf 1679437)) (node (lf 136905708437688) (lf 104459510726678) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 117108257235077) (lf 1966215) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550824099) (lf 15034138710) (lf 12550824099) (lf 12550824099)) (node (lf 121510330671253) (lf 7305577260705321746440) (lf 121510330671253) (lf 121510330671253)) (node (lf 3522845) (lf 855774095059959844) (lf 3522845) (lf 3522845))) (node (node (lf 103914386137229) (lf 136355146563690) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015911211163) (lf 1130534357481406472) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859683) (lf 891787498916200456) (lf 1859683) (lf 1859683)) (node (lf 3539277) (lf 891809490222497840) (lf 3539277) (lf 3539277)))) (node (node (node (lf 10000343173) (lf 16644243591) (lf 10000343173) (lf 10000343173)) (node (lf 11879637157) (lf 116560312827956) (lf 11879637157) (lf 11879637157)) (node (lf 98531217785703672605851654) (lf 1130514567882424352) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507192090855) (lf 693635712381304852) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1187979) (lf 136352864755784) (lf 1187979) (lf 1187979)) (node (lf 8707709976289488486540) (lf 16644522042) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14832738445) (lf 1130511271360757822) (lf 14832738445) (lf 14832738445)) (node (lf 1126034063100707004) (lf 7010483408616565243930) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 84023517546408279781031942) (lf 136350985814060) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857884217955877012) (lf 15436873830) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135254830145746) (lf 693629115311538184) (lf 135254830145746) (lf 135254830145746)) (node (lf 3260715) (lf 7231952430489609371686) (lf 3260715) (lf 3260715))) (node (node (lf 6375596055) (lf 1080966175619760156) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309487) (lf 1130512367516958732) (lf 105015911309487) (lf 105015911309487)) (node (lf 1603338648727339076) (lf 6272559594774731063308) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3211615) (lf 7305793463174249873470) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1630343) (lf 963864887317676076) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 8043618185729653817398) (lf 1400875) (lf 1400875)) (node (lf 57730333745223) (lf 137999715991588) (lf 57730333745223) (lf 57730333745223)) (node (lf 1666396739890462770) (lf 7231979442191768993812) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187981) (lf 14227767307) (lf 1187981) (lf 1187981)) (node (lf 12819243183) (lf 1117021363870974024) (lf 12819243183) (lf 12819243183)) (node (lf 16175079625) (lf 1130514570432561222) (lf 16175079625) (lf 16175079625)) (node (lf 3260681) (lf 855768597501820954) (lf 3260681) (lf 3260681))) (node (node (lf 85232590957989897477251082) (lf 1035937875659374664) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 855785096552530086) (lf 16108011622) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 121510733373595) (lf 7453232278088559411208) (lf 121510733373595) (lf 121510733373595)) (node (lf 3408183) (lf 8191246172719034187814) (lf 3408183) (lf 3408183))) (node (node (lf 2885984291) (lf 128653330300956) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 1130507970007253012) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 7305604284502109274124) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3441003) (lf 909834883848290372) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 130849266532440) (lf 1106053)) (node (lf 12148056227) (lf 8486466138791496826924) (lf 12148056227) (lf 12148056227)) (node (lf 97926681079912863791333380) (lf 138002265882646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630363545429098570) (lf 7010591487311040937996) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1155085) (lf 131953475354635) (lf 1155085) (lf 1155085)) (node (lf 8633913991695816810634) (lf 126456051843126) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99739700883462732043010058) (lf 1130514568553513002) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007221) (lf 828753594659684374) (lf 2007221) (lf 2007221))) (node (node (lf 10182836931262867980292) (lf 1053968765970890854) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1466419) (lf 15034122324) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 5682227753418909384712) (lf 14430134467) (lf 14430134467)) (node (lf 3227927) (lf 855771897110446112) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397525) (lf 14362542166) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576050203) (lf 1130507969201946632) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913148743045081579550) (lf 828737104132898824) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211591) (lf 882798992432857130) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 102264783069242) (lf 1089541) (lf 1089541)) (node (lf 10846928735012479320070) (lf 16107536428) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670172896167502018) (lf 1130525562596212762) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906726061) (lf 1071933684510818316) (lf 15906726061) (lf 15906726061))) (node (node (lf 7526974222789667537028) (lf 981886982677020730) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 8634058113476532584506) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495237412451287052) (lf 1130534360165761072) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056427) (lf 107758045659158) (lf 2056427) (lf 2056427))) (node (node (lf 117110136348821) (lf 2031751) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339638579237) (lf 16107880534) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002017000365523092) (lf 828737101985136648) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3277089) (lf 891802893152731172) (lf 3277089) (lf 3277089))) (node (node (lf 8117414157133615939732) (lf 2031768) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9224218816401005428890) (lf 1130491476795719692) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15504023779) (lf 909801897425715208) (lf 15504023779) (lf 15504023779)) (node (lf 3490133) (lf 7305766438277950718008) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074117765) (lf 954848891969896476) (lf 11074117765) (lf 11074117765)) (node (lf 11879637129) (lf 1026943872423198772) (lf 11879637129) (lf 11879637129)) (node (lf 118210990497987) (lf 1130534359092019232) (lf 118210990497987) (lf 118210990497987)) (node (lf 131957436268774) (lf 6789122476433113088020) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1433735) (lf 1026932871938015243) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 8634031099575349706824) (lf 3288719403) (lf 3288719403)) (node (lf 8707854107422429315212) (lf 134702925938750) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3219847) (lf 738675007189975066) (lf 3219847) (lf 3219847))) (node (node (lf 101715631349897) (lf 136351522684980) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638441930775) (lf 2031840) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106603593) (lf 7305631303900850290696) (lf 48934106603593) (lf 48934106603593)) (node (lf 3457325) (lf 8191183122324250886182) (lf 3457325) (lf 3457325))) (node (node (lf 1297054836638056464) (lf 112160655638556) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 12819284142) (lf 134699570495500) (lf 12819284142) (lf 12819284142)) (node (lf 125909316706469) (lf 7231790286609372577804) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342687) (lf 8191246185913173721150) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9740205138888510980100) (lf 1053936877918584843) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827831894059) (lf 102266795671606) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933166948361) (lf 1103483074916057126) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007251) (lf 8191237155624174780436) (lf 2007251) (lf 2007251))) (node (node (lf 11879587985) (lf 1035945568885194763) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 1117009269511323724) (lf 16040452267) (lf 16040452267)) (node (lf 131956429390024) (lf 134703462809670) (lf 131956429390024) (lf 131956429390024)) (node (lf 3195149) (lf 7453376403172240179226) (lf 3195149) (lf 3195149))) (node (node (lf 120409073885339) (lf 963882480644571212) (lf 120409073885339) (lf 120409073885339)) (node (lf 1107989974287311014) (lf 2031856) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9224371956933029675162) (lf 6494019600652427411464) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3440955) (lf 8781559997477323096102) (lf 3440955) (lf 3440955))) (node (node (lf 12013838499) (lf 6715425585324827770924) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 134700107235348) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941383) (lf 6789122472035066576908) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162479) (lf 909835982286176326) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1597573) (lf 128652189450247) (lf 1597573) (lf 1597573)) (node (lf 12148121765) (lf 1117012565898772524) (lf 12148121765) (lf 12148121765)) (node (lf 117111747289283) (lf 138004682096662) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407546245323) (lf 7231979437793722482700) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 80999653353768227677749252) (lf 12080734260) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 16107618358) (lf 26941055131685) (lf 26941055131685)) (node (lf 129206375243971) (lf 138000118644778) (lf 129206375243971) (lf 129206375243971)) (node (lf 16712130791) (lf 855777391849848854) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108257235091) (lf 136354878021734) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959840787) (lf 1117021364676280404) (lf 3959840787) (lf 3959840787)) (node (lf 1744981) (lf 7010393326728413020168) (lf 1744981) (lf 1744981)) (node (lf 3162395) (lf 909815091565248544) (lf 3162395) (lf 3162395))) (node (node (lf 103914386186389) (lf 16644833432) (lf 103914386186389) (lf 103914386186389)) (node (lf 1414162721943142426) (lf 1130514566271811592) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123160269373654) (lf 7305766411889671651336) (lf 123160269373654) (lf 123160269373654)) (node (lf 3342663) (lf 909820589123387434) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 116558434230356) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 1008908583192444980) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 1130493677161185312) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676941) (lf 6125012668180596998164) (lf 15906676941) (lf 15906676941))) (node (node (lf 253969) (lf 12483354682) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 1117018064396517434) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906480331) (lf 1103490772705525816) (lf 15906480331) (lf 15906480331)) (node (lf 2056413) (lf 108858631045142) (lf 2056413) (lf 2056413))) (node (node (lf 7822230220957885309074) (lf 963856092365504540) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1387137825643986964) (lf 1117021365078933594) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232775720983) (lf 74772696449032) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211559) (lf 6789167522324991524902) (lf 3211559) (lf 3211559))) (node (node (lf 2214846491) (lf 1116991674103791644) (lf 2214846491) (lf 2214846491)) (node (lf 12685107357) (lf 1103475376589717516) (lf 12685107357) (lf 12685107357)) (node (lf 15772475619) (lf 1071931485487562760) (lf 15772475619) (lf 15772475619)) (node (lf 3227993) (lf 882806687940509752) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13221798021) (lf 1053928084040663068) (lf 13221798021) (lf 13221798021)) (node (lf 12416491657) (lf 125356405981236) (lf 12416491657) (lf 12416491657)) (node (lf 1035937878814244998) (lf 1103478676735262756) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131957436235950) (lf 7305649324896429572116) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 2214731789) (lf 136353133191244) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 1117010368754532424) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 1130512371275055172) (lf 6375989319) (lf 6375989319)) (node (lf 3285391) (lf 747682206444732442) (lf 3285391) (lf 3285391))) (node (node (lf 101165338624136) (lf 136351925338170) (lf 101165338624136) (lf 101165338624136)) (node (lf 34638307581975) (lf 1117021365750022244) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 7305649318299359805448) (lf 1794139) (lf 1794139)) (node (lf 3211569) (lf 7453340380972290916390) (lf 3211569) (lf 3211569))) (node (node (lf 123705863905425) (lf 117658213859356) (lf 123705863905425) (lf 123705863905425)) (node (lf 4228259873) (lf 1130488178797658132) (lf 4228259873) (lf 4228259873)) (node (lf 1099004218327990436) (lf 8191020978444014092300) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457381) (lf 909831585313407038) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10268844169) (lf 136350985707564) (lf 10268844169) (lf 10268844169)) (node (lf 90068884532267570048622602) (lf 1117009268034928694) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 110514274869385) (lf 1130511269750145062) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023635) (lf 891794097059708948) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 1053962168901124186) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 136354475901004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131956429357200) (lf 138002265997386) (lf 131956429357200) (lf 131956429357200)) (node (lf 3162383) (lf 999883785980543002) (lf 3162383) (lf 3162383))) (node (node (lf 981886983818403978) (lf 13691453516) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12416639157) (lf 134699301388296) (lf 12416639157) (lf 12416639157)) (node (lf 15101305051) (lf 765686709349597192) (lf 15101305051) (lf 15101305051)) (node (lf 3244351) (lf 8781650069469870669862) (lf 3244351) (lf 3244351))) (node (node (lf 15235080355) (lf 100067101294636) (lf 15235080355) (lf 15235080355)) (node (lf 13624729795) (lf 1130534358286712852) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846534) (lf 7305649320498383061004) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342703) (lf 999907975236354118) (lf 3342703) (lf 3342703)))))))
set_option maxRecDepth 524288 in
private def p37141 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42a488f8c7505ce019c6059107191a07c45ac8b8f01c6311488590f3185208dc08191270e852d6688f90a90dbe441c50b80db21ae013463a8c8d011e1b0435e86830cf619cc12f8601196a31842ee82cb0bd22d6405c4ac584e62b125acc6b7099a13046548cad0b9a18545ac50fd87e6150c22a4a178dbe023c88f8c752152450487e8a16a2831aec35b8089011630a464690a705ea4476017829a942f44f417380670d76033438186db0e8244741a983d905ea32340f88a16a23b019c35d86b7046e42e40f58c8d05ea0a6a879c6bb21e543f687e911d227f442c62246df8d761b7c1e950fd8382302a50bc2390bd232d236fd11f21521a0c33d860118ea43fc8668c8d03e20b9c0338353046e1d0c36f87190e821b6c3818bc5010e44f435c86870d0a19ec87e80cd01be03746228b8f207632cc1ba8c0b04be318465a82a30bd232c42a7853f142d44f635c86b709ba138489dccad20ca32aa89cd03b188943f61a98c7500ce302c88e81cf214e32cc07e90fd0a76052a89bd06519e944d66189065186544ce0398003028d1d7e409875ea263025406c512fa2560332894d129019944b64068716998331341f28cc0a2571c5c4068702a2531c14893d05d028d1d8e3718762a24b071c0e58c18a247001c22751218112022c613511f85f2437288ecc29038e302a88dcc27038e3022859c08f034a42ca88cc8110e25445e032803d01c6445603990b5819a42d437447258ff61c92889c6bb0d6e07ec14d511188fa10ea878c6bb06d20f4a868c2f507a942a687890a921a21b0435e830122130b2c883c2f521b9440685c90f386a60f4a86bc6bb220e0f4a85dd0d70e7942a688090bb18ae442c61e90e506a644245d7806321e61b4c3898c1f2152443e0e38146a1e743cc872910121a20afc65b9109175e039403190bb18ae1aec343867b0dd201cc01d8bff07aa054c886c2f906e943ce87283532202434415f8cb722122ebc07280632176315c15b8ca105ae43cc35d83d503c20be40d28c8917fe42e401d90e30e79442e0cc90e8a2131aec1e9825f04a6441e343867b06e942ee85d9107175d42ee86e82f919121aec1e9910121a20afc65b82b7194207c416b83532176307a883d10121a20afc65b825f07ca332a882c8110e79440e4098720a203434487b90ff8d821af435d86b7059e0b4c04982f503ea0a6a87ec6b90b4943ee4088794a1f3204c38050f78d7643d617783d4a1e71aec85550f1a1ba0bbc65b50d1a1a243be87286bb0d0e19ec876c37521d70be41ea50e98d761ae4873c09102fd439635d83d2a1c71b4c3748072a1a3434486ec6bb07a9434635d83d301a603548668ca121a20bbc65b829f18e20a845ed8057016a0be464481f105aa0d4c60f825f175e42ec62b8199034a437285dc067046e1cf436986e901ca42ec871800300e5438e033814721c308dc86fc7190ff61d0a86ecc3d0206071c0338bff04be2ebc01d80e521b7051c03990d98e26435e40886e8a1ab1ccc869c8130e19434635d83d505f20f4c343867b06ea0e1c51c50cf902e200a866c6bb0d6e42f604990bca197130425450a981fa040c85450c9812a12b2863c1ef0672011c10850c58e3607c411b90c38dc61d12860c183006212b285fc745019a1b8c38350bd85ea0a5a85dc1c1183d42e60f88236a16f03343ae90b590221bfa859c055016942c635c86b709be136c857ccfb20ca3412856c6bb01a60f62855c0d307a942a661e90a78d761ae4852c0910305428e35d82fd07a91dce34a84250b1a14c2373c6e70ee5425684a877483ff1a5435841fd83fa07fc34750a182ce063a84ec6972139427e07c81e68a8b1a642258544a13b0c841a5509b83ee00d284cc3bf02521a44191838f0695425e34a850d0b1e04ac2995095902e1d92849c695064604c41a550918b061b3a403c8070cdd1f1639487b3901e1eca393c7c5102e1c9a847c6910d5d42363e587d90ef5422e3d89089902e1f12843c6910d59421635d83b3076a0cbc14a4767901e1d9a841c02f00621722840c591015a07740dc507f84060bdc14a507d85ea0a4a83dc2f3052941e633e86750d5941de34985db0d9214c283ac55720e7140c2925071803600c421c506f8766418404981f505ea0a52836c1f5056a0a4a835c547021d41a61a181070275419e1ff84a4a0cb02541ff84aca0c70c1439e88110eb90ede35d83bd076d418635d83b688bb01bc22f86a508b9417e03580f102a2020a82ec7fb0e31416e1dd8323069122ce04983b7116507de0fb81f90d1d1536352854d20b301bc22f505780de117282ac06f0d5a1a7c3508464a0a719f4344854e8d671a7c35950518abe40ec821504f81a2079a35ac6910d6941362d484fea0971adc35d8acaa09303dc18a44a5812a12922a9c5530cfe1532823c5ab0d9d41162d386cea0872e7c2b08ba6a0831a5c11385e2a07f153c2a686a5207940d604a83f9206940f6037847d07ee117a81dc5a90b4140e6035848108bd40de03580f50906020a81ac4bb094940ce240845c843b08bc10e8034a063190c34286770b220f14367502f8b221b3a816c1fb052540ae2c486cea05309241ba5027891e15a2812c5fb2035408e27880d8a04319fc33b83890d61407e086817ca03b144428980349fcf0c741e583989ec73f9c7eb85ed1ec5406e0fd82f30499) (ReplayFast.packedGroup 6 0x60c0bf910b005e00c4082818517922fbc04380e10082027c37b86f510262044380874913f20a6c16a82f7095a336c66984dd019a40ec0e78cd493f32f240438ca50d8219cc343867b0d7a1adc64882cf05ae09f40f881ef18f63194128837319760d2c4fe837d13f11dc643c86c10d0e19ec35e917f0e1a0de41b9824522261dc28bed177185a45f4386c70d209545f68be91770d0e19ec8c4c24506f145f68bb839d04e245f443c9113185230b436086bd22fe0b2c1288c2b87b630aa8bfc6b7146521e636086bd0d6e024c04782cf10f145f68bb8c25185a1a1c33d86b70d7630041bc835f0e1a29ca3bac741046d1dc612882ca873b09c41ce470d87961adc54d439d8d6e28cc1878b7286b719743004271a09645dc138431f86360cea138c39d22fe0c7c3bb880f0ee21dd440b8765053a0d4c18e918921ca303c8c38c9104e245f463d918d19760d6c386518d84a20954632829f194945f61a990e5053a461c648808b181e0d6465d917d053e0a8c6528bc904c22e5c0768c0f01221ae435b86bb0306442c01180311892070488b80d9095a0bc48c5ccd309ba336a8c3c0910d6e1aec8c3517d9976024414e86b70d76319419d825f04b62e5c652917d17920a8464881f5053145f6072917b181e45e45f780ff158a45cc8be470d86a64394607806501220a7435b86bb18f60d848c58c6504a607cc1278b97053232948bd8c9101ca0a840398bc90dd645e44098bef0e1a03fc1be917ca317429c34386c10ce60dec103834906a6439433d86b7020a2fbc19c86af14c946261a9917f0d7630b48ba83d8a30f0a648c2c02f214d0c7e8bf831ea30711e401f8076a2ff0f2c1e4839d8d0e19ec35b8a9b06e60e1c5ba431f87360e7418f831d063609c48bf9177053a30b45cb91811792303c0749143033231240e0917917de01940a387130e3220443fd870b0e8645f485c804718f6094c632518185460a84632825d194945fe8bb8c2d230231248858bc901ba45fa8c0c0e322ff45ec03180730dd21bac40888130e7a1c3485c8c7b22fa2f2415182a118ca093c652517d81221ae435d917917de045c0c2817ea2f3024435c86bb22f145ee04886b90d7600e401d8bc917de45e6082819d030145de86e917585fa0bbc36b50b381d642ca8b9c70d10261baa8b8cc270c2a30ca821d043170545be35c86b71466288450d8a0f0a86123c677516d8d7240ea8b5c6830cf61adc8b4c6050cc1459e16b82d918e54596180826aa2bf428c36b49ab89be136c4d5515981d2450a8abc105214d2f7e8ab8bdf1766061c5da4bdf831a06245ef515797c230840c58bb6a2a7428c8a5c3010dad31be18d8c6ea1af20443a44bbba1ae2eec5e0511b8d721adc64b90651929442635c86b709522da42578039014144064068740a1df03940708b78a1af0a941508c5ca19b1cd4376c80d0dd92b160339160946f1ae435b84dd09c226ae641906519011b7e03280cd2256053a36dc6b9146d1b5e88f90a90d761ae435b86df05ba1b5c4d58c83180e456404a906500ca3204270910718e6022c1e98353095a00c48538c25038e040c06687030db61c5c0a78a378a76150c2d28c869357447c86b80670dae42a436f82dd223e1af4341867b146e097c33486011356340c2f490dd05ea325c562914a98df0cec84a839a96b7205c3ba49ab8d6e1ae4832915722ca26aa51bc6d70dbe447c85486c10d7a1a0c33d86690c0228dc63791070bd20b2c62e8ac5145928de34186730d7a177413391650d8243bc86691070596025451b829f054a32545e08c9f0bda03a40268b5b017217342628c92a19b1b0435e915d219a442451650ef80d61ae435b90651a0643342f48a3716b643fc2e680e9009a338c23f8082a19b0a7414f90cd192d306e2388cfe8ff31d0436d87f90c952da635c86b7012a419425484c1179d1b5e5b4915f21de07c4854861500ce023436f82dd0d760f4c1a990b90e7e1b5c3a5830304f92da685490ef0c2a306c8af84dd011a1b7c16e911f220207040e391530542446c35e86b70d0619ec334860116d217a45ec910b1875454e0f8806722a5459635d9163870a0f4a88dc6bd0d6e1a0c33d86690c02458c62a510180ce0b7435d80cd0e061b6c3a09100a1df42a48af90ef2236433488f86bd0d761a0c33d83d3070a19a43008c9f0bd226aa88dcc1b21de457c03390a909ba023436f82dd0d821af414e90ff220e0b2c12f8b8d01ca42dc0e0911b2216310a60dd15f2152447c60d91071811306e30a8c1a8ebf1d2c3af830498371af435b86830cf619a43008c1b22c717a45b44bbb853e2eea82fc04f20bd458601d8072a2bf42a488f910718e6185435e86b70cd22dca8aecc830bda33ba8adc8130ded42de85b8304a2b3038450b8bbca2af17b42f48cf8a2ab1ae435b8c25186617b48328c30a2a71aec13e874b0dae1cfc88050cf8cde433c3ed515181de015c05a514f90261d2a8a6c06716b12b1635d86b7158a2da28a5cc83173e2d640729062a29306fc0c480cd0142451e37f88110de945162388c98a287023c02680b4a1e71b0435f804d009e06ea371c4dd09c233ba369c73d0e8a1b4c37186e90f3a43ca8a0c6db224f1c0c0665123819a1bfc38186d30db61ba43cc90f3a24601da865c80d0f312d660f88238942f023c35c86b721951b7e50b80bf0dbe)) (q (ReplayFast.packedGroup 6 0x42e20b4c08900c61ae435b8169154a412c04a9065242a12b467a8c9b07f2339c01f846d142e2f5406e912505aa0bc417d8cb3190e0a840f8827b00ee1bb43a65125812a1ae435b84ad004e485c32e504b954a05a404480631a02449416a82f105f60bf417b8cb3190e335464d80e503e207249088cf5244a124c825522580c6033485f86ff0bca204481e86e919ce460c687521189b242fc2f58d0ea24b2a94680816901121adc32e8665196647946878c9b224a0b5c07286b70cc217940318cf919ea45e464381f116b242fc3a08493101a1d341404cf981ca13648f04aa58112072c90882d505e20bec17e8aa523ee329463d922719b12a9690880d50ac205a435c86b72456419425484bb244a139c5528ceb19be11e467c4ceb88e611b4675514180c6137c8a0922ca45f039406e8bc4a45b018c3cc8741089e11b45ac8c7ea44715840e5808900c646f488d8c9301ba00e426f9222a4570bc4914c3e11959489e07284df0bd64782912c6bb1599488e23691f2a43b11b489152118ac21adc35d921d0cba484490dc6b90d6e486a552c6bb1549488687b8caca43b15840b486b90d6e197433086650bca479490e886b243702542568027242d21ae35b865d0cca479490d886b01b201b4037916a90d732b436086bd0d7621aa90ec5610396022488d91bd2406327c26f80dd05b647828f2c6b70d76024c14d802523c921ae0478bd1059e0a84435521b995a03e490cc3df189d485e35c86b7012a486c25451e58d821af435b86bb01260a5c14d80d903ea485a0b4c16923ca035c17e921919a9479635d91e507aa33528f2c6b70d760e5c90c8c9b004a008414d416982ce05a4044806323ca487416a82f105fa0bdc8ee8c9123aa329406e80390542451c04f521d8d721adc32e921d012a12a425684ed243f009c06c521da3ca158435d921187aa334a8f2c5610d721adc35d839724220094010802701ae0a6c8f252198d821af435b86bb072e486464d521b89da0362908c6c10d7a1adc35d8397242247d490cc09305ee0a5c14d81f50cba0364332921781de0b4a90ac6bb01261adc17b829b00661ae425652138bca42fa908c3970ac2059c0b4808900c61ae435b844309be484407c920f192e46f404a84a901ba00e406c84af01420b548a3521189be110c2b0808900c61ae435b920f192e310c8de80950952038c01c84af22920b5416d92030cb9483e341867b0d6e024c889920d85ee45a2905c6b70cba45e43328caaa41334442a18c1ea40f285c5ea5205942e2f6a8eeccd5179215848ee51bd99362f042b091bca40719946465201989a1b8c0c48b688e131c240664acb872e1adc35d8acaa3ff30642b08c16a3fb307c26e8c16a3f747ec17082e319a245e466d51fba33e324464a9179236d47e688d84dd194142be35c86b7215d47de35c86b719a23354832856119a547d688d8561193547ce06686ff10221ba403b51f1895e12a28f7c063029147b60bf9171187947ae30a849aa36f0b848db51e98dfe2044374806323cf00fc2368076a3cb12b464b4acb8c2a2b2a8bcc6b722f1478e17083970022004c0b8849505014786239912380c6448a371c6e319f6136468251df8dfe03328eeca1719a5476e8dd82db1921476685b83df19220a7c63251d783e242fa89ac6b90d6e136c26f9134a3ab1ae435b84db09be334c8328cd0a3a7474c17382e918f5474e64482e519b544de89b8d00902b1ba440a51d1811231fc5de803f03120282899c5ed2265473e2a78464a17f42fc11c51cd8c2a2d028d7c6b90d6e137427091ae8f031e0406651cb8c2a32428e4c6470dad205622f846700ed201640a88050cdd45f604f917d0e891dd64068774a3631ae435d91b107962aea8e2c0632389471e031807aa38b00f403951c381c60b6486d51c18116021c04691bf978246f650b8c96a1c7018c87151bb85c20b5c65251798bf619825f2c03900762ef48bc8be4a373018c8c149ab8d721adc4d551b785d232828dac6bd0cd217ec6558c4d07be33428d9ccd306ae330a899c46d089d436e03186f10faa1d1411b800f000a436a378c0630de21c6c89950b189c642c28d8c6b9151546be627906518991e0638287fb0f01438e87186fea35b32941af8c0aa3570bbc1ec51a98206071c045839706be05ac8cb91a7a25a1c8a87cc015019a43e436a47518e0e09ec3ea87508f2320343c8479f8f0a1e7a8d2c08f0d6e1aec1598296a28f451c06651a38e0203328d0cc8d072e32928cfc0932225467620e821c86b71a0c33d86b706b5466e03180dd013e01d48ccc6ed0df1465e0818146a32b0e5c13d5193811609ea8c8d0a7020a06f28c7c6c10d7a1adc35d82d305a24636175829aa2271adc35d9112a2fb1f5437e511383f60bcc14d46e18faa1b824fec01b009a06f40c049f98cca197243cd12d0e991dc638380cc8e930c6c19e427186360e6a0bfc271073a45dc8be8771181e1d2462481c100ca329443c86c10d7e1ae435d818302fe00bc0118031020a06f44fe89f9222545fe2568cd2a22703bc06c49f9994a324416b808b01ce21e435c86b7095a334c4fc82fb18f607c43af827c93f3329464882d70116039c4fc8cda93fb303c0e080e700ca1ae435b86bb230e0a6c05982d505ee12a466d8cd3011a27e626e90b68e9321e43b88c0f00ca329435c86b70d76) (q (ReplayFast.packedGroup 6 0x18c01981eb03ea08e411b85e506be117c60284671a25480e03191ad029a302a854ccab0d720f7c81d8c4c990b0ba404481c900c60334381880d0e82110c6428c8322ba08f41af8c16990b022403180cd0e0620343cc86b907e642a42d2853b089a11c464250a987e6018c0668703101a1e6435c90a8a3ff024c35b86bb23e30bac14d802523d303ec06c51d185d202240e486b918e6474460450a98bda42a422a51dd82d227e41e486870cf632846828093222647748f3c49306f21c328eecca10126444c64483c923a6072404486b9183e47462d2810306be14ec36f51bd88e23432854c53b0b4927e60e4808900c61adc8de919f05f645e432e8c95215227e43cc880d0e06033416d9202a37b07243838ce319b631cc891cc09220f0d7c86d50a99172483c64a48b98886136445c4ce385b60b9463a4cdb85ee47924fcc6b90b4a14ec03186b713f20fcc22a844d0bca11c433082f7193127e622188b9a41e325a383c6b705e227e2246c10305ff0d7c36f416982d20bfc24688b919b61c1c66a4cdb99c602240e48cda99c703749034cdb9a220b8c35b86b920ca33d4270809500c6033437f88110dea336c6598a1721522f5266dc6b70d7241946888cf509c20b8c03180cd0e0620343a091411a220b8c67a8063190e07c42f6823f06be306245cc16905fe344435b86b9091a419467a84e1012a022464d9113190e0b9c2f68cdb220e33540e488b899b70bfc64d848d01ca338c1758cb2917322e435b86b920ca448c67a48b98d6e1ae48328cf508da40d4673448d82d20bfc68880890d6e1aec680848d01b6039406e8cb317aa43dc0478cd50eea326c30a83971172336c8d2c2ed01b1336e0728cb301ba2f543ba8c9b0182344464381f105021d34406874119b617a46874cdb8182018c5ac4ac38bda2b0a3bac2eb2349123617f8d01091a33540b48707a1ee1b5a246c16905fe3444246919f1596326a246c16905fe344426e80890392018c17480cd0e02204c3a58c87091a326c30a839703e20a02246c2ff02d2344426e80890392018c17480cd091a0f84659448d81261c0440986d50dfe204437a82ff0112018c35b86bb05d6469414b829b17aa0a740f58039117e027c246816500290bfe0b487070eea0bfc66d91bd01ba447c8ee51bd8eea05a438382ff19b6324c17180952162072c04480630d721adc06686ff10221bd48de911f194a42a48ee51bd8e0e0bfc8a0c2ed1549336e1cb8cdb05da1aec35e8669159944ce06d80d8a1530a848f888be9a2700f403b42ff8eea1c1c0b48d1305fe42a406e91dd05de46f2854c1690e0e1dd468982ff1926025435c86b7095a0fe41f682d520ca42c40e5808900c6033437f870310222034374879921520bbc8f491410bda479c63f50a982d2324c03191f718f644cc66742ff84de0f241cb82ff0d760c2c5664d138e0e344c85480dd23ba43dc8de50a98eea05a46898c9305c61adc35c870720ca025485881cb0112018c06686ff0e06204440686f5215247a450b9035095212b4257802707da036491680f90bda474462051e98dae3342854caa50e0d412e1a983d89a271c1c3ba839719b71aec90d8acc954b1adc35c809501f6487c25648158bd6344a3bac6bb0eea20548cf90eb192120560b4877519261c1c04a90b10396022435c86b7102a2a9416a82f505d612b48fb8c7b194a0fe42f680e5243a333a552c8150e0e1ae435b80950d762a92649d0a919b520560b48ca118e60b9c38380950d721adc25683f924451dd6383809502d242c40e5808900c61ae435b877505aa12b41fc8815233e0bb48fa8c93191a00fc23680e523e5205638380950d721adc3ba84ad00660b5435d881505d60a6482591bd942e48ba825c29d02d21adc35c870720ca025425683f9095242c40e5808900c61aec06686ff10221ba467f8a1720962b342748abca097022403180cd0dfe204437a86b7012a1ae425484af02ce02948848bbd0bda193267fc06319f6479c676481582d2328440a80dd23791dd638381692162072c04480630d72338c3ba919f23ea46dc066903523d2324a671c0950d6e1aec06d80dd237a0a6c638c02501b11dd60b483c923a61adc35c8707012a42c40e5808900c61aec06686ff10221bd43ba8815154b0a6c01984ac917f00e4051481582d242c404481cb0792474c03180cd0dfe204437a867b0d6e1ae438390650d06182404a86bb23ea31cc2f68ac702ce46f401c91f101411dd604a80890d721adc35d8ca1052e0a6c14e803303ea12ac63884af098200f40518bda8e0f158440a904b0ac2205438382ed24511c1e2b08707192e0e5c40a82d50396320c0f888bf00c60f343ba877e917f0d7c8ff470782d242c404481cb102a0b54031856105d632b407280cd0dfe204437480d52226341432685e522ba40f4671803f00ee11dc67f464d819a1c1c3ea87fd0c9920560b485611a0a42c40e5808900c6205464b82e3117e334c90b80cd0e0620343a0911f1549485e0729220917f22fc64b52118bce340a40ac1690ac2341485881cb0112205407280dd195a46945e8504ba2ea334a552c2e30d76320c45f8cd307b20d4c55248bf8d760e5c1f188c3117e313c06c80f72451205603186b70d76024c889829b1906009401981eb03ea0b9c63480cd007a1bfc85f88110bca20548ae4aa580c6) (ReplayFast.packedGroup 6 0x150c60549058d722d123bac77505da01b40b286b901f6241406c51bd8d721aec89c51b58aa216928d2c3f323d533ce0e481cb19a91dd635d90f50ee92cf616f90b88eeb45e407d81650d721adc3838c93167a3344037906519a633cc06c82eb0ee933ce35c86b70126472c47f4b3d992631ec35c86830cf6110c2f686091679337e35c85a102ca058c36086bf0d6e1b8c04a84a9142e40d481d84e50372337c9008cf308ee27428bcc16522d31a1c33d916786f246c28a0c0fb21e144e61cb8abaa23f1e5c3d1c8130f4543c604982eb01b12da604a84a8939f03dc06c483780c6033437f88110dd201dc00290be86230c4406c4775a39a32420b4cbc90eea32420b2c6bb02d2059441b80e301ca442487a89ce906f459c88f883722ce467c5b481650d721adc6688ca520ca34348ed918b227120de8b3816902c601c436086bf0d7645b48a090f101f60584677808f106e06e40b38824a2830c045b4916705da482c8a08165231645e28b3d16722d2472487b9169a2ce191c5b481650d721adc668916920ca462a8b3c1651926459c8518c92a2cf05a40b286b90b4a1c1c5b4853b01121adc63d8cd1194a44248328cdb22ce06fc6698c0f192244e4249810303e247bc389871910221fec398874f03ae059c1405179a3f644e28b4d1d3227305a435c85a50a7605940448063181e040c0e3912b819a44ac0a45113819a1bfc3818811101a1ba43cc8075000e1132884c6b91899344e221916a9a171a0c33d86b705aa45a2626d03b18912da62218169146f1ae42d289b98cf61a142a8475d8d721adc864416582d21ae4343867b0d6e1aec1e4816501b6038c07280dd139e26e41cb8a37011e1d746778b692076313c6268c4100de30141bc8c0318ae33fe1af861514e51d760b4816501c6037451b808f01ca273c4dc839701b633bc50b875c99df01b48d24a378d7240ec5db475d88861ae4341867b0d6e1aec3ae86092076313c62b8c410c2a2b0a4e7c6b9227126e635c903b18861dd45db475d8d0619ec35b8cfe82cb1d741cb8a3702ca33bc04a86b90d6e05a425690650b42009c13781630d821afc35e86bb139e30146558b69012e0a8481d82cf189a06e40c489b8939f1adc04a86b9095241940b186c10d7e1aec5b48097207613a490081b9139d33be0b48a3715461d72564c2fb22492a8e04a86b90d6e12b41fc85a109520e5c35d84e909ca33ac55141658d7205a451b85a50a76025435b84ad07f20fb425484af20ca1d7417081c90112018c06686ff0e06204440686f50f321c5c5648cdf007e0594689914119562da415080a282cb28dc04a86b90d6e05a425683f920ca0fb42d2853b0eba0b8404481c900c6033437f88110e0620343cc8ac919be00fc38088130daa1bd40f8801502ca4422564c06319d6113251bc75d072e07240b4808900c61ae451b85a50a762aac5648cef00de305c08181490e2e2034391816b1a1640ec627818907be2f44656808f05da47a2686c2fb22f1342e60b82e1220e320a564c1690eba28dc35c85a1072e1adc35d848909262aa42748ac8980b0bc48f44aab8d720e5c22184d90dc640ec4358c4f05e20f7c6564a378eba0b840e481690112018c35c80cd0e06203438b8a371596301460b4a37946e1d7417080890392018c0668703101a1c5c1e481690d72169429d8d0d1a16344c555848d182d342e35b82fb0cba1984685916d2369343635c85a50a76018c60f81030291342e176830124152aae35c81690b42169429d875d05c202240e48063019a1c0c40687170e02204c3a583970d6e1aec68981f10502123c2468c1f1836195c2748aaa9837018c909448d839202242464a378eba0b8404481c900c60334381880d0f3205a435c8a371596169429d8c1b2422114a676d15d23ad28de51b92290eba0b8404481c900c60334381880d0f321c04409874b0e4205a435c91e30b4a14ec226847308e2342a51bc75d072e33b41768a3710d6341251bc75d05c202240e48063019a1c0c40687990e02204c3a5872102d2478c51b4ced88861a0c33d86b719da341467fc2f122d133b63ae82e10112072403180cd0e0620343cc870110261d2c39081690d72478c51b85a505e214ec8de844c946f018c35c86b70b4a14ec226845508e217943308d0c8ebb07240b480890d721adc35d875d012a419425484ad095e00cc1fc8a37190a485414d829905d60a7485486b70d7241942708ced240a33fc01f91990145321635c848722361384650912520760bc463fcc4307be323251bc6b90b4a14ec04a86b7095a0fe41f6803320ca0f2403186bb146e444c90a829b23a60bac06686ff0e06204440686e90f3233fc8548063089a115423685ed18fd28de35c80950d6e12b41f6848700c6446c6428799101a1c0c06682d5224a46da3aec1c902d21ae44fc91dd0eba138437184dd23f201bc049911323fa40ec51b835f189e470c65682eb23d11d768ee82e9039205a404480630d720334381880d0e2e1d748cf8c051811321603186b90b4a14ec8a2844c8ebb47740b491d123fe32140b481c905d2022403180cd0e06203438b875d1a27018c35c8c07180b1694081853b02911d7604982e900c60334381880d0e2e1bfc408875d07921ae435b86bb23ca035c2d2853b2152480c6028299053a0c12602c703101a1d0437f88110dd2)))) (q (q (ReplayFast.packedGroup 6 0x1d1460d87d50e3626ac60b835f029d26ae343867b06f205940bf849323611bc614b9137012243a449086b90d76060c0118105227e0bdc67180630de231cc5f28c87011626ac88a46f1852e01ec89b809121d2248435c86bb0306008c082913f05ee00c46719123227a30643788bdc983319ec34291ce8de307c404580630bca306c5ac84db0e8a30643ea835f0de144fe88d80d8a27b441c60a511b8d821afc88d513799c605946148c2501ca300467dc1cd220d01ee36086bf0d721aec03d809121d2060c011810519f60bec06c911b81f2344e07781bc99f7110c03d8aa5052e24846718d1305ee22e461acc8317bb441c60b4aa58d7219ec34291b50ee9248607180e5227e48ba45cc3f309b2023467186b90d7602440c180fd00c6033437f87010e062044409880d0dd21b5438b87411172248436dcc070db60522490c6b90d7602440c1810501fa018c0f8801500762f741af90b891731ae435d8091030604145f38ac518e501ee14b81650d721adc6148c3305b6023403d82fb0cc2179461d8cf90f2b070c3ba903b184101ee1f984d9052e059461480e5117230d435c85a50a76018c238844d0f2a2044374807a91730594612808d05b61dd461b9227187520568dd91db19190a5e0b2817f0d721adc35d8707052e30b46498091030600c440a861522fd205614b881505d6324214bc707052e467c17688b915490a5e0b286b90d6e1aec4908297012a4194256c4ad186200c40c1429792421c1c8e9816502fe018c35c86870cf61aec14b8091030622e41bc80fd05d6446c2d2853b194233ec30a8c83182e07c41af814b0e321fec3a1823f0bd2340a67dcc97181207346214ca180c6307c6508c89039a0d7c8628cfaa2370bac35d816502fe1dd455d8c432236320c60b835f14ee09cc4ff8309153d310e35c86bb0122060c07e816502fe018c04684dd0c2a31cc604835f028e1c643fd8705019a038c06e8c4322162f0255dc7750d721aec048818301fa018c6508d1119f6022c85887190ff61c1455d80cc852f059435b86bb18624494037809305d60a5c18680d892431ae44908d0b8b4a110c4dc49218cf61c1c34184430c12474c0b280630d721adc3ba8921090e0254256803107da0fe48538c2f187a455423684e1089e248c3cc880d0e06033406e8a171769248633d87070d06110c30491d302ca05fc34386850dc6248445c83790aaa0bac555808b226e18548ae8d011a16305a89bc6b90d7602440c180fd0eea307c9048c8906be1b7c55dc0e301ba2aea490c67b0d06110c3048165187a309489280fb0bda024c175892101b122e636086bf0d721aec45c512582ca47b288ec08b0dbd2a960b2817f187a2a948b84d0b8a862cd2555c67b0d06110c3048ab7155533ee0318c1f193e3222675c1cd183e305c66fc6151811327e1af81469577315c8858bda956f32842f68c72955731cc604835f152d2a9e2a1814895470b9463949d18bd630ea45cc09121d2060c011810501b203b407b81bc90d743ec374481582ca1ae435b86bb185a3244048911d03051dd60e681d1183105960b2877522bd05960b280e5157512a6644881519f5122e1b891b082df440c3cb41658eea059436b90a302cb059435c86bb117244e40b7848b21621ae435b918b1926335483284e119bd122e45c816f095201b468682fb224a122c66884d919a5122e35b865d224a059435c86bb072e21ac55b88b7091603642768aa6895322e40b780c90196018c35c84a922f2475463d8cd519a2169429d8c0f020647bc389871910221fec374874300e62d6401f85e51a1512a664f88b902de05940b186c10d7e1ae435b84d909be2a8c66a8cd30b42442481d8095142e40d425484e503722f24675818913a12a8e0b784df09b21dd40b28397226e2a8c555513784de1b0435c86bd0d76340450b82cf17aa33ce1508a00993f05bc3ba8c9f05f6482c89284d91959327e3ba9179194922e60b787750d721adc45c90b113f2321427084dd193e40ec66f91af20ca0f7c6694c9f8d721adc89b4c858d72324c5eccd1120762f3e1ef8c5693f344f465b48b982de1dd466d8c911172446c24384db13f2326a45cc4df1172321464d416f8eea05bc36b90a302df33cc5de808900c647343ba816f233e476c066870110261d2c39086b705f6327c5e786611a1a179466891e119b12f3e17d806d02ca022435c86b70d760e5c45b8171001e09ec15091250cc2036443585e501de2f646868cf9179d327e17d919f0d6e198468685e5192a478464f4d0ba07a333a0b7c16f19e71dd48d04c5985320a7485b416f977a1dd4044806302de31648dd80cd0dfe20443748cf319a231ec0f88c1b207a333c8c18cd899e705948de4c598eea316466d8c9098b32ef48e6877505b6336c8e58c9f08f632625dec1c9037e4424679416f9a161dd48dd91cd02ca022403186b90d76033438088130e421d2c8a28c7b072e22dc0b8816f001e061413d829d05420a7c5de915118b14516381880d0e82018c85c8b5906a617ac8d88cd89a17110c9078d0b192207248a291caa39b1dd455d86d721462aee3ba8abb2343059435e866912092aee3ba81650d721aec66d91a1157544ee35c86b72275472e0448063019a1c0c40687410e02204c39086ff10221ba40b28c73192201dc001800502e20f2c11b51c99966) (ReplayFast.packedGroup 6 0x1aec49085a50a7631fc1cb8a6f0f2a45a41ef89d1091a0f6c1818c4714e3281412f82ca891b12346014a6f8132019c4908ce30d72169463f853b188a45a44e889c303aa46a460549d18d0e19ec8f349c3891a302a3cac0770f2926ae38280cc9243026449088f791ee45a2490c6870cf632cc451c56122cd228636086bf0d7a0b3c0dc8c7f072e228445188f78ac20f7c62948a38d721aec50083df05422eda450c6b90d7631145e28cb3031215844e5479980ee2e3c3cac3df17091d0630286568e7b0a748a190b3030a2fe4389c10102d51bc636086bd059e1ae435d8bc517aa15845008bbb04be122e343867b091512a603391a886b71ae435d8a71150a059c4e140998d76026435b809323e109ee8a380a2813302645de8741185902661ad912100ee1a1c33d83790e0e47b438984a901322e5c6698c7b1926303c30a86f10206019c22186b90d6e2a1c8fb85a50a7643140a740998d0e19ec1bc86bb072e02646418c1706be29da04cc6870cf60de41ad83970e7a03cc04c879506be2b2c60f4099872e1ae435b86bb1142228c5378a730926158445c8615092a040c6448d1103e2169429d848d029e1c6438b87fb101a1b743a78723002a09ec0b5803701320a740c280b517b512a638987070d0e19ec1bc80770d061adc30484a9172e334c63d8cd11926303c2f686150de22a4a254c67b0e0e1a0c304871323da1a1c1bc86bb072e12a46418c171a0a45741af8a7089531c4c38391ed0d0e19ec1bc8397095219ec34186090f32322441bc6150e191e6635b86bb06be305460f88b915851e565658c88895319ec34186090d6e1aec5398a710c2a12a239ec0770d6e1aec5c58b8119fe2eba389c70723da1a1c33d837906b601dc35c8b8d192231cc604806702060d7c38984430e7a169429d814f0e321fec3a1825d18ba07b411b473d8d7247d454547138d0619ec64a8609156e2a5a381c39711851bc61ac826119751b8e60383551819196618580d8895b158403b86b90d7644e45cb435b86b60b8416f8c7a86b72a8c648429784f6003c0f8817119061584643416586b6196203dc2d507a901de03b91750d760f5403bc1650d721adc35d8077185a02440c1803122fe059403b8c0f185a1ae414b892122f605fc046807b18f6467c64888150c2a324c22f84ad039e07046268cd4895b018c88a445f89b23434668407b80ee303c03d81cf0382442466a407b852e01dc6528165181e30b435c86bb0122060c0828bef12422b1437488110e261bfc16c808d01fa018c066814909b614ec2d28cd480ef0a5c35c86b700f6419403b919f102a2b2455286b70d72419404a81650d7612b435b86b9012a1aec860816500c61ae46148c01224230f407284e1019a1c0c40687990eba0fb41fc8c2f08da113429d85430b4a30da03bc6b70d7201ec8328aa5052e338c35b86b900f64194243807722763204072913c80ef0a5c03d86b70d72025435d90c119c601dc243816500c630f46148c2522aa1384072875d07f230bc23688370da6002c11c40778d6e1ae4832816500c648543ae803107f2429c6178c2918623094613803f08da039403b86e910221cf44e88b5880f705940bf807b0dc6467c675807b0dc6467c89286b90d7602440c18105052e24840b2817f0db646dc22f80630de242bc5fa8c970076022c87180cd2162340481d83df235d1bc603d86e3233e449435c86bb0122060c0828297124205940bf86db236e018c04686f1019a136c26e8bd88de305940bf919f00c61bfc40886e90de218548b08be68de31bfc40886e900c645845ff46e38d721bc414b807b23a61b8c4908c3500f6474c14b86e30f2a23dc4fc84db09ba321247bd187011a1ae435d8091030603f44908063019a1c0c406871711ee02344d548f780c6302c64f8c748f2b1ae435d8091030603f46218ca08dc7059461e9125185230cc612808d09ba1b8c3a0c1cd18011b8e072809302ca018c35b86bb019a1c0c406874118020d7c11b81eb18b1117e03d829702ca05fc22f919f224a248467591b70dc61ae468546e3a24a1ae435d8091030603f422186e302ca05fc0318795011a0334381880d0e2e22e447b86152412052247bc063154e326a45cccdf183d1e560318c97182e3404045854322551b6e6568c8d0c2a32da22fc443154a1ae433d84430d0a46d403d91d3052e117c04889210d721aec0c180fd08861b8c03188f7019a1c0c40687170db601ec14b91d308be23dc35c86bb0122060c07e86870cf60de449084430dc61e5445c918713570a744d548f78d0a19ec22185550d0618240468d05182e34048ae854311ed26ae03190b6917332b48d68c0b2392023436f479588be248422186e300c622e45558abb011633b222fc4430dc6059435c8c3d186630943ca85ed011a059461480e523c230ea03dc1650d721aec03d845f00da0bec6868c31012243a40c180d9020a446a22fc6b908be1bc60e681c30eea40ec601445f852e44dc04890e912421ae435d81830046041489f82f701fa338c03186f10b4a14ec22f8c73180e320c04581490e321fec38289ab0199117e35c86f10b420a5c03d91370122248435d8183004600c467186b717ba195c89e84ef08bd2f7635c86f10b4a14ec14b9137012243a449086bb0306008c082913f05ee03f467180630bca448c5ac808b03e2)) (q (ReplayFast.packedGroup 6 0x1afc33986830cf61af4342816904ba463c2ee87070c0240ec81c854f0a661abc37184d7091a305c5e88c691a020a8c8b746e38062006c241843c89130ce44fb435b8d6e1aec8c6429789121b8a0b4c077173e2e3430a8707175d059604c845f02c605fc03b8297181e2e5c6698c7b18920704046825d18ca33640f6835b04de461c1758169061e037c0b291d31926462c2f490be86b7324430a870719250a5e04c80910d6e1aec14b80990d0e19ec1bc835b04c21c1c079915702ba1bfc035816302fe020c240874b189e0f74661474b8d5e185462b83dd19951d0608280348dff013c04886c10d7e1ae435d89fc8d5f2aac64a448da36222e42478a7d06be31cc30a8c8882cb1adc0b2448986ae0d7c63c445f80ca019c603435b82c605fc04880770d6e1aec5cf8707175e18545c6829785d6461414d409980ee026414b8c2d17060d6c614825918550d6e14b809900ee095c5c142978132467c03b86c10ce61ae433d86bd06b60a5c5cb8cd31922117c652825904a61abc63282cb053e287c2b0916d19a9117e03b8488852f0d6c04c86730d7219ec14b86ff091a0964357873d2076117a39eccad07b6330a22fc3970e7a117c1ed8cc68e7b32cc22fc56108bd123637f8397052e0d6c04c919f00ee2e3c39e848d04a20f6c5c9448d80ee2e3c36086b90d7a1aec5c382cb09191cf603b90508dff02648cf829700ee2e34646825907b6323a378c033087d117e35c86bb15710d6e04c919f22421bc41ad8cd31922117c6498615233e32446528077172e1b0435e86b704a619a463282cb053e28ba22fcca51892039c0df8077172e467c40a8d0d08be3344034825323b10d6e378848b0de202648cf86870cf61e6437f873d04b20dcc1ad8837179d1cf68cf8c7e8dff026437886c10f3207248cf881522421af435b82fb1a1a19743a08c7f072e1d2c12c825305961d443ca873d0dfe21a462280e1176d21a607380df17891e5626c90a88ea301a46608caa8e7b03d435c867b0d0a023c05c84e90e791bfe06686ff10221bd43a88c4518c22f140c480430546027a3a8cbbb216d1d2e35f86b90d7a1adc35d804f009a43cc0298bdf09ae272c4e6848f13911d0617d80f5233e01b4450808f01b11bc604c807709120a5e04c8077052e1c1c04c82570de11cf62a8859e8e1b11642a846f1a33e01dc5d78acb1719122612b8b96852f095c5cf40998d721bc481d86f1052e30cc0468099185a30a42448c2b00ee2e0c33986830d7a055c12f8721184619a461d85dd185e17345b24489985230b46158c25185230dc89a877500ee2e0c671815704be308c38680e1176a0134244470d83da019c35b90bf216e179414f866105ee309a378c297013230b461483df18410a5e04c86b9052e334c386903b0de21ae481d8cd50ac21cf465d86870cf60dc42b08c7b0ce61ae43588a8906b2303a39ec077172e03c403586730d061af435b86bb02ae097c3908ccf0bc21cf404982f7241e0a6c240801d01051cf66328ca50d821ae435e8c9105960a7c50e85cd19b11c8602990368e1b0a5c04c8c4907d23292378c6f119a90c0e17b8660852f1ae4181903b052e02643868d0519061a0c33d86bd0e411c3614b80990e7a1bc464386830cf61af433486010e1a343a378c6bd0de11cf6343867b11463442390c6690c02340c386c5e916dd1bc633485611209123614f8a0086b71b6c38643038132122c3608099052e01dc35f86b90d0e1a0c33d8795060623dc24683df18822e1462b806b009a03a41ed8c470b4a26e424083791806020c1af8155036e180462a85e906b5123667186b90b4a14ec1ef8c4118ae46bc5db80e109190c0e67181c90d7231d462289f900ce0c0c65986f10b4a14ec3908c0b235a040c870814e8e43024c35b86bb03d607b414c82b718c11c4e03382388de31ae45e280df0b4a14ec4e144ad81d6036214bc09919b60a5a181c56122d10a5e04c86b90606325c1cb848b095a40ec03b8b9f009a0e5c641806719c6072414b88130e2a12240ab8c172366465a244c0f100d6020c24481e8852f01dc5cf80f101121c843a58297053a450c85981850e262fd2256cc97195a1b0435e86bb059e2f441508a048917486465644898d0619ec35b848109de1d02181c0990d821ae4341867b0d7a1adc3ca903b01f2248453786f1011e12b4035804d0606122c0ab89d0860729bc1cb80f90d7240ec67181c901121b0435e86bb0ac2321c033873d10261c0424480cd07b60c0c5388cc689131ae481d8d070d7e19cc35b86bb0d0a1364249848919ea2aa424084cd20be339c29b8bf90a462ac239ec0890e421d2c39e8296895b1ae481d8077095a2e9a378c3970132338c0e480890d821ae435e86b70d760b3c53986f1054203845008869140615842498c87019a07c43a84a7380ee1ae435d904319e62de2537c39701f21ae481d80770d821af435d8685171e32cc0358561091622dc0ab825f0596318450082a3178a013405c90b3010640dc3b98beb195232c42918aac924303e435c903b19c6072403b86c10d0619ec35e86b7171a32346398c9b00d6019c26d85610916055c490808f009a2746041825f09020b2c30280b909ce195a490c6b92076326c0448bc101c2033438287fb0fa6165c64c853f18111e5604c879518ea0f7c62047958d82026467186b90d7a) (q (ReplayFast.packedGroup 6 0x204e0459194902302348d2480f89b643f2406c0872335202e34890549013024445948078d7641ba0b4c1c102d1200603791e88fff07048f747fd8382470a3fdc087117d01e6031807880eb018c03a416b811205aa11bc067046d028e04380a2814f021c053427d811609f20b6c08902d905c6044817088a301a4228444f80d2113a04fc087013d12660468498889b01a4226445580d21152229c06908a508ee033823a847f019c11f423d80ce08f20a7c065029d05260328148829701940a5414d80ca05320a3c065028d125e04684968143021c05040a5810e0292140c08b0501126e046849a84ff022c13f46ad8d221ab23fbc80f100d1f7640787dc8db3203436c47e9901a1fa23dfc80d0f7d1cee406873a8e1f203438747d99022477a368c8110da11e8640887f68f1720443d047898f161e223bec78b0ef91db63c5876c8eb71e2c3ad472f8f161cba3e5c7d90f951eee3ec87ba8f6f1f643db47ad8fb21eb2396c7d90e591fc640087f08f5720043d547df90021f7a372c8170dc91fb640b87ec8fcb205c3f247858f0a1ffa3f5c7850fd51f5e3c287d68f871e143e147938f0a1e4a3eac7d50ff91f4e3fd87d28f831fec3e047378ff61cda36ac8130da91e3e409878e8e73204c39c466f901619ba401c8090cdd1b96401866e802b1b9400a46dd8dba005236cc6d900291b5636a80148da31b4400a49c380ce2cf24dcc10300ca443a383c1bf0e0d07fe35081fe92430eec8494905812641fa47bc09320f522e6049907c8d671a4435948a380b641a2450c09320d921a60379032906f03e482640bd811e02f205cc08f0171177634985dc869b1a5c1a6434f8d2e0d3a40ac06d2049129e04a84a68957025425546298d6e18a2126c06d04990a6e049829a8527024c149429581260a523d2c09320590a66049829887671aec1d945338d2a14ca2bbc6b90aed18b635b862c8af31ae42bc457b8d7215ea2bac6b90ae9020e0358082816f023c05b40b5811e02d205dc08f0175176e34985da8bc71a4c2f145df8d26177a2f0c6930bc114e634a85388a6b1a5429a45318d2a14c229bc6950a6d18ae35b862a8c5f1adc31746278d6e189a1a5c69706950d4634b835086931a5c1a443b98d760ee21dac6bb07690ec635d83b08f33024480f417d812205f20bdc09102f5060604881808afb1ae42be446180de1182231c06f08c51e56243817e86b7024c1ad47838d3e421a3c0c69720b51dd61ff90568eaf01b480d475180ee2e8a3a5c077173d1d1603b8b9c8e7b01dc5c9471f80ee2e3a38cc07717551c5e17e80d88e0f0224080818702d51c162e280348e0318d436746ff8ed21bde40087568db7039456241b589a2411a0d9c1b50d9a06ca356c6a10d591ac6044839705ca07c414086af8e9a203438b85958392019c1af9196892b054c0f044918b521672039c06300e51196232814f09171c6c11c83cc88cb16543c083cc88bf01bc232439d8b42168c28a857a84f703e427d42398faa1e0a0c1c1831d360d5c7a9418386be0d54753417fa1ee02620b2c7850f490336408871e8133059411c80990e7a334a04cc09902c605fc04880770d721aec2458183004603345cb80f104f6467c6488615052e324a13dc0990916442c0668bc921d2065c5f78041181e01940b28ca5047232ec35c86bb0122060c0178185011a1a1c33d83730d7a1adc63d835904f6324414d82f70cd22a7a13dc2d901c242e4150917c819b122c04c90e9032e442c04681630d0e19ec11c837302fe059436086bd073a46c4249848f019a467c40a82cf092201940e6845f04a62eec4ff835718c62fb45e3804701c209ea22fc09902ca122c0b1817f019a467c1ce80f10d721aec048818300461b6c14bc2fb01b1033604c81630d0e19ec11c837302fe05948d8849309161ae435d8091030603f4885808d0ce61a1422f829719c640ec3ba86b10a9e12440a387190ff61c14066849501c20f6c5e34495996632c429f8a80892330341ed8c0a891708e40b2848b189232ec1f28ca48917059411c848b07be0f6c623448b988a0f74651423982ca026403b8239173e334c6568c1704b2097c6718065190631a41af81ed046e1d143ea86fd0916442c8748bd1030a123604380e1054a010c04f448b8132059411c848b19a508e636086730d0e19ec246825904be0de411c815721d2065c1a786730cf61ab41c9423988be123424a8c0f18f631246528cd918ca070407390a703da0b64046816302fe00c407e810517de011c35790bf0472124437046af8bca17ac81c8cd0892b1a1c33d8379011a058c0bf91b1092a117c67186af01221ae435d818301fa041437b8c41187e2f841af81ed008e08dc370c0150dc21d1237bc6b90d7602440c18105039a338c1ef845f18ea2fac63091ad03da43840b446af98060f7c605448d80ee2e5c3cc839d811a43a40cb8185221601dc35c8b8f170243bc5bc8b7d05b601940e68041073a027c37b88130e02033426d903b174d0e7603b829d0542461c5c6416981fe051a0b2c09902c605941ce825702ca467c0b44489812247a20b2c099012201dc36086730d721a1c33d86bb06f2059488590e90306065c017835b091a303c5cb8c7b17922fbc648826104ba460465d834b18ca463c1ac8488891b024435c86bb030600bc1ad803121d2065c885816302fe) (ReplayFast.packedGroup 6 0x25404885150af544de01c807523321fea723c0d507a137b6723818d1bd944d60c381891ba944be0c58dfca2571a84847512580b202e2100c20104061a3a891c68f040641823b8c08b05ae1dc2890cceb078a02da24dc4d907e6115488f849a8da3019c0f686d0a23713741f985ed08a9445e0819032a21f129c86485831a05442e04684db0fb1442607080e71a3143f60968350856703b415980b8a1e70ebc0bd50ef85d60abc871c1f5052543867ea91ab1f5943160288082a183145464b50bf8b16318e2868c6291ab16cc2e948c9a0de03640489060918b2324462841111a92326209840d119142e63d987eea16730fc22650b18c5e18d425250af8aba42a63e186f2a12701bc2a94ec19d7e3b042f48e98a0ff158424b507d80b6050283dc5fb049941de0e3810302d52fd606e803917ca16a427c818517e92b0e0248ac2a0df024c17a80d8a0db419483390698c6a18a282ac4770a46415403a506381fe040c6e3505b85de0f5a82ad1730231414626880b90c7a13f2826c3f120871b54375503786a62e2a819c065225540b607f818b204b071c0b591a70291407e02f8034a03707bc1519192a01f1704353868e9ebf0b5c0f7829f04f93bc627085e7089d3ab60e0912f02993a9e19083c306953a6e1d788b88e571a8c1c1908e8973027425c872b03250eb61ea83ad17c10b0e1618e9181da02e2745c38f069534462d885d08fcb1f943ed4d0f8b1616b2686c1290695342e2c386ce9a0f161c2984d058d46423a681c5150aed0516082817a827f051400d813e9a030bd41eb4cff8a1e14c267cc6310d9d33d61ff905899e71d9c3a44ced871a1ad264dc5bd04361772220cc9b096d10de21b801f088133ae07780b899cf0fe421c4ce3a10e337e33e85dc99b71db419d4cd98b02143c2994cd58942307a669c32320c1332e2178536998f089c1a64cc38a1a14d2660c7b30a4932de34485dd0bb6017c1fd8438996714342994cb186420d32656c7ed0ea532ae84a874899531aa41b94ca585160eda651c5b90c4d32862c184a10ae9327e2c28c9699371fb43d34c998d52153a64bc1770aed32562149076992716f42dd80349923143c2ba431186120c42647c3bd0d9d07760ee80d8991b04dc1a74c89825614ca643c115032532163d78c838eb60aaa640c227069131fe145862898f716e42ee4c7585160ec2639c7ab0f9131be18d839e986b07d414a4c2f811a022c6324183986a060c6178f5e98d313d406c4c658b66186a631c1370a653186282856898bb0bd41d783d88e571eac3954c5980ce1e7486590c3224e002c38944ad811e12b262bc5830af5315602c80b683a307440e38c5483a3074474581cf1de107460e681c903a23a425f2c0f917c931560e581c91d61314e1f984731881313e07c80d8989b063404f4c49807e039423c8074988f16fc3134c458b1606f2621c03f08da31062278c3f90d601d261dc04d016d30de17886650cb530d60c18eac985f0d7c1ac8fb8985b190c26b4c2b8ae21e62614c357028d2ef604f8bbd03ad308e34781f7006a16ec1184c21839a0d7c0a34c1f8a2a15fc2cd8574983704140cb817a977718cc5dd4aa3a2b6453c551475f853e1d7a382c03d00e917de2e387048be317c42fb868e983317243474c178b1e1b3a60ac40308021a3a607c3c3069130361af859521be08da4e1c35f1385302e4fb8438981305042c781b890f3143429842cd85860b32140c8790501301e1908348980701d4600d19901412ffe31a862c97f316e42ed4be187aa0f5c1df8be0938703fc0a3871b2186270a5fac4af01412fbe33283148ccf199c3674bed8b62174a5c9c0dd17252fae171912697cf03dc27c84fb0cce411a5f2c5a903cd2f86194906097bf0bbc8f44bdd81e62f6e03580d897b304f40a2810706912f5632f865d0b7e18b25e7c50d0ee52f261f7844c978f0d4c4e14bc5872a0f525e0c1d701422ef68ad8732977716e43164bb78e1e1be25dac5bf0c0926e61ac89b9175f437c11e4bab8c6218b25d3c18903ad2e8e80784e320152e7e066816c94e31bb4387912d14e201d25cec31b07312e5e2c68532972700e40394a6f813e29bc37e4b8fa0ba1b725c6c1af0d9d2e2e06983d694e729cc37741b181de06c426780b6970f0fdc21c4b85806610ea5c1c47b238d2e0634886ce96fb31bc08b4b7985b217a4831871296b3052459ed1190e1518363a387eb0c192b2e2a1814e959317341094ac5805e08c2561c52302312aee17e865e957305248d3816c956f14ec2f2845e956316343674aad83ee08c2555c3f720b12aa63728764836b02dc0da81e6859b134405c42c9859a1b2c16441ab80ae03ac16281ab01692a9e17e83d68f771eec4014aa5a23226e2551c09f000a09f2549c103037e1be437a912d019a051c0b58353072a0f42373c3f7087519be1b086e70cdd2a2e07784cd01712a1e1fb843c950b03bc05a4a778c6e0b3a539c73703ad29c608c8557029129be3b18304945f0d4c1eb4a1da1b201ca501c09f1403274437c475f85ae07bc3af827c93fb06ac0d686ce93f316240f349f787fa0fec34744d580ae0b1c26a80b893a31bb403949cd81f213e21bbc5a903d10dbe1b7868106ed11960e884649397019c85f49c981be452245fc08d19f122ce16c92268da701a436948178382445a2a6c54d0a9d))))) (q (q (q (ReplayFast.packedGroup 6 0x34fc0e08209053a0ef48d88d4f03122ef402182231ac10826036806b1ae201bc6d785eb146e169c88b85a91ab2037c0438d3f0382234c69a86650c0636fc12d887311260b9c2708d610412272a469c06d00d635c40378daf0bd61b2c06f80871a7e070406b802506020b6433488d3054235fc149829507520efc3278d4f03122172469c06110e642dc8f788d2a22f01ac5d0806f1b5e119c3678dbd244611ac6d4510981a2005c8908ceb1aef18f436749c980de01ac4e48d771d5b36bc6c4cda908d636f26bbc9c91acf01bc0358d1b1b4e11d46d94d6387a2367a68dc06b1a35354e037806b17422e6c2348b989a3711a42378daa9393490491e88e90b5228dc2338023002e009425d84cd0996491c82283451392096c69a8d531ac6050c2178231056a0ef48d88d1a9ac7035c01283c5033e0efc1498d1a9aa7008c00b8025205e44f409d4d1b80d6442406b806d070a0f446bb8d471a7e35c46ac8d251a9e35fc6b38da2939348f492088e9095e12ec26684cb08ce491c51b9045068a13a42d480d701a2008c00b8d531a3646c469a831505620f1409d80d700da01ac030838507a235dc6b18d711ab236dc6928d611a9e27246d14d7780de01b40358d3b1ada355c6918d4d1afa367c6b3c1890951358e036806b00c211bc6b98d5b1b72349c6b18d511b4a272617289c89a6b01bc0358d349a37035c06883bd062a346a6a9c06d00d647ea4e4c08d09b227226a3c06d00d611bc6a08d731ab636e46a8854105b2070404684d9222d28de0378a369a6b36346c3846f1b15346e037806d00d601846c38d671b16354c69a8d891a3607042a0808d09b2037c7568d8507460e846a38d7705be445a923c027002e1a54349843ca48b009c00b84c90a5e10e2474c06b00de36c46dd846f1b811e5603580270eba1d2e3ca874a91a7111c43748c5918a234c20788e8a487009c00b843d0c7e10e2920d201120d48f691e806b00de181c697523da45648f291fccd90b493b460c48ed0a47b01ac91e8d3388de34ca91ec06b1a6148ee2a08840a4731e6c865905d224e00240a4513d878a44f291bc5b70bb9272602189c8a46b1a2433e8550a05f008c00b8141027a1a5c817523381122722918c08d102d48be1729106a45b1a94903522b88e611c474346079cfe11ec73d46038c0e19f430152298b1a32ca7e1d22908f611c47e152299f8211cc7e55227801a1152768c039140202825dbc18d176d37ee9138ed1031637ea913c18d030e37ba912ca1d0ffd332e286858d199547be35291ee9d5b0d7c1728eaca447009c00b863b0c7210ea910c3f3092d350e0e391169a57008c0be91cd2149244606b83d690fb21f444c820d1221346668b8d2b1a2a06246944d179a2e34640c58d429a2f06340c38d16a43f08342ea4bb781422edc08c521d8c7618c42534c4180260014620521b8c72176a20bc41724331e3c37552178b62173a909c6410d9d47d6351838323e948463518389211d310e1f78c42a41f1a84903520b918e155c479520980de01ac6df85ed1b5d481e03792058a1a1542901c6a10b45480635a8391108547fe1c886b4a12308fc86f814ea0331ae406884f91efe4242803c0d103d13dfe06884ff0c7613e27bec66504d53dbe8038f7d1ede179c7bf5007a03240142f49006a03317ac2f69018a3fb081c8fdc30104cd47e61dd86cea05f0f0c81751f78b0a1b3a8fac06d23e30c841ba51ef80de01b43ddc5b70c09151634c87bb0a8947b631186250bfd47ae3548c14a3cf0b6462c51e585b2272a369c6d30e25478e19491df877a0eca8eec3ef08d211328edc1ed23b30b9c38951d7809a03a404151d581a619828e9c4c523a30fe425251cf8202062c0b645718ae242928e6c3bf205d472e2b08170a393071c081814ea387145c8dec4070d1d46ee2b99066a36f0b7c11f51b5839a053a8d9c5ed0ff318540f887f90e2546c60cf8144a35f0f140dc8c45020a42928d6c7f10f9120b6411883d022a20b2393c7270321065604e8194a35714348d4c6a90d1d469622f8484a343144421d519b8d460e1c8475197882246562d985cea31f0e04753518d8d961b240dc81b700aa02e28c5c4a109ad460e2db85daa303182c2d885cf22ff12cc8bec7ad0fc1339e2ee85db00be339a216c3c50c8602cc167441d883a10b401a4195832a1f14294517b9ad23d3c2368f50a2f33cfc7a986151eb545d62d985d119b7336c3f1422b811e024c320822b05a145ce2d484f8a2e3423c8b7c0d5012a024c33e869f0c5d45b644d811510c115f604a80910cfe168c2be51699006459e3db8524a2c31edc401515f8c721b3a317c62d0c5e18c432f4e578c9e19a2722ce571c8a06246e9515d8c6218aa293c5270ed5455e3ef8768a2ab088c1644e5586320cf2386c6a50e1937e62c38cb29beb024c6fc8df50312062c72a4df59bf2023c0498dcf030e37d28a8c0d5012a0f6404c5143891e158a41fc095012216048a1482f904a20bc08a883ea29316cc1399147891e186a8a2c76d0f71302604780290032024460481b2a287143c2bd51358c7a0b3a767c7f10ef13b2e3ef85ce9bf3023c04980911bd23b2c0c68e4098a713646294ded9bf237b272cce710316388a6fcd1351cb2062c6fc4ded9bda3b3a293c7b70a4d44fe4e88734a27b10bc118513b9dde3c540c48e22a273) (ReplayFast.packedGroup 6 0x1812462c467118921760c2885c90e70d7c3fe485d94e601ca40ec5970fae1c722aac06f068b1a2433e85548413008c85283bf02f9078e23380d1004e005c1a281e30412207426484390b0e13e240ec06f00d6181c6c984771f79181e23884691b2108260f1834508ce01bc0358e6d1b2e3f04922846d1f7d078e1a282090b26424c23380270046005c0f185890b16161c21c881d0c0e050c1c5813c903b008c00b881d028604f41c7887311f12076037806b103a34bc23b8e72903b11c42348d2c83c70d1423380d100d613e42c881e31086413c0ad460780de01ac6988e7b08da39d20f1c3450d7e1b2423380d109f21b1436690191a56133c2c8858d099212bc1048593212601ac011801703c640bc0a1838f103a181c47985431a7e11b475b481d88ce482c43988e08c0f01bc0358daf1e3638ac77c80e31da1078e06881a902a6078a1a2c60710ba11cc2388ec704120d14303885d08e611c46938593212620747da4d2780da3dea42ec60700de217467bcebb08f63afa42ec607041233dc69385932126217429f88411ab70e4447c485d80ee119c0378e7b19e221743678d539126246240ec4df00c2073c2a1881d1a8f039416c87d920661ba400180729a4f210c1c8890699ef2f9c303c06f00d633dc1a282090b26424c3038d531a4e01bc0358d469aa7119c06884f900de01b403580611b1636bc69f8d7109be073c6de846b0bd636a425d84cd1b6e349440780e123cd181e104806f00d6354c6d78ba10ea2164c303885d08ce36f42358da911261b3a6a9c2090b26181c42e846700d6359c92388931aa611bc38c86ce9aa7119c6b392471a6b01bc699c06b0e8a1b3a690c46f08ea369a47ad0dd01311c7e8a5871e90bb21742d6460780de01ac47a434580de01ac1a2860711eb34bc6998d308c0f0d14915806f0c0d0d16104834500de34847e185932126119c068806f00da096c42e85ad09fe13e433286031a6a11cc2388f7b1d8e405c2a185ed11e934d6037806d123212ec6a9847b1e6a3c6c75d8f6d200634d47fb4d5380de01b48048f371ee23afc78e8ffb1a6b138c17392309a43164c849846701a201bc0358d2110ba16b427f86651a6a36bc6a3cd3b0a7e23ca69ac06d00de180c2c9909300d6349c69f8d712412150c47a4d278a7a23ca690c06f00d633de6c98d9708de366a5f3c06f1f850d161a28208923324647f5847b1fd9246623b847920010d16233806f068a491c6a9886f8f2a209e678847719b91e56236847308e23fca1a2c7950b26119c36783450b5a3dfa1a2c7950d9e035c0688be70cce190c18a420988ce48f49208209068a11b4238882710de119c2368471104e23a4239807700de3fcc44986cf12323f0c06b80d100da096c79e8f211ef63b1c01e80e3038201cc37486ef220a1cdc0eb8cf7062a199480b85ed23b533de1de82c1236238d40c48f00904f209c2d38ff0978b07c44e5486fa47a4904104834508e221bc48c847300da3c847bd8ec71f6a038c0e087fd05b2441c1a989111fc5272616f901a923316a442e8fc891d7455c2ea486f88ce11b4238886f11d3491c672486f88e211cc236807708ce1b3c4498ff2868b4904104886f00ee119c037806d0b4e16a41a28fc11d763db478d8cf101c6070480084791fd6224c36788e91f5a0b643fe910706a63f5455386690c06400c2f4891891d301bc12d8f35007a01bc0368f6d01ae034403986e90dd6441439c88e9062a199480185e923b523a60f6829d0562084c7cc860b11b30b7c8a64345841201bc7e1820908f611dc920923d10de16a42d3846700de3c747f6834511b224447ec48d980de3afc0e080e300da48bc7b8489381a2132c91184fa868b01bc75f81c101c633dc0368f7100ee035c0688023002e0d4c3fe8faf070a224c27d84cb0d9e0d1409d83c50629224e0378ebf00da3dc4332900905ce436a439c55711d521be0378fff08f6401242ec1530046005c1a281a70275209e01380170a5e16562c4843884134904474806f00d616a41048d931a6e365c0b0923b2256213a104d241247a23a42d485a7146e119c068806f00da01ac0138023002e272427d8209104e11bc23a8b9b1ada355c6d39109087210ec9118d23208a165433286031b6a17a446c88490256217404e818910e6219e6a683bd02f5165651b806b00de2e6c82283450b52355c0368d6d1a76008c00b8d3510de088c2ca8d4d033e05ec1d4813b074635f41c28d9f05420d7c433459581be01ac0378d3b038201b46b680d70312075c39a8733225a440c2ca9077178a367a437c06d00d6099a413c20901a2119c27d85a7146e01bc035882710de354c8848d2308d23482437c0d109f601ac92391091a4d209e036806b1ae60824037806b1b5636cc51b8467248e034427d9223208a009c00b8439010e16a403580611a82356c2a081c101be209c3328dc305ce13842f68892904f01ac2d48d5b01be35042a084672446008c3348d8d216e445c6c082a1104e21bc095859b02fa40d46a3511781ae009414982950752188c6a350b780d616a46ad80df1a8215041de83c5236235446a38189206a166c42c4dab80de01ac469cdb308d236aa449d0332472004422a420980de01ac6d78d8900d628dc2d380d108ce13ec5d091091a4a009c00b843b1b7a28dc2d39117068a16a40358d5901be)) (q (ReplayFast.packedGroup 6 0x78c03782c30e8a3eb423d8fae8e8b119c427924702d2078c053885700de01ac3a2846701a2005c433882709f24484823485790ae0394088846701a201bc036806111622384471847b1ee23fec16c86db0dd21bac8ad8bf510b64012471c0e501a201bc03680611eda3fdc16c86db0dd21bac8ad8bf510b63ffa470c027002e231625d9035116b336421c48b19c5a11ec715485b839e442a42bc06f19ed213e053806f1231151616c8cfa8587209c2a282c2904f119c0378d52858701bc088846701a2009c00b82c3123213e421c843b0b5614cc34484a984b61772161c70705860c04037806b0e8a119c06b80d100da008c42784a903ce07845f284e920920ac41de838502f60f4441381d108f63dc475f8f9b13863f62254c3c50951213e06890470cce13fa254c18500de1c1c161830100d61d1406b80d100da009418a866709d2066c80383bf070a0a4c1e8882708f63dc475f8f9b1df612a47ec482780de01b475d8e2b21c23db406e83f4858701bc43382c28e0f03442c889f88a8b119c0379247104d0b0e23380d100de005c05b82c3017206b41e28d350d2a1a4c92388c519b905a6053806f02d23c74037847b1e350fd60e6922e8753147c08c435d81ae0e8c1e8416981ae01bc0b481c1037e070c7468eab06ba0e8c1ea435d82d2070403781c51d7a304c05381e300d61d14088846706ba41142d3885702b629cc0de882286bb01bc071803b08ce034427c84af1d7e11e475a8073099a1bac6f2915b047105a605381e301c600ec23380d100de008c42784f91efe12bc0b4835d07520fd469a85910b0613240be8dfb0a8a11e438386f9047238b2383c0e3007627422a2c0d700de389c75a8ef5047203fc54986f91f9e44b461043f58222119c03786930d8a491c6098cdd179a06f407f818d176e104442d43a981a2119c7bf84f900de133426788271a690d76068846709f2029c03781e300da0d7470384cd1ed211e47b8435d80de01b474c80ff01a213e425780e30076063411c86f914e23db20b4c8b108ce034442784f9095e029c0f180e3007601bc0b4847906ba38b20b4c8b108ce034442784f9095e029c0f180e3007601bc03681691c0e0d76500823882d322c423380d1109e13e425780a703c6038c01d806f00e61ba437580cd22b608e41ae8e27097605a21aec06f06ba0e541d487071bdd0d7606b806d00d6009414988a10562099a0b4c0e3007601bc03080730dd21bac88c910522b608e46f28e2d1c52383407f87ff02d211ec16f84d5229a0d74885850907ea1512458c0d108ce213c27c80a700de219e2668918909f029c0f180e3007644fc05381e301c601bc036802303ae06140c6884f1c0e37ec6f2817b10ae0e8c1d48e211386383242bc185004601bc0f180a7109e37ec0be857f031a119c42b88931c4e11dc715485780de2f34699484f830a01bc035874508ce034400b80b70b121334260884f10ae3374697485780de01ac3a2847719e2034400b80b70b12119c697484f81a2061400b80b5030e038c01d806f00da018401182b9058a0ef40bd8ef71daa3b8477a8edd1d1a0fc48e280ff09aa1baa053c06f00d6078c6c9884f014e36ba11cc18d0471135604581f10da908e606f80a083471aa41bc40a780d601bc23380d1004e005c0d1851f0a46369c21c84d5047227e4053423980d601bc088802302b62d6442088431a9a154c2cd817c814f490c035806f17361d14367806b00de34ec07f806d1ada008c6c881490e3608e40538d4d02f636341ca8d9f05ca0d7c1e640a780d601bc69d80ff02921c54869915b004e005c21c84af014e133469140a781fe0104816818b014e045c1ca829d066a0f1a26ac4670346147c013801700de01ac2918da7087212bc9218d3b01fe044406b8025030a164426a8d230082219c42b8d4d0376071c1df83c502920a4c38a8d7d22b6028405380e11a4d219e035806f1a4604446ab81bd01be219a42bc06b00de2e6c3a2819b0d9d13562338027002e133421c41a380d601bc088802311c2239c69184d51a9a05f40d1819902b620f4659884089ab01ac037811111c2239c6918b9b0e8a034400b84d5016e02d43218857099e22c44788167191e22d2458c6432452238c0b38c8f1161215e42c922910ad2d66035806f0222355c0ad818710451356035806f1a7603fc0e381490e2a434c4738d230222061408c8049008e369c6af84d502b620f4420858f1965135606884d500d601bc5cd874513f9239e035806f1a7603fc4738d4d038e2d646d548e7808201ac0378d3b01fe01b46b6802302fa42940c281190e161c3c88c86f9184205246cf80bf075e027c6968d7c91c301bc66c88e10aa6166c4734dab8082062c08c4d9b8e1e1c8a6c6c0231b193646035806f1a76008c0e681c71b3e35346c6c19b074605ea2cac027002e161c2ca486780d601bc69d81c101fe01b46b680d700c2219c0eb87350e6644b4881816918420d4c6cf83d1072a0e8c3838d4c90cf01bc035818d1a460344037806b0046005c0c2818710ce02d2427d24103c604444274d6789620282427cd6700d601bc69d8daf02b614fc2ab8db1109e20f42d390870cfe14ca6c0c04101be2eda6b3c06b00de34ec2d48db10a7e36ba697ca730d9d34b61508d278546361c12d8d5e94e70344268910909f523e6037806d0d4a) (q (ReplayFast.packedGroup 6 0x162c8d74bbd81be2ef2614c40f2301309e07181d6938707344e14c0d85ca3032479c68b11e521060478840889318dc2244919820236aa3cac795123130960e591ca9827160c8c54bf58d2a46aa5f3c0ef20a12f360ed8d0e976f0bbc4e74b5982064092549c041189929ce0e68c2890270b84409481189b22042407c069101d203601c880c924f16144934a37878634322bec6a10af9280e17d907a940303bc89049f98b0a4302487c63918f50b3607782cc8ff703743fd489581121adc35c808d18664194618808b184e467c6129215187a1a0c33d889491eb1adc06b80270d72432447a49058646241243dc633194508d617a823484570f0411548778252463a0d8c05503611e9617987a490db1aec8a8475990ee18c4319890f10ca21b4043808d011618dc3ac887a90ef21dc49849d196d2129c28783f90a6d24565b484a70066101464b829890ef18e4432887710da023404384b50f4e1fb46178914930f17b4369492782ee15e2486c6cb0d9223760bb85770d1a418243bc86d011a021c045892710ee18e44868759841a0aac3ac87ad0969236e044808b18dd235e17b80d8912b17b4304892290ef249c31e8876911b0834155486d90da18e431f88dc90db21b446b863b121d21b6043808b111a21b431d8635124e21ec617820d19061fd2436c88d010e022c46e886d0c62083446d82ab195a30ba446c63d0c862372445d1ff1051219644b8631112a18e44488c2f0fe61eb404680870c76222425b863d10ca022c3fa875b11161734155488b8c7222443188895185e1fbc3ee85b30c7622242e787f30f961b24044808d0816104c445888d0a6125ee33f9086911b14042878569111924161dd83b091ef444c000800d216523ce1d983b9077a2412478c68b0c0923a62dc86330bb9239e858862891c7039436948e18d1a0dd2458c32307760eca450c3ef08a1224e07780ba90cf0bdc311865a8da73104369485d83e246da42dc05b0285216620988d490af3964777435d86ba44bc769484f8b0e14ca424c69916e1210e4d1897b0826261a3a2c0390e8915c60868570908301ac0748716907b437c0a6483b83da0b9411b483381d230ea416c50f0aed209e34789f71047170c01a481987ee415a3a8c1fb11ed1d1606e8a028e0f15cc2d046d58b160f146bb460783e60932224c28b0595111e8d38170814f17b48ec4061814e0184223847108e63b1a223c06b1a7e11bc6a044458b1a14da1d0c199016d0b0e2828524847315cc0be4235874222820f1c1c101ce40ca051c35318b901de29d87fe80c30184053847308da11c47f980a72482078c030806b0222028c0ad8239046a119c238846d11d211cc03b82c311264114790806b0222056c01d8445041233642238833077e0eec41644478382038c011839510ba05ea222c06b0222056c0d9882306bb06340c38df28473164c2a190931081028e0f192410b52029c03080ff014608d6053847308e2404a051c1cf09be150c0b4871d0fae1662030c1e300c2029c2a080a3046a08e492085a92126356a11cc06f1082154c2d48842846b1504088846700de01ac0ad88410aa628dc4218df90b36346c0138017248e0b0c44982351a5610e211ac11100d6345c0d9882280c3078c07f80a70222119c03584451ab2056c0e080610892111c26c8849108205246db922d0e2a238441e915b1b521034024883b04721304692406180d6078c088844502b635645d0806d1ae21d44053846701a20184303835306be368c6de846b1b5223841618db71a4a0fcc11a818d095e208c27c8c4506ba06ca303c819038201ac5d0875101fe119c03086072252037c36a8d248c0f01b40358d7105b20b9c6c58dbf0cca212a222c46701a2078c053860709f212bc27f8f7f00da01ac6b880ff0146079c38381850e8a349402084450a76209c38a871b22b6430c05080e11b1619946df920904b6476c6b0482780d62e840368d710ea230840a48da3038e353c6c686ce888b01ac05380d103c6181c0f3846709f21c1c3a28d25010e01047bf8ba100da35c43a880ff01ae018401288271b7612442af86cf03360f141df8d4f0526071c8e78d7f0e461c940f8912d0dba11140a44827814e150c479474580d62e843a884670dab0b0c6c4460781fe03440358023002e16a48498dbb039e137c2a1816910821c740ed87d710b2165c2af817d1a9e062c2b08d251b6e165626080b6814701ac5f380a70146181c6cb40a383c601ac5f38d3701fe01b46b48b910e7a029c23380d100c20b0c68e8041104e12bc25d84c91b2a13641f9859509fe08d46aa80a30e2a30843a28d8f038e35246c684d58cce09aa051c08700da01ac6b480d700c200943d1915b0daa135424c81ed1af2184c6ae8295053a0abc05180e11b051d165f3806b03c634dc05380ff029215046cb42358082021c07f81c10472037c37c86f5225a1b643ec8235028d165641384af03c601ac5f384670e7a2e441618d1d008234dc07f87451aaa16540e082390a761be489681488e8b2f9c05381e3022201ac2d48d9702be424c3a2482797ce029c0f1811108ce03440358027002e13e421c8df90b2a16a46cb815f0e8b366429e88408b2b01ac5f38d37014e078c08881592476365a161c89301a2005c26684f9224216543674169839e150c0a440a7814e01bc7e18169014e) (ReplayFast.packedGroup 6 0x16c418c837d19b6174a46ec4b722fa174a292c413013a1eba1f1ccad0ada0f8c4ed8dbd0a491f1602b80bc8a4b0f8c1418cad149e15b457c8b27142a2c6c04e820d14b2129c019801f080a02f41188d0f1c0637fc588853d1c010f8e656856d07c627bc6de8283195a15b41f189c1137a275c52c89f513d2083420984a710b200cc00f840507f21f841188d0f1e623ccc3db89df0a0614f4292456d8b0a0efc46e43e39b7a0a0c1f18a67090e2c2c519809d16c2104c3d7857f16a112d62bf8b80880f10148de43e39b7a0f8c2438cad080e04543e286cd0afe15bc83083170d022c0404e856d15d60cf43b487ab09692bae1bd8de48f8b0f8c2438283080e04540c28b4f0f8a02742b687af081a286e57584ef16951f1652c8b0d160a08342538033003e1014687814304622bec72f8e630a7a39821f1c487050632b42038115141e0f8c366856f20c20c5c3408a391452104c61d833d0ed21eac25943e3880e2d3c1418a0f022a061452c86bb147228a45c08413094e007c20283f9028615dc6878e731cee058c1d18a1b0a7a39bc1f187c48f5f045425b87a90f5e1ecc3978529190e14040b185768adb0834209856c9bcb423c5b34407880e36f669584a6880f0a0c0c28a59090e29b452e8a5f0b66292c20989fb013a12dc3d487a70fba1fb42e786170c8e224c27784a7086e101c7138cfb0bce298a6d8c09d096d36be2bb8dab8cee1b3a6c8c20d013a0aaa19fc76d067d355e0ed8140995b0a0c2538033159b32b414a44c780ae02da141c3bd0d762b3426382831aae2e042b783b520c20ca46c883d69aaf2c9c566828316ea131c6ab4d95a2ae0cfa6abc3bd16ae29b46ab86931b2a369e08a89f49b2b2c345b384131b2a21646ccc7e10fc61db43db866d067d36561038d93861e0b2a6c8c0d30612129c167801f016d363e16582cf1b1b015c3fa4a3b861e088c165466d8cda14a23fac0ef016d14ae3db852a8adb21648be84b685070a0c59386911aae2c5a141cacd098e0ef435d87f50d222e046ab856d0ade28ec5a88a5d13ca1e0c08a848704de2d2c63287ef0ece0a1c6ae828319ef241c547428385060ca467b4d5d880e17223fac7f50d26355c5ab47f596ea09bc56684c7090e2d5c2bf8d570cee15dc0b18a6d161a27d408a8b6718ca104c3f787f50ece1ecc3978529031e19b41f3833c9477357451d82af0bba362620384a69aef19f42ed4d7184da20cc1694d5d8b6e176c6adc3f9094d355e2bf8c8e969f14740bc857694b30ffc25344c78b0a05dc52c439f873e0ef426383bd169d131e2638d56959b0ef435d85831599355e18782ce9aab163425d85310a22143c8644c8f8d76323a6a9c095203a14c429983f9024600d23a0c0950a6214cc1fc87409a5b0fe42984d27820a04ea454cc1b0b59186e46688a906fa01821cfc39f0c3616441e280b31a5a352485281bb0372354c0ed8d2716a934b61e285910d761b3c3488b770b220f145a7c6bb159b1b3c535c69113e713a45ab461b969e2c945a7861b04de121c53589f3168a34b45664b4f9a4e186e30d83bd0d762c5c2c48b81164d186e1de86bb0c362ddc34886cf0b122d5230dc3bd04de35542748b5116ae121c3568b3b165e14143c18b4f0b6a1a6430d87ef0fee0c648cd8a8e9aab1aec52e8589170229b26a9d07d02820b4c00e82eb0535352601890c89a6f00c400f81409a6b145c01a4d3383b20502696c16718c242346374d279a5a19a41758d269a5f1edc3f04d2d85ee349a695c40707f2176a656c2eb1959349e14d80332191109e21391829a3716dc67d4d178446178a687c6a10a9533ee34f85fe99ef1a4435d868f23be1a8c1eb4c7b822a2512626c035066230ce28c868e966f1414630908b0a492a7e33886ce873f1ae42c1839f078a2a7c55e86ce953f2cdc2c18a9e966f025424e8b3701660f140ba8c33053631ec1758c4c992f31bc84a831e986700940fa831105a52cde2c18177153f40c42bb439f873e2c9451fc4e9162d0e7e1cf8a9f1946160c2bb851d0d1219fc33b85011a06127404a8487192e33dc67d8c33147e1df463d81f50bc2102c21390570c122cdc5668af316de0c6c83a85b50d32458251fc26f159a2cdc5b2831b0c0216cc5b7861b0d3228fa686c7f70fde186a67dc6b90b06328c24e86cf0562139c82b920d0cd133de5358cf389d22972660c41120e9325e5a884e916e531ee14d8c3d81ae00d261dc37b211d2a7e2c18a598aee19dc35c8c8e920f0df472a477d886608b42f0439f873e09bc04a89070efa325c65184e91876058c5668b2513e62964637811506de1ddc1bd8cf294b32b3454f8b2513e60c6c637837d14b12af63488b7694b304543bb8a578ece0cf23bec09509d224bc3be4a3f8fee1fba483c4e914d51df62758c3c873f160c35c8907073e1a4c36782b50976178a1cfc095192e30ec651816304de121c1cf8b51169616cc30d87f50efa31bc55e4a3b860619a21cfca3f14ae29642d9861b0fea1df41cf8317063a28ec1bc86a314b5241e2c186b9077a1b3c1438179077a130424e809518f61a4448347c5822a14ac3e2818e995b0bdc3344ca383f60bcc14d4c9781a60a6c017817a990704140a14c7b987a00d407d8c4d84420b4a620c50319821fba61ec28301b130ee17a90f300460362619c2f70cb930c616b91b2985f)))) (q (q (ReplayFast.packedGroup 6 0x6ea73bc1771aef0efc6804d2d883e389a688c3bf1cee298267fd1ad0c2d33ee03780d896ab14a46979194966f182c68847f1891e12ca292c48f08260b0c59b87b502c61fc42929060962f163c09b8539069e017c4fb843a960342243ed48b1982a117a2eacd2f0ba915562aa8b568f5700740178f708aab336c69683bf0d762d445aa8b1719fe161459d85051602123c67d855502c6409c3e487ab1d7612ca2aac55519f62d541df8ed10d02423c1c88e8c8aab33ec5a886bb077e2d5467f85851676336c580848f0c7234b458b9099116215544b58163166e421c2058d7699f72d4435d83bf16aa33fc2c28b3b19b62c048cd8d2d162e33ec7d681630a0a409c3e3876714ba2d5431c8ce3040e2bac5474fad9da23e66340908699f70efc19188b119f608bc0b98025004e3e62746c63919b634b41df8e8d1da21774198907d045233ac27c80f903653e6e0db81b900aa05027bfc6990a0645a24c7cceb189e06e24b5c98f12d522c645883bf0646418417a88070f020e0c1eb4ed18c723b42716c0f903d133ee1df83231cc608bc716863919f6486c2ee817323393dee28b868e9ed3434c3cb498f8aae263a2aac3bf064608bc6968f6902e6398c2aa8f7b1efe00947ccd1f51cbd3dfe21c821d0bbd3dee28b8f7a9cbf0efc1918e63006a397c06b83d712093dee34986bb0d421554347422f826608bc1a74f7182823b827b4ce8d14c2201c00e80330872177a79ec681211d34068308d01076539de00e802f1ced3cde1eb908499f718e47688cfb065e0cc420e4f3583ea380a799c5b70bbd3bde3538ef69e6318e491b4f1d8c72178a77bc4590c093bd625987ab0f693b860db81bb01d602e276ec01d006610e276ac05304cd3b4674688070bb93af611485e29d772c042068ae69c5b16f42dd8e2c9d6b16f410c85e08aab05dc04885bd0b7615547164e8d8d1616f45304e778282381a4adc95b12ad20e603088389ce7389c1d84ae595ca2c5272fce5f1c5939be82b86029cc702440158a6095cb2b942ab8b2c8aab16842aa4e5f81ae0a52703c3bf1c0d39661d983b50126389a72ac09101260ed2716c3bf1c4e00d4714c17314c1389e197833100693886048808f0375264e0f481b892b70df44ad49779326123c4bb4e07836e06ec07581e89c070bac14a4def823243540eb4de58d26457a6d7c6930d760cbc2de868e9a5b163c1df86930d761b3c31c8b549a1f1a9c12485b70c0133fe31c8b8099f7176c6d785e299e7415c30244278c7e109a66dc6930c7e1ea25b0c6a306520efc1d8875106f12c2e5b0841316152d3e1fc84aa965314346874b1b832e05f205ac05501692c1631e8c8e95df2d7c5188aef16d62a64106860b15d6455c6884adb8616098a52fc6bb14bd02b60568adb16d2163486484051a592b6e056850f0b022b6c69684a695b702b425d8ad38b0233fa531c42f0a61298683083b305ea0a5252fc32917e9291e34583b0947f1604287853119b228ce1fc805d087528b62de82190bb928a631c918294371a94347428385062352505c5810a1e27ee02f805b0a6d0e7e31c8d2a815b0e7c056856d162d27be34886bb06521a8c34749e98c7234ac25549e58d0218124edc3d70761270619483b8921b46543d7d1670fc11e9e28285031651065608a8194873f02b41cf863b16d112de3ea879c873f02b42b687a70d220e7c25b89e50f531aec8e647a7815a15b45ab476980be10f21cfc39f015a2d442b6c4e916d10e7e056839f1a5643221cfc4b7073e1da42b6439f815a0e7c5b4456d99e612de5b480ad896e2c84056863d0c7615b425b89db0f4e02b425b84870f5216cc3d7820d121a027446e840f1381275e1bd86b493832c5c48ac4ef15b5243631d8af88f5f18f450a47a98c722c6a3d3c4b7149d14961378c64896f02b431d863d090e15b425b89ef0c761b2453387a70f52149458547a98c722d823d3c63d146512de24384b70f4e1ea43d7820d082645fc42c47af815a18f431d856d0c7227a405686c9096e1e9c3d48487013a1ebc206863914351ea6056863d0c7615b44eb84b70f4e02b431d8639160a08343d4841115a613bc58047a9822a366446a452b8a561f823d3c0ad0f4e18f43c18a388f4f1e9c3d4863d145a18f42438a2509de30a450547a98c7618f450747a78c7218f451444b7815a18f431d856d1382121c056863d0c7218ec2b6890d0f52297c48a84130b66027425b87a70fda185c323863b14b229b46c48cfa8f5324544fd89c10826027425b8a5d0f5213bc3ee8a4693f718e452f49158c76292a486c0ad0c7a27ea2b6c6c9122a2432293c3191552241a1f1c60b14c102b60568a3f07c50a0e8ab8340815b0f8c1418a630a4e336c1df8583169e05dc2b685770d121a3440383b30bc20bd42198295015a00948374daf8d16201a293c3e309d2149a699c24506dd33de254908e995b0ca435383748a4f0f8c2738b5714ba1ab45738115165e466c28185570a4e33da531c3e30b06298c6568cdb89d22792656c6bb077e05dc6d740ad815a06e469981ba94c70f8c53184e916a1298e14183e319e61da66568cdb1bca0834274811519ee1da43ef88d50822298a6f2c4e91449336e8cd89f2995b13a45a54a6389ce2b9a523ca63148e182c8cb465986261962575c31906fa0cea4efc31906fa083419d49bd841a) (ReplayFast.packedGroup 6 0xd3c59dc12100692cae192832700692c5e1958b16964301b406b89ee951701645454b17865a00d2589cd410a8636ca588c8170cd2428c04c47f985ce1fe2033c0671a8d2c2e868837096030f541b84afd826e0d4257dc6a90a320cb43474af98b1e407401a81230a652bbe64c855315a3145c82c4a998d9e162c5ab4a8f8d520dd253ecfbb1f4e0f7c7884a6587b60f747864a4f8796258247bc06911ed28c602e843902820c844fb4a258b162e0250fc10702121a3a50ac6370d6e1b3a506c1d901b127e62c88c2c93df0f541b7490d8a3a15da475c3c50b7218dc145862911d605dc1da82fd17c123ae66d85b90c6e0a2c31684a507f2088c2f0487d8c6e0f1435b88178b161b3a280c98b0a0225d23d5d19b16ed12fe25f86ce8c371a9430045018aae265a19dc8eb0675080e3d582030d2a02bc2c5861b144a140434683170d020cbc19485330a62044409581350816421c118839312b63cb443e89ef1aa63f1c2aa8817146208345324817891e294c6ca8a1e8aab05dc2bd450184061a54057861b144a162c35d85011bf2143409a85310aaa1aa44fb8ad08aab1eac35d82030d2a186c0578a250a0237e409a858b0a1a14c4356840b0222425c50a8a8f077e398c3678a4f0726256c2778f11070615b4331872118d2381c7e38fcd1b2e0b544868ea9011a29b426e8817050514061018695015e186c5128a150f5629f454c8b7514da28345778af9109e27e4280816309de155257cc0af077e065c1d98a61079e00944644aef815e1a545128a1514fa076c2c58a4f0726256c42785391e5a144402f8ad189de10ea54cc0af0c36080c5108695144a285453e919b149d29f6057858b14ab16942d6461b8c362dda50ac0af077e143c0bb8a6100662852527c3bf032e340230dcf990c35292e2bd85a48c37466c05783bf0b161aec5c086450406186c26588788c3702bc10183bf0b161aec5c086451aee186c0bb85a4944325ec4274555968e2bd4586840f0aaa409a50ac58b141f129c2bd4a0d841a28e24fcc0af0b160efc530801d1dc1186e2c5861b032e16b24f7ca0d041a29224c7c3f708c1232627a88c8922b09ac8628264921b2bbc53248998c162db23d5c2030f561a540578a25077e0c8c09b86bb109e19fc2778b168fbb097c0ad47ab84060efc05786950b161aec367864506460efc09b834f06962a3c73180af0b162c043d580271a591f1e03088cc8f57085c72f8c728c37132c29c42c398e60d22101c2031f320b0c3d5449d88262b42161c6bb015e162c33c83bf0d9e28941948323093a2c9c53682c3168e28e4106861b0f5f104c58642c394622c2459f8a9908260b0a3d5c2031f322dda24ec32906460cc434680af0b160efc0bb857b012a3cdc25380d3003e46346ab8ee08587277c8a282c28407080c3568b750f8e080c3d586ad015e1ebc1df849c8f8f080c3568b268f5f166c4fc47ab84061ab45a2461b96760b0a292c38722550e0e30d8898840724341018382893b12745a34383877e2c9c1c18b4716ea12762928b0c87070efc0bb83b320c20bd45308025003a398c1df80af0b1605dc4c74203815e080c0b1817707062d04590850516160b0c3d890890aca164c5e689b08707080c0bb80af077e162c35d8b810c8a33b43d583831622149457d43838a0e16cc1018163015e0efc1c18525141e292c24e919b14f91eae5958afd14422c4c52a84130a0608343d74383942a2be452790270f8e1f7446a840f1229080e05783bf0b16201c53090611aee080c4f790210f560e0c1a4490d921a2d160578b2589d22dda486c6bb077e02bc2c58d1116e62d1435d83bf015e162c6888b250a0a421c34f84e515e624345b74b258d760efc057858b1a222c92527c207041a293c1c68348968b1aec1df80af0b16344473b8b61079e31c45a24e77815e0efc2c586bb1cee34445a24c71877e398c057817714c242046384ad188222b4224ec69d093a277a486c4110c1624327dec5050a0e2c3a580c13316013ed627580d89f5f163c2994fada35a409a64fcc9f067536561068d9511a93e6e22d85fe9ee314446794ebb8d4a1a3c411c5c110453a362e182430c09397e80e8e29883e14da703c6a5104d34be3ee876706820cec088866b1d7614da544c37d151134b610b822506fe397a2b3c8d5091e1f6c844856698e7085c112803496a31aa41c28374815f02bc5ab4859882614ac42c4b4b8f161bd2580c225069d28de1c58a36944b18ec3d4455596022352057c55516961ab463980af16a2466c5124c9fa2ae2352639d09913412cee69788d4955331cc25947af8f5e2162057c0af193d29764d587d30b2d289659d8a5d14492a3e1df802f1c5129762d98a8f165e297410683190a0e1a745548aea893b0c6455440af93f248041df86910a2a05dc3508e8d06620ca419185850d760e7489c8f3701a602bc7038f9b1a5a3eb2057c3bf0d2214540bb86a11d1a161489c8f710b0a05dc1df849d015e389a7cdc1e91f351fde18c869d0fed3eb63508f7194b21542768c58f10f134b635085910d220efc2868879241e04d46968e8c9d77102c2e94d118c762e0264fc177077e327c33f868d0a1e418468887511a020e241ba4e8d8d76448c5304c9f8b46327a688c58502ee0efc4038d110f020e0c68042ab841a487c15581278eb61f8a057c127015e)) (q (ReplayFast.packedGroup 6 0x243c00b83ad1a8e30f433491d520f6245261ec6390d261ae440b90070b1632dc516830b187a08240cd90711c0e15ea6a3cb570c721a4c1d6900703060dec6118b21121e005c0ed8c3d0cd23504532ca651f520f9478a4c3d8c721a4c35c8817200e162c5168313061602e4104909920e2381c81043ad98461a4c31c8b57200e243c0c1837b075a2c4633486611a8234ca1d6c6930c72005c3b58b57200e243c4f4874b0d82060c1bd8c2316420c4c18580b9041241c48248693030618e45ab9007121e28b414c8c23002e1dac4f4874b0d820c2c12782090872175c1fb83ad03b62ce45b88af516de112c1f38f08875b0dec7bd83ad06dd1d2e588881704ba1d2a611c183160329b41be8aa09533097483e47dd94b60df4546476b8bc617742dd8438802f18e40c1837b145a1a4c00b82291d7a0164029805d0bba09a4136868305da09345ab90072145060e31c8a2d15321dac0c1858f0f8e1f7451485b708462d5c27a8d47204a24ec57c806d00de41dc6cb47dd8ed61f1c2c781830c7228b433487dd0bb61a242dd85b90a6e198409180d518791f760c186390cd21dac3e38a2d08461f7433080d501ae2be23eec76b08461f1c0c186390cd22a6451685b916821f746bb47c78c7210d475e41838ed618e40c18a29246e16dc211824f0cca39ba0c1c63915320c2c0c182090ed6163c5ab842318461a4c3e3852d20b20e7c58081a7033e16b42bd85a5192f1aa42a84b0182fe205a3e3c63915320c2c0c18b570ed6213c33f86890d1a1774127825b160108262f185db049e096c82841dd8d1619f41b941838ed6163c31c81830bb61a242984183992e097412d873d0c721a4c5ab88170ed6163c54c824f07a6308c0ee852d033e0e7c2bd818283bb1dac64b825d04b61cf431c869316ae205c18982290172163c54c90250616336410487c710a20772104c1b30412420264bc30b06261dac2c78a990c72178c2ee8435224a16f41268c97204a2d5a64bc393010609a2611c76b153218e42dc85db0bba108c21a82191cee1f763e3883f15f11dae54c86390d2632dc487876b1d7a28a42f185db0d1619f464b87dd0cd219846a091888fbb1a0c33e868b16ae19a48ea866101aa035c17d8c231b2e076c08d87dd02b9365e1c98914992f18e43b585db0cfa1a2c2f18a990616093c12d8b01210a18e43b585db0b7628a464b9059246a140264bc6390ed6176c34186931532243c75a8ebd1452178c10385bb16ae205c84283130172096c127825d0532325c0a08a0f13d241647e04c9787a6061464b819b1f7e365c7e58f891c363eec7368ee901ba00e423c8075072e04040e4816b22061baa842c6390ed6178c12d825d16ae41f60ed81608ed741f43b58a99121e18e43348b870cc209146a089b7070a0dba3b5c63920fa19a454c890f073e41c465b86930ed61c841e98393013209ac13681f305f6175c19986611cbf17e4347476b96ae18e483e8a8b09ea19a454c890f073e162c20586931cbe4214088805d204210e42dd85dd040e29b41a0876b0f6e2d1c59390b38a0a14a2842c1db0b1616b434986391cbe1b0485890710366024485280d90b36194c355815d02b6097c03e85dd0d16302a83ed0b116ae41c454c831320fa449484290890d82412682490a2a163005c0138438a1470c2c31c869321020f5485185dd0d1619f4605801903b9428e127825b06dd42261858313070a2c848448439005a31a284cc1b3211b024406c508980320362842c58b0c721a4c367868319ce05fa83ec30b16ae41f41148439005a009c6345081891206ca64bc1b302c6325a83ec30b16ae18e434992370bba1a0c345867d0b7a302c126805300ba09a41c981db02b541ee1228660921f18e42dc8ce7121d2e1e31c92370b6e092483b8229170d3f067e58fc11f12386c6cb8fc71eaa136423985eb01ba0b7c36950778d4e181254cc6930c722a62463c061118d41d6287851321494146345867d1601413e32786530535412602e81409cbf076c72f4e5996d202620b9c03502e63962818c51708112a8e55191a2a05f0ca45474f7b8d523dea816c2d105a60c2414d50258256076c2d681b30ae214ca7f5c3c3037a06e40908feaa04301740cf843907f615ea153c273054d40662cd9009033616b2804c59b1a05401e35d83bf102d3ffe2258b389fe7193c3144c338d4a30ca7f5c09100693f367f585bb0bb931c63d28fcc921f31c44874fed8c7217724c9c0cf1325381e04a8e069fd70f0c2ee85e30d1608bc21c4a3d879628f27e6c6030c361dd2486c17512193f0e28a91a89cdf186c7374e5f9cbe1b3a1cec39d0af10e7e1cf84a69f4f0bac17886289f3316e431c92370c9e43bc3144f378c72395a796c1f5053139de6bb8c709cc70c8c1a54c9792be26bc4ab894f04e6325a72fd1910371381e1fc80349b2b03fc0a44d77873e12926abc2f50535354e30a827c8ebb1d7404c4405880a12926a3c4e919d5350617e86609a5b3b941ef8ed296df2dbc51c4cdb959e0f2c5504c718b7218e443d862d03ea2d02616c3212351283e2c28a0e97c314640874a0f8a3a05d45074a998d760efc54c4bcd8d4e2c5c347418395422dd45868b47091e060a5b9c7ed0c312a6e1e5827315352dbe5ba8273159d2d863548c32968b17743458348968318b43288292967f177434585bb0b7a) (q (ReplayFast.packedGroup 6 0x1a440898b6d09de2d32089c111069e3884348823302262a742778a8c8467034c0408111030a48f427781e702b5044e3488697022629a42778a5a82270444040869b1c420d3c8b685b10cf21b1c348869506320d840898b890bd22eb417b82fd0f0e0ec45ca87650dca14841e58ab28227119c01d80790dde1f042ad8521022608ca1b0c6910d860bec176866916ed08ce040811102be0204088916d0b620dec337837b06321a6c23380811c42044491c834f22da16c433886770dca20143b2876f04660d8438a905d0aa2434c3778ac300f211f45cc4233846617a41af8c1c8f0f1a4434b8786983b1a4434b8c1d0f0f0bc490a820715d519be18c869b0cde056c0e983190d3608cc37287650f0e2bac8fe83ea869f0e141a7516d8d261a445b34e2191da020491c92450222490c0ad48ed82221b1436386910d2a1a5c710916d11d9490e34880d9141a13cc92152458ce219dc0378550a48727c491ec6910d2a1a5c591811514d148ee33886770aa148e63488b38a4630bdc16549818ca6313a4a9c6530cd124fe4a9893f022a2602916c1050471488e34a83c5182d2e1600e8b84a43f088c32085dc94c716345314b11962200d2493c4a1124d4856132826701020e4a907c51508094836031806500d234ea905c06301ca0b5c4d54025806600ac012801d077e39ca904c50d192d480634a86b90b021b3a6f7c0ff038237ba870c58f21c103a602680e8a3f7015c67551f58eba0fe404c51f38a1a32628e6cdf90b0e450e02e85309fe7141c8a14ecd8b7e3fca6f5d1cd1bd6062c76651ef8b1e14da603c37f180d311e3278c4686ab0d548de51e78126476617b8c4ea3ab1b1c36281b6a39b06346f551cb9f6e17ac7a651bd85ca08f24c3c4e1130d46de2a08fba882f00fc1f884b1082e037403a51b385ee0a6a8d8c24904c940462c685389ffb103c2e74f7781f216b27bacf6b1eea3fec2f690109ed73ff47b585e71eed3ff62f585e91ff946be4f6848f13c1394e7298dd89bef37dc6e64bb58cba2ed432f4e5b9bba393c0c48e5c9ca7396c0c48e4a9bef38fc0c48e529bd737dc0c38deaa35b00bc09d51ab805a10ea8d4c039013d469e0818148a33f13643ec519d820605b2744c5870b5939fe74485431cfd465e2af817c9d7f11ec2388ebe87fb0ff421d519583fa08ba8c8d19108e211bc6a851919a9e11cc780518f8bd61b4a8c6c5410ab1462e23e8818a31300e403a517f803645fa1cdc31d0735460e04580891bd146062eb9138a2ff00c421d46b19baa37146e38dcd0d62373a8bec03300620ccc4fb5167899a20ca8b0c3c50c6e28928afc04f0281454607881e8a29b0ffc22f460d8bd218348ed514b98b2113c8a2c00d0026272a25bc4b70c954206319908098af128462b513f85f6181a378c05f0de208c289ed121162e2a3a89cc05f0461337e1c682271e7a0d243658cde9b130e2c6c4512f848e0362894cb2b006a04741a5512386921b2c2ee51218b82116c3024d898c72089c51690410bba0d341fe805d023a00d21b1c6891b1215ea1b0c36106c607340a451178d1a1a042a751138b2e05b488187cea21316fc30050e1a03a14c286ec6cd0a65337e66f908ea1ab14642a848e380be381a384c2d911c505960488c4e814b0fcc26c8069011a071c38491a302ca453c8ad84972326059c05246dd87e2012c36e40158f3e0052860c06323e542de0e7853f1b2942c626f91dc97b703d45ed50a387fe419483685bf08bd426604982f301b1422626c83f30899300e23b84b11805309e0e28c26a0ab00ec82a4acb839e2b2a842c0ef098202dc00f84a4a10316e4314482d8b0220b230fc61f094d41f60728074a0a31bbc03a40d781ae01b482889eea0f716fc41d505186520dd2824c3bf0765410e214921aa043000c0a45019a08601d2804c0b705a531d61de8c7498ff20ec1458a46907718dc63f46e183da1b8441d4ff38c623fca4fcc0b313f115562c285549913163c644477d8c861df27e6c6411a2d11261de8448982718d46094a9381be2a4a7e5c57f201124362c2890c9937190464d4e638776398a0dac0ef0369119603284649f8301948944fbb838236526a1c0891a853e26028909a9e13401c0574eb5861e087c1364ead809e020a73bc3c1043e0d22736c5db145a107259fc1150e91264e1e086ce918f017421c434f8102057a117cd4f1dde3b7c9178e8e802f1a4c31c80170786089c5a285dd06f60e2c341868b102e08bc1a781371f9a16444c988c7167d264e048808f1325005e4f980169aef024404a857a9a8f1e547564c3da0b21542611c6a720512e1e17e866896430dcc128837896232c5c5b04a9986e627a612283d4921f32643468ca8870719fc340810e830718e42198ebc802f18e43498017078a088c18785dd05a61a0c055881709f1005e0c18b570c7228b400b87c704121a4c8038383136e163c812808f15f10eb6353824919e503a607480b887070dec5908382841316ec21185da802f060c31c8017145248dc5c390b1045210e40168b57041219a43298c6884130dec54c895a802f18e40c1837b0d26005c5ab858b18460eb410486b9102e40643a5cb3915ea155c59342098d2618e48038b21121e1dac4f4874b0d822c443498639200e0c4c18580b9041241c48449048875b1a4c31c8b57200e060c1bd8c231642) (ReplayFast.packedGroup 6 0xdf47dc8fb71d4a3e1c70b847309b20fcc0e3810301ba00e480c827521810ede45b827311fd09e613c85e90bce3d0a13ccf9d0bd63d1a13bc5eb1b69026e546809a8457466c496409b9056026c32e893a813709dc723882b013608ac4e180d50cc21c0c5268a2284ef20ac06780d504ee026c18a86390456024c04889e5146a0ee4340868b19ed09de415809b04560c3c381891a8457024c04882770456487c130868b0cfa0edc13c427781aa00ac12689c301260974130827719be203c455892910fe22f448f8e4704e60f2c8e58e9f06b23d0213bc0d5019e0c5431c85dd0d1619f413b8279a11e03541e8802b049a22ac44d88bd123e0df41e591ca84ef0354049809107ae0ee2052cdfb1ca5026e4f2882b138602540478085012602443bb882f104222ac4948a3511e622f449583cb1a9635ec68f8da11b0a34e413b827304f2038426c83f3038e040c05289ab21f2123c392809b02d923ce45589c3011e024c048880f076a29a4479889b0d9621fc1be923704a235e468e82a11b0528d6381891e905f20ac3bb89c301aa19743308703123618e4334470381aa20ac4e186610056093451a8a9d0e0519764e180d51a3620bc31c865c949b20ac4e18a9b153a1c0c48b492b812602446be8a4d1a991c0e2f58702905f16dc34f8605246e0944847477792762d0c4578777105e22023bbc3cb138624ac047809304e63f9c7058f810eee0a943b38f2515d6089c44f4b439186024c04883b9076a1a0434586cb211e097c2ee482f811e024c8aa482b905620bc49d49e581aa0f5a478c68111e123ce301809301220ee447989e4905f47fc67686b50032033c0418933005220bc5a1915f210e163c33f84830a612d0e00c80cf0106023c04881b309de4542417c2590032033c04184670052078409d8b43105e421c33f84830a692d0e00c80290276209404780911bea37dc72985eb11b21fae30787eb0e8d2c8e6e585cd1bad15f604a80910cfe15f4590c57f0af520ae4158a8da33624ea415ca8d10562a74590870381aa00ac1268093012235946a28b230cc218bc34583d71ad60ee43814b2381aa00ac1268d750bce421c48f4a9d8cfa03541eb8a9b125618be06a8095012618ba54dc0d50056093404986130cc22a6c54e8b218bd6249254ecd650c2a35d254dc0d50056093404a8da11a7a35bc7b5835f114d2a363c1893a94ff2a6c4404a69812602441de83b4901f024c04883bb19a505be407816f184929361cb8d9e939303541ea482b949a24ec34f908f0d3e024c6be808f07220e341c389c904aa09446c382c91abe0a7c41549c98bca02446a680931afa035400c802b1ada18140f888d90d161cfc8a789c91abe08c414e83b71026358a4e4c0931afa07c40488d4d011e348c06a82a31392204c1ca8d62949b03540158925127629341c3824d1ada17a46da80931afa07c469d80911a9a30345538d9e949b423c06a802b22de1a8c330824d146b36d42f48d6c9447270c0498d7d012a36b46da86151252346c48b49f98cfa1a0489149f18c7e176a3fbc249061e18f41328267070a475c164866901ea413c00e80828fdf141c24787f70fde185a4f1c03105160cc45dd83b702f212924e1c093012a2eea224c28b077a1124156c2d101da02da093c2ad024e174a3fdd1990ff523b60ed89f490d70df453c480981fe052a11dc1ed0475201687d87bc8dcb12dc22940d781ae1b923b7c86b21111b9634889b68cdf130407784fa8b9f433c2e7456590d601e20ecc4cd18a9044e0e68d9481af2af41a784ef0226076406b9239248a19bc2b280d88ce729341be8a7e8cdf1a4c33c86c70ce61a540488093003200b421e8ce91872327466b8523072e20222b2d239069e0764088869101aa15944fa86910d2a1a5c5368115164d15960ed84e90aca056a30dc6c30cd1035e30d83850ce21b0c06b866f0a420f52337c34f0cf21b1c1e788c88c371b0c1eb852186162e1a0ecc4f503b10ce634b869114b61a4c511820d1691076608886970d221a5452d8b15022a07644f14233870a057a089d239022608cc92286930d221a5436188ed0a4211bc23d84750672267c27a84e9086e33745cc808323ae007c82c861b13021dbc06c461b979604443638c450c350ce633786e506711e1e0298a86867323b492281110d221b0c3c3807d24761f2419c815d18220e1412c8261151a31f4334835f0e2e333219cc6970d22296c92286710cf21b0c0ab80d9197a0c2c19c866918ce1c5c59087dc8f931a4c34a8a868f0f49143618b99173640f406c86530edf0c2c33446e58d261a5403f8b9909da10da337c4f511da044434986710d2a19dc274843719ba2e642b288331796186c2d4854e8c3713a447692450d8a1a4436185ad1896166c634818d20ce0c2c4ea8ce10cd219448d74565a48a1b1c36181db188a0364074830b02ba19a412f923083b31b1436381d91a2508ce11985218d222bd2119c66f0a42148c11986930d2211ec5b1866f11da491408886c50cea1b1c34886970c1629a45b68b53022a27c40ed85ad188a47542c9859b012e03bc0b18b4309f603642b284c1099a27e412387c918fa2e6451a861b0dee21044468c1113863332337c6910d2a2c8a089c113046613bc1b0c691133d0d3e3488b5684671a444d94113a47219d43388e210226116412386048227)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23c4547421183d61c846e280811b9a378404d80f119ae40f440c8dcf0bca14ec16f8ced11b208446e88547100107ae6e68de1013601ac5d98bb11bc617a411e80531bba1c840ab80811b8a374c1ac81eb18ce11bc3a18dd920ba40f440c83f70d4a39bc29d86890d16052c07e882683d737846e68de30bd207ac6e587eb23b507ae6f08dcd1bc617a417381ea847b37846e68de30bd20b9c6eb8ddd08ea18340f5c25d04be37446e9860f0fce44143d083550e2608f46ea81eb0c261922306cdcb16461832676cde1013603c403581571ba6036417e83db1ba9338617c80f100d633766f0809b01b12ebe5d7814c99af03c40358c538126235a11fc09b0bd21c5c6f1423d818208f438981ed1b96097c6e983591b89002e0e6806506be002c89386df2202003c11f400b8012002c84848e7811607c48f247f99bc6034c27084e309ba37646ef8ddb08b611643fc85bf1d9a239c2cd84fe8ff341942cd878316ad182626e87f88a8f179429d8dcd03e237146298dd505fa1a940e78ddf19ae1a242a3860899af37142f2853b03e2314c6ea82ef1ba20bf46f186a50aa21e146f04c5385aa07341af883d047d084e10980f51a29084e0f782070bf637646f085e501b600f4239807518a61ba43758ddb21ae03ec39c8dd1053e3d7c109861316da2c8a669d0bb00e9333681b8dd4978b0be45d98bb1005e042c5e2868f16c21a941264bc581220be403685f30e2e2aec1898dd1178a31ea63ed0fb223231f41a9814d1b8931f640a87571bb2179454684529537119c06d80f5153531ee07c8dc88e7f14ec17380f50422319c2f48de0842301ac39f8743229e1ce482e814d02920d641af80030206418c6e98dd50122097c8378dcb01b2373c17782111ba1319e17391db047a372c1ac825f1ba530e600880130292437c389479d8f361e7482e90c30292003c3894c2581160b848934c1d85b20b7c6e891411b9d30462708ad505fa378a606cc1510d12f6e1ff886897ab27dc80f4bcb80da2ecc5d891c500e6372c01b81f3007e00d44fb8dd6978b0f7c6ea83e507ae0da46e94bad8bd637825cdc5411bb90a5617b862310ce129c5b480330ade0a6c5828294972b0a7c1824b8981162f125c3c08b16f341bc6e74b4d9bc22d346f085ed09c2183c3f390fb220a113c00980a696e7375c5b6c4bb1ab52d362378ddc969301ac07a8b438e2e2bae04d8de095ab13646ed809517b52b1e31d8668958315cc8324ab5838237123c2c0bf0bd223643a387850c92184c30a8ddb156a41920f5c09b05b207ac00281f11b9e0bd414a829d060a1d8437680751a2a0bd45ed46498bd20b643244ab581922b0407c8dc9037e071455a4ac187fe01bc2f4809b05b22ecc5d8906f1b9e07c446c8b790e861d1c882829f20ba1e143748dcb0c96184c52c84bb1bae312468a848110d2097c22e853b0a2a374c6e28f8906b203f40a54ab59bbe15cc6e34aa380de378404d8c4f0ca620dc22c8a9d8b52168a54dd1c71a292a5e8838dc495233454546c4711bb92a0e5538de294ff17b41f784e108a908460f7829f0422464c655827094fb0afc54540ab878a02ac0de4a658a6632240a24a4f8692427402d813c949b37ac7224a35958e0f2c54b4a0595220f2c56049ff93fe0f2c5024a238a8e15240fe49e5949e25724ebc60704d924ce453898a92572c5c65442a98a0e0aa2492ca6514f9246e2778b56903f417436e4085810a0b8c30a84dd103e2a8a48bc3ef1de1242638a914f102523fe02f843e91e7037489b48d180aa050a461c05d028522ee1e882d0916f130452c48af80b21f22455c64f2211229e63d8958913f03bc26784f89137168413c80d890eb03d475648718b9a2b5242acab507962a0a3bbd087240645bc3bb867d105631a2417c189177920ae3188fa70ca219a22b5cce7086d130e261856b23a12086019843c8eef23444eb80608e0709241354141803200ac11883d102811ace04a8093175515f61398095011e024c048809d1c1e37a4247816711750d761ae8e5a8ac710a443c43d1803200ac1ce4141878a2082010c83f0042023c0168029003200ac09e81410b0a3faa1dbc08f012629da1cec30f04610aa62478cff0ac509e635c809501220e7213ac2510591026e04d802d101624ea04dc2792336242413a880f01361acc13c919b117a0dfc1908e7710fe247c03883b71386089c494826d181e09cc180822b10c20aa4274809d11bd0ede359891f1226182c3bb892c84f309d4407827919da22f213cc6b304ea026c038882b1276035440783d10056093404a809301220e34134882f043e1c0c84786a122de15f42d286611eea09e47b18561076e21c2415c0d504ea203c1e886b30056093404d8071123e229c1c683cb04d220ac10f887504e645c448b46b384ea24ec1c686b2905f0f2c457482b811e024c705803901ba02540498f8f18a63e323a9c6810d1617fa154c5b5011e024c1548e0d0ea6179c5b94275813609d449d4821811e024c89a477789de233a32ecbd50c5509d613a839110a909d635980d523360f5c32e827500e20064049802b012209341358269124a24cc18782311386198413c870314fe230a381ceed0bd63b6a13ac8550722197413a889e8cbb035404980911a0a0f5c79e83b884eb0e4406a83d52336230c0318095011e021404988af0796) (ReplayFast.packedGroup 6 0x261c8e3448b954e375203bc03101fa03246e286e92232052429d90571bba14fc6ef807709e2168a03bc6e9220a030c0a58023005203642458dcd05f242646ea8dcf079601da245c23f0bca052c6e2802306be23645bc8dd488bf37140118029091508fe6e280fd0062117c82c853b0902345411f80c90186052486c8608847f052c6e28023005208fc6e8848b97be03ec6ea8cef06be373211fc03120b2120468a8de11b8a008c014896d091607040e68dc91baa03e438b823f1bc5122e018905908ce117c29d8dc502de03f40a4903320ba000482843cd82de1d5c6e7808b2181052e6e2816f0062122c82b90590a7617940a58d1501e20b7c6e481c1048e2ebc6e6414b879a37444b680310916415c6ee814b20ba1bbc5c18de08917119c245905d0dde120468a83cd1ba225b48e3460988fa37848dc8dd6891737140188bb31762122c6ea8609019207040e38dc91b8e03c4085810d1a2a052c22f85f101f218346f1414b9b8a03f429d814a8c13371407e81468917371407e81cd028d0f366e280fd079a0bc417682ef05d6378c6e68dd51b9e37842f4885d21861c6c6104465a1be21721e6c029100101de01480771ba20f346e682ed10010a063c28dc482eb436c68a40779b8a0734045806502de03f401880771b8e122c6ed84651b9a0d7c140912707be136c6e48ddf17ca05d481d446597622ecc03b8dc70216043411e848b1bb6022c018802f08be29cc29d84dd08ca378c1a98a02891701dc6e3810d0216022c6e28031005e2ecc5d883cd1b9a08f422f8a730a7611941a983571406374c6f1825109c6372c6ef8ac10c261d7a232cdc5039a05bc07e848b23690f366e281cd02de03f4018835f05021dfc1e64281a25a44040a78ab710b901de6e281cd079209bc07e816300ee05c42af864b0502376c83286130d610a0607e8dc5039a01dc0b8816f0116157c3258dcd06be11946ef81f10062182422f853b0dbe472424982808c1317943048de315460f7c6e4464b811605bc6e281cd00ca09bc0b18725135641743b887d5006200bc50e8de314e617942fa906d1bb618543254a739b8a0734032816f224e1bb407e803108be416429d84670dbe0d5c6e9825904a234543828dca943b0bec2fd8a1c8e4b00c40178725140617ec1968be108bd1c966f184e309ba377c6ed90a320da1a2c83540779b8a0734137808b00ca05bc01887230e4a1bb489689ab046e373403b8a73207a40e46eb8d1518923782539c2fb00621fe443490571a2a119c8e340779b8a03f401880230052036407c8a9b05be372482b80771a292876126845f06a614ec8e442378e4644040f8835f046d261e3f38de08cb72a344c3460d847e37822fec023005244ca11ec5f50bfa1a3a0b7cdc502de376406380fd047a151e5cd8148847b00a416a802301b237840b78dd901824174377821381ea345423991c682df151c06380c101fa084c1a9832d02de375411e8dc50c1a378c17182dd1b9e37448778dcb04ae345401e8a1d028d183601885fb08be14645e2810e82df0cb40b7854700622ecc5d882e905c2378c6e785fb0c422d8422f42df804600a407a80d8847b084c6e2832d06a6031c16a80fd0062008c014814720ba1bbc16f8dcf01b20ebc54d810f0a32415a109c54705aa00a40178a031bc60b744008dd082df151c0b78de305ba37443068de082df151c16a8023005200bc06c816f0536373c16b8dd10cb6084c11e465b8626196a0b7c02905aa008c2a3803100362ecc5d88e2702de19842f9c5f31cbd05be01883950a8e0b5407e851d021a14646e290c91b8e376c33085e50bf637640b785a51bbd151e6e6802318390b7e2a382df1b99281e6e48dd3038229cc6668146907b038c03a40078e8e44143cf86e9089e001c03c45df85c6354a0a6cddd029a37640788dc91bc211bc2018dd10bbe2d243d045df9bc237646f185e71ba201ac07a809b01b20b542ef909904a6091c6e782c91b960a7c50345df9bc237646f185e709c203c46e48dd101ce373455a914a880701ac6f0809b01e237245ef8dd504c20f746e9414d9bc205341fb8dd71bba11d407a801f0106100c078815d04be0e4459185df15d105360359059029a37346f0809b01ea44ba39fc35f107a46f20a6c0f11b92415c6e281c10a7641642f2806b01ea1cfc6f18b491bc2375404d835f01b2053417b871b1b9e2f76861885c8e7f03c46e48dc503821cfa576c66509fd2b7e100829a92db039c0728dc901e23452450c0e523891fae2c385368fcf11ec6ee47a187be37523c2c3570acb09546e9423f80de026c06c906f05f20bbc6e78dcd1ba2022c0f8823f01ca1e148f244538bce11cc2b284528c930b5c07d8dd08c1f01b404d860f0bca1d5c6e782d71ba203ec38b460f88e60fcc065844f0f3e1bcc06091c68c1b026c173454785ae3744173c0fb19dd08f61278dca84230f6c6e940f181e233846ea825904ae374c1ed8dd083d709646e940f19bba07ac6f0809b00d603c48ec8dce81e337346f0823d1bb217ac0f582111bae11d404d80f100d6313c1788dd119da23643a3879f114214f41bb8dde847b12046f082111bae11d4078823d218a020c591801f20b23ccc4b6423d83d6378404d8ced1ba20bc45ee42119bc21c840ab8dd31b9a37141ac80810d6a08446ec85eb08de15045768a7915be)) (q (ReplayFast.packedGroup 6 0x29e6e887a106d20f946e94013a20a43ec05380131de1078e6e281cd152d05c62dc85e082df026c4b68dd100e2001c4008dd91b8a2e6c6e2809b12da374403880071002376423980c3017e03048f4806d1b9a17ac61c879d089d001e68a896d1ba2030c17882ed05d6378c6e68dcf0bd223640b78dd908e6001a0b7cd151b8a25b46e882ed1b9a0bbc6ea835f05e2378c2f482eb1b9e236488286e90e86417405f873f028e14ec001807908ce11e440c8dd6829f11cc7784077839a3712011cdd307ca3722006cd1501860324065800d00da37340118dd5154e0d4c86d402381860324036922f1b9900365758c051b9237443d08dc91a2a01dc6e6800d17662ec40a785a300461c1c6ed84d91bb217ec511824d02b6466c4cf40238b4614ec00680c30016418c6e38023072a1ffc1ec905d06d60db43778bca829f34547da902318d237740ad8abb0bf617e46ec922b09b215044b38ddb241e154203bc7fd10e60d4c24540238192168c2d0853b0abe111c3ff400d85f60bf46e688731ba9002e01480230062371403b8dd902e2371c00584e109be13646f18ddf1bb615cc252903b0e0e37247da84e505f60bc417e8dcd1ba237540a688731a29002e0b88dc71b8a05bc07e80230052095c005800d1bc60b7c06c80f9091237240f18dd0801b01dc6ec82371b9a17b400585fd04ae37140b78023005207ac0e08c4f1b91002e12b82371b9a01dc6ec8dc502de00340a7823f1bc617b40058dd505ea373c46c87470f3e446c53f8ddb206a375a0a7c257046e373403b8dd91b8a03f405f896d1ba2117c17882eb029e378c6e7871b0bda2f7211fc257046e37346e2816f01fa0bf417b8dd51b9e07341af911c801b095c11b8dcd001a377c0b88dc71b8a05bc07e85731bb6023411f82811bc60bf46ea81cd05fd0a0611f81711b8e00346ef85731bb6157c12b82371b9a01dc6ec8dc502de17b4005849b1baa185417a8dce847f095c0068ddf1b8a03f405f896d1ba2117c17882eb029e378c6e787150f4605c46e380771bb2157c2b988111bb508de6e280771bb22e6c11f82ed1ba225b46e282f91baa07341798dcf011608da12bc0771bb22e6c6e2423f8bfa01dc6ec8dc5004600a46278dc901b2070407a8d15173600346ef81711b8e01dc6ec8dc502de03f481988f7011a11b46ed8dd70ae640d2006c1711b8e043408580771bb237140178bb31762150c1c18dcd05020be40068353049a17cc6f1823f12da374412782571b96378468a803d08a508fe0b88dc7050200341a98c5d1b9e022c11f423782de08da006c3831b9a0a0417c8dc5039e01dc6ec854302e2371c086810b02de03f40178bb317622b2c38e879f0bfa1b7c045808d001a373c6ed8455075e1794651824d0c4a0db4347428187063734140896d1ba20bb42fe42819baa0e5c03b8dd901fa37141408acb0e3a1e7c89683831b9a073c2a181711b8e042c032816f005e1b7c612800d1b9e115417985e5049a32a447e4397850201dc6ec80fd1b8a2b2c38e879f070637340e7854302de09541cb8dd1089a25b400686de85030e0c6e68dc5039e01dc6ec854302de0d4c14083571ba2374c4b6825904a20e5c68a8dcb007a01d437983cd21821e7c2f29226872f09645484383872e374403b8dd909e2378c2f684650bfa0e0a232c0771bb2371407e82eb05de373c6ea835f08ca2b2a278c3971ba237140e780771bb2150c0b780fd05e217f481982df82e2371c018802f011602346e782df1bb50e5e4b683839b8a073c03b8dd90a8605c46e3816f006200bc0f585ed1bc608fc045808d1b9e376c17b82df8c460a6c0bc90c8847f37140b781cf00ee37642a1823781fa40ca0f5cc59228a11520b8c171047e378c0118029180905c66e281eb1b9a08dc1af8dd506a637440b883d6846f37440b881eb1b9a01dc6ec8dc5004600a411b8ad501b203e468a87fd1b9108de6e8896d05bd05c64b6823f1bc607ac6e68163070637140e380771bb205bc07e82fd05ee37546e7835f072e08dc16f817109be157c6ef90d50b4908fe03b8dd903d62d346e64213800a44520f5c02903d6036c4b68cef1ba107ae0b181eb042637140e3808900ee37640b784f11bc608fc17c8dd505be0d5c6e982591bc234542f391e0847f02246e281c702de058c0f5821300ee376407e802f047d13c60448dc5038e05bc0b181eb042601dc6ec80fd005e0bec11fc24d06a608fa109c0771bb200bc27084df1bc6377c17d824d065a043c28e85190b4907ae0f582f90bfa37140e380771bb203f401180291bc2036410986e92232151a16fc0771bb2371404481c701fa05bc11fcb9b0dbd07ae0b18077004600a40f582fb01b203e407d8dc90f4237420f5c3830ea617fc0a5c689021d01de6e2806502de2ecc5d8823f0bca01dc0a58dcd0bf6378c0f58dc70112071c326823f0296373412385fc83d7042c086823c829707ac68a823f0bca052c1a98dc506be0b7c6ea80bf038e371c62e8dcf11b2441437484f085bf37140a5835f1baa05bc11f85e500ee28bc17782f51ba2373c4b68b8883d7052c6e281eb1b8a03c46e481c100ee08fc16f85e505de091c17a8dd11b9a373c4b688e680ef01dc68a814b1b8a192c0f5cdd506be0d5c0f58dcc8c9701dc68a823f0062008c01480f501b241bc17e87f910d101de03b80c309e3) (q (ReplayFast.packedGroup 6 0x2db460f46258b6e286a311c2f90499186679e83488c1f123c7d686168c1b1434659853100ba10ec1fb85508c1318d43d441718c6605c21c4c389225517f62fb8baa8bf707040eb45f383d61724841801d02750cee18d833a8b8316e4006863f02e2304c02b82b7150916167388e6b1c7634c472e88731ccd159600e802f0279151e06981e089e325044c2811512a9126e2ac87bd0f7e43ec39a844d0192030c0eb448b89be14f42268465900a156222fc5cd00f2486420c445588ee309c866883c88a7040482a444f89b641fa223c1b900aa06da20ecc3f211107c60f886af102504260848d3488070e1410943fd8c323b3c1cc43cd860635041d843ad80aa1fd21cbc0eb04c7015405b42138d4a09241ba836f205e1a3434386790d161544855845b01b22f34177807d0426098a1c1c62d23a60b421b6caf111322d8a1b5c63705160ef416843698c7640aa1afc50d0a220eb21abc631188e3b3483391ec85ff1adc67c42f39cda28b4649841d1d790b9e327907a85bf194406c429788621112140c321070204b41a6425786420e04654423f878a06da11dc4590492180a11bc5c11f35084e02d805102bd08461908381151d07ce1e0821f180d07ae018801f0275078e04a806d052d05d62608b68829b04140be41478cfe1a341b940f18d26484a068c63d0c8613ea065c48f15523fca062c63110f60ff431340ab8a1a298a053c6971325028e33e867f192901de1e18c8c80cf040c55c403782c631ba013c30f0cd1008e31b828b0c5900362508bfe8017041458d4009877e1aec34a8c16800f0d7c370400585e22fba000cdc5000200346e68037000a375416d83570aca3742002c00d1b9a37140118d15000a000400380db001600241278dcb007a19240398dcf0dd207ec88c802704aa418c5034009806e0d4c0068dcd0046345400080cb000e036c6e882dd05ae00246f18dcf1bb237843ab860f0bca17e46ed8c4323da2dca01bc00d1b9a37140118d15000a000400380db001601dc6e882d705b600246e78dd51bb237840fd8473238e009c3748aa51b8d009e1d790f31d3642942c280aa801b000400380d11839002600082db1baa0b5c6e782dd1bc60b646e680cb018e001c06d80cf004634540058bb3176217ec40a836b06da22c429d8bcb18fa1ba2000c00701f2372403b8dd10002001c1ef8b8b1ba900060008353001237340648dc5000e036c01181748013001c07c80fb014e3722000c0f10001001607c8006800300340028dcd000201dc6e88dc5000e036c0118d1500c6445401b8003007e00f47e08dd71b960d4c01340019b8a001c06d80d3004634540458089018a00040048dcf1b8e01cc1d786e92232412c0a34005801a371400380a300ce0012078c0071b8a019e0e08c7a800b01dc6e88dc5000e036c0118d1500c61f64893911500ce1ba488080050a76471c3898467089617942318dd88147371400380db004634540458089018a373c6e380a321b501de07d8006804f07cc00380d301a2033c0118d15001609342f280351c0e0fdc6ed8dd9117e3782006cdd5000e03e407d8dc907be3742003c027001a3764037800703d6373416c80231a2a25b403180f11bc2026c06c82f71b9e022c03b912717121bb42f28c49207a375a03bc0f1001a37640378de10136036417e80771ba903c60f580071bc603c46ea8dcd05b2008c68a896d03c503c60068dd9004e008c3068d14804f00346ec806f000e07ac6e682d9004634544b681e31baa41bc6e7802701e2378c81e8dd7007e01cc3748de1220a17a446c40f1801a376403780271bc613746ed9131000e07ac6e682d912da008c68a81e31baa41bc6e785e50ff223643ba91050dd21822013c00703d6373416c896d004634540f18dd5001a37640378b42801b009c064800c804f07ac6e68bad000e0b640118d1512da0532006c443000e07ac6e682d9004634544b68dc5004e17941088de31bc2026c23980f109be377c00685a91736084c6ea87170b4648d447c421386be46f43a1910520ba1ba48da800320f908460118d15000e07ac6e682d912da196a013c00703d6373416c80231a2a25b403180271bc617b427089230426272a013cdc5000e07ac6e682d9004634544b68de10bd611cc4918709117e22cc6ed8ddf001a009c6e788d9220a0842013d1e710ce188c01388cb09ce129a108c6e9238d07ae11b82f31b9e0bec6f1800712da008c68a8de10422372c3af81eb0c2618543b08ddb0dda2db46248dd68423001c11b82f91baa0944108423780da33720f5c2d71729001e0038dd082df12ec27d414d951a1b4a003c0071bc1004e03780d9005a4162003c09b000e0b9c6e64007800e026c2f485eb1bc637641788cfa800f008c68a800700da01bc6e2816f1b9a3764239814d03d622941af83591baa374c12d8dcb007a01d43748013150507ae003814d233624720a6c0231a2a001c0378dd908e601b46e6816f11e205341a986a706ea096c6e5823b007a334a0a6c0071222008c68a806d1b9a05bc6ea82e503c5001e04d80231a2a05346e690f101b2373c00388d9220a1ba48e380230fce34520a6c09b19dd03c623986d28047008c2018dd08047008c240814c804737646e280f512da37840788dc900d60704011825f04b2372c6e681ed0bd60f7c6ea8b8718224792011c0f10045) (ReplayFast.packedGroup 6 0x11e0ea85a9010a07c40808089147614ec39a8731225a1f9c1e28d3f1bce421416281d91d863a5475b83f1008e1b4412c8e9c800f07542d4808503e2001c0f6ce93037e061c0eb80e71bce0b0475140078e9e040408880850b5202240ea8a3b0a760f141de8065038e056c0f68333210a0b1416081d9070a09641e9800716b20d5478f8f030dba3c621aac1d701ce271c7d4433382c60ef414e8dfd06ba075c0738e150562384440990f51c4507b60e3811102c607b46fe835d03ae039c70a82b1057a38440f78e0083db04440ad81c7078a0ef484282b9058a0b040ec838504b20f4c00381ed1e060d9479541ed83de07b47a241f1947614ec19987e7225a417439a81f106aa055469282b9058a35fc0f78d6086ab000415c82c51cd207bc73041f183e20ccc0e3810300ca02241ac81551cba0d541b2c0e703ad0d661e28d25210a0b140ec8db71ac21b746d443558112058c1e2835d210a0b140ec8e811cc21b7473a41f183e2055400082c11cd507c669282c11b1502162d4806f03aa14ec14e808503e206240df87f5177a1cd40208039225a1f9c199ce3b02aa34fa0f8c5a90a7607c2130d071118507c60f887e71d2507c604b81630e2a07c48ad815504c2097c1ae8f0d091a3c0a042c3c5078205740b0806b009e03d40a180290062041c06c807b077a0f4c183892480f71aa4886892a80df075451d83c507820ef414e8a49206a1c942d48df9028a047c473850d0a761b1c360806f02aa07fc0428e8f1da63ba40e083650a9240f42f283331dbe1cfc1ac8eef00f62eba042ca4911ce37e439285a9206a01bc0aa81ff03b2047c28686c70d8202146f38e1b06aa0d969048b0086ab14ec2a4903d0bca0ccc704873f137201ec7114085949237e40aa81ff00d61c942d4811f0a1a14ec36386c106ca152481e85e506660d54042836f1392100a1aac7e70e3644b486187350fea3c447838355137201ec78a433383fa08f4124833286cb37e40aa81ff0e4a16a429d9209010a1f9c89687350fea2c04788408596023aa2037c1d90a1a14ec36386c1083a01bc1c0920907a602140f887e71a7e3a4c0c4874483e344b482e87350dde1fd45c98d58810b215c9068dfd1bce38bc6928e231c561f9c07184d9225a0fd46128e090eae3842037c11f0a1a14ec0378549207a0fdc0f8868f0be23aec2df809301363c847d1900d1c6a405c0c481bf01be02120f8c161023e0d941b3899303fa08040f843678056024c199836703e320bc6f38e231c2207c4704482f90ae24cc69f8e93007220ba499c7e7225a1cd43fa8f151e1607c4783441d82c207640a2811f0a1a3a3c7698efd1be6353c0e080df007210742a4903d07ee01bc4998365147a00ac1998367045d28f636386c1232a264a499c50d0d8e1b04780809b1d7510766a7853b1df2464420e48578392071c7574547a0761c92003c089030e04047498f151e3e3c0c78c8f0700ca0fc4023800683ab28f451d853b078a0f041de90e70a8e215c521899d02ce0754524813f1266393a524c50d1a0d07560ea872103b2353c1ae8df30072017409d80fd244a3a3a521c8570a8e0ef451d83c521ce28f476981671339215e1de89608a8f28f451d83bd07820f1452181e101d603dc2a386ad159d151e2a383d521ce292409f893310ae0f847354a4983a62924777816714a529266fc81111492294e3568b4694930c6c0b390a11dca1ca41ed8a5694870f044ac4a3d878a1ab44fa49899eee07842d649579312250c08a89569477288c2cd8c1f0d5a14542a785530d4a33d4518c4ef16ed28be4548df894471ab45ab4a1d947a290a0c7c18f164d286e1e5839a8e7f073439f49c78796271a1b1c6cd0d9617840b88362940f29241be8a7a85cb0b941708f3e8a9b14542a6436586ca0f4a454cfcb0b3622a2501c6810cf21a1c3468ade939705ec2bd49ab8d3a2a824c9c11f025e00d23fac1bf0fe91d1e2c087468ec303e438b46098c121d8222ac03f08a9261e045920a930b03948e342038b96080a4c1c4d9244125b607d8aec846f1a9411b489f8b4e227a002c0fb000925ae2c68e2892cf1adc8b041f983f246024aac0dd231125063529120923b14f4858491780da4262488c58119210e5e0d2839691f318cc5fc48f78c62311a47ac0872305239e28691cc91c303e447a8717013643dc8a98cb483b303bc0ec48d999a21ae404c86b720c9235e2c38538919741c451848bf81fe29c20b9c3bf02e522c61968374914b18c45a048998c7a40b2439c58b2049219e2708c3090bb1a5c61648218d723f0a40ac6411475204640e8d94900b189c46b862c900311f427c47ff9512294a3fed1cf1b3624621d0c0eb07411fe602d909a8feb037c5d347e7838e469a3ecc15510e91f5615091a887f7014c241872122ce13345458223087610dc1fd8c888f7f15cc86447a981c229ba3d0c46b122d1e7633f88e08f0b04d409188228eff0fdc88847718c7a488a3b0c0af0c861ea2370c6e119811d7e22c87538d4a14342a5474795a62db464847438c86323a392c50d207e341a389c2fb04d51c2634a8d0a8dc33b2c3da46df9eee13ea311c6230eae0ec2369c8210461063e08a818e8d632d1c0b389f487031a942a8412d870244a4096909c8d5f0b4c16483bd2365196e316862705ee197a326c96b1305192e2c685308c93)))) (q (q (ReplayFast.packedGroup 6 0x326c02340078d5a001c5ab42bd920e425450d42b18a1a14c4555920883e302040b041ed8a1a32cc904899307ee14c20a3c0192355001e1e283c10d5a001c0888df900db29b46d38b26800f001c0f883cb063a1ab451d83c5078229b41be833d0eca2d6c358839a80d7088c1878f1d0cd2326c474804783b21aba003c0070d5a2a82003c2b9000e13a43c186a9008e14344738df91492481c035877f241101ae49d807a808f0ae427a83c50d9a011c2d681e12126001c3c1893b0805011e0038783078a0f041de85a903da26da003c0070a4a26da003c389000e07c451d83c50d61001e35483c507820ef400392050aa616a40f686a9000e154434683bd0aa6011c036837907aa0bf417790d114760ae4274806b078a30ac90283c1027e051c7218e511c7e392c72088671c99051e00386a9240a149415840478d5215440a3804707a901b615c84f5061e245c122806d18d2094404782c8800f0ef451d83c5000e1aa415c82bd21ce0f0414e85a909d213d481e84ef00d6292482c801f045e280429281ed01060ac47268e491a52000423b84b111e50af62a784ef15a107b61c281ed065a078a15cc6ad16ed0ac61e283c112ad09d6014813a83e31ab40f8422f8062007c0a1414b8d16052a0f8c3bd159d011e354804683db05740b0804f0285078e0f18ca883ab416491a408587ee482203dc6c70d823cc42db8423143e1fe2037c1ed0e6901ae83384050aa1011e2a8814705f21e72021c0d5162e01ea003c047000e44ac1878b76800f07541c283bd14760f140ea90e7000e011c1608df3057a3b5c021829d07a63bbc0358ed303862ef406f835d02aa0954117406b800e07541de8a3b078a439c02382b11dc63bbc17082c111ea37cc07d853b17ca054c0ab90931dfe393c747855320a607446a7811300ca021406e912d00d63bf2023c007077a28ec1e290e71dca011c037837b07b60f947778ed317ca445c0f1d0eb151d01be1de8a3b078a07548738007008e0e14774404783aa0ef451d83c521ce001c772853b07a63bbc16d80471dd234b40ef8be502a6055c8498eff0aa6414c0e88e4f1d1e353c0428d9500ca039477e912d011a01ae26d9126808f0ef451d83c521ce3b941ed83d31ddd001e0f180470d9a001c8498f7702c601bc51d853b078a0f042a9905303a202140358307212614ec06c80190052026c0a190131d0e3b1c806856109b620420f1c0470d9a001c8498f77147614ec1de855320a6021487a806b9f663ec40f18ea2808f07543668007212616b47bb806f147614ec1de80470aa6414c035808520163b0c0e587e70e3a1f5c1ea82fd17461662035d093147614ec1e0911720de09d415c8ec50396158426d806b0f9e1f4c88189871a7e055c0a8912b1c7607c48e78a8f1bce0be425642b98a76424c837827505ae1b2c82984870c5a28ec1e283c1053a071c3f387150e3a41748a787390fae01ac15c83011a86261c0708dbb1c66055c0a882c51f923a14863835486031374249901504fe1d840b3885e85731f9c38a9103038e040c0b682b909ba40543b08019005223944478143022a3a1215cc7e70e2a1e8c82e81c705ae350c4c380e11b7638cc41981d9095e3fc41f8849684eb3e8475081e383960cca023c1d50d9a001c2d68a3b0a760f141e0829d008e421415c82c503c6072413a835506023e841998ea086ab3cec74a83338ac2136c40e87e6860314ec0f788130e9a1bb489688a10fce34fc76281570ac244ac48787ff1d5109d67cf8f391d8607bc48487e683c73f847ee81cb0ac2136c2cb87d1225a1f9c75740478d9a001c8498f77147614ec0238fe103963abc2a990530fce021438e8fdd0fae01ae2b084db0b2d011e0ea86cd000e16b47bb8a3b0a760f0402380e100d644ac48781e303e20b6c6a184db07b63f220f8cea91d8a15843ff41e380d644ac366800721263ddc51d83c10aa6414c0428b011f8d0216365827480d7038416d81c903aa1b3400390930b5a3ddc51d853b0d96055c2a99053010a078c03581f104eb44c41ff906720ca139414286290caa41620f8cec31b6e0fd47b941e39d8a36ec2a28f78810b0c0448b827480d702242b084db14ba350c0318d3e808f0b6c29d8e33008e054c0ab80011bce34943f380e520ba350c37784db09c61b6c7178e3703c63822023d12b121e2c0470d400780de07542d48085000e011c0358e1b03e20f9470a41f1877a43d41ee8e2280d7075403785a9000e0f141e083bd011e0b04077816100d6013406c81f111a205720f8c03102ba041c03d83d31249011e0448a3b0a760f141e08dfd210a0ae416281d91e3e3c2c7818f1903de012c1f8815d11a203f47498065171e1f9a003c0850b52022403781d514760f141e0800700c6011c0f88dfd1cba421415c82c5058223440ec8f1f1e163c0c78680fd1e3207bc01e904d114107c604280070a76038c0f88de70fce1c6c82e90c30dde0ccc70a82bd238a3802199c3bd11420f7c7008e23056a09441e98e11178e38220f8c5a903aa001c038815b00c601bc51d853b078a0f041de908505720b1416088d103b203f40f883df22c6018c0448eaf1fba3e447978fd10fce0fc40f7803d171d07c60448f851e563ec47d58ea303de207c3f341eda25a1f9a023c0710222056a003c0850b52075429d81f1008e001c82e87e703d9) (ReplayFast.packedGroup 6 0x311e2148fcc988b14446834c43813619fc74689b891371aec44d4c3f803a08548044c0f815a15e24ebc9d704d522866078225042e2282607c3c3181e0d440998a7e91430f0c4508a7f06950f5e1eb8c3586460eec3c08c35076101ae31e806a97ab2f541654c3d83b20b4a075c0eb059d30e65d78cd89863190c1ee4c2d88460c945a44c2588de367a56ac69515a930868eb826695f32de422d8550946f15fc4e5412987161a5c51b83c302521a1c57c491581a6091c48a4c1d9046180240ac047102927c621089f08f7716dc3dd83f719e5305e28c8bdc9827089c6034c118452086401a4c05a46e28b4114803497bf26e45ef4bf981a613f25f7c3c3102d2f7e4c9884e86270c4c16f4bdd8d5230f25eac4c7059d2f36354850d17452f2e2dd81d4978f13b406c4bc588c6224c70c42038d76080a5dbc5870d2a04ac0ed81b70e7e0efc5828a8b03791d9635d876495f7420c57d4bb388362a0a5d8c57f0d9d2ebe2878581175b272c082857a974f254c06c4ba38d2a1a3c35f853297371a5435c850f0d1d13ce27980d8972b1b2c3344b8f80aa0b4a28ec3cf01b1146e28d851d094e05ec2bc4741970e1d025a4c13916912e262c68b890a6614c420f89929713163428889b9132610c429c4b87a28614ca5c1c6c90cd12de6473843b14912dce02f8ed49687143c5a14b6380fa09a2109c38504252d860828180969b45dc3ae4b49824a00d2125c24b20ed2d0e34a86b914162ab25a0c2491ded2cee120821704d12cae112828096470ef463f4b1b8a2e2ada58bc10502792c4e2cd838886af1a941ab4b118946189a57cc1db188a1b541b480e902b12bc631e83c51b250e061c0855295db335432440a78b12029a575c65501b12b7e100829895bb059c2838adc91371dc434a858f113524de1df89368e4f1c9c2b44add9f5a452244dc3bf11352b562868ab695a30c1c18680d8927b034c0f349378256163c0ed81bd15161cfa09bc137066501de2c7813700ee1cfc427805f234121ce8be843a8ae309a413280f301050d7e344835e836f163c4398c890256076c39f85ad00b213342b881b68e3724dc49e40ed81da02ea030c0610e352b2e0308c5295730184846460f80c2183a2a2c0610a89134e03084d28b3301842cc454980c2152239cc0610e7107b603081ec8ff301843fc499380c2264a03dc06100f5010e0308042900b0184402478580c21e12096c0610259196603086588bfb01842fe410980c20422411c06110452ade0308eba842701841094ab580c244f216fc06105bd2ac60309130955301845ea48e380c2238a553c06118092a960308bcc954701846494a9b80c243824c0c06113012a5e0308e7282cb01840b24a9180c23622546c06122510bce03082f282e701840b94a0d80c22832544c0611c0d2a0e0308af894ff01845954a7b80c23ed2464c061119129de0308b1694e701846394a7180c2389a3a0c0610e81209e030882694df018487849cf80c2273a52bc06120dd294e0308bb6862301841884a4780c231a2521c061189d1c5e0308716947b01845ef448980c2122251dc06123d10876030821c81b3018406c49c780c2408a01ac061006926e6030901c8ecb1a5c3b242038b160efc36a82ff0405254685c8528926f04544a8493386460e2c73b40a78c86029a497c5030d3216c48b4492b9cfe38f23a2c56115b90e9634987450cfe0e923a2c061194212842c1863109d213b43a282df051e18aa48bc06118ae128431883af0c5613b438b47018516291c01146338c660ebc62b46338c6a1284006862b0b7e2aea2e0ccb70ae90e960308633122e270c2dc8701074a170248bc3bf23ed0e96006843305220e942a2491195b21274574490f8d1e17de03085f692130474161c06105851c062c1870091eb04c466c48e5832e0782466c41f0c9522860308133167501de09b80770d1a14ca44dc2ff015d223e31b86288dc310442d886e090cf1a34427484b8afe0bfa41cc55f0949207634685368faf089c47440618fae018442547d7903a01843eb837b107119b67f48f670bd63f6a0dbc1b7140206ca19ec66d0679217e1e282ca80c31f5c1bd806110be0e4446645978b2e3ac242fc81d125d215e32182d2905f02fc03a481fa1b21f9a40ec4ef2481204e09b83c323de1a341a548118a823d523ebc6b5126d1f4e31e80a68fa3150c76447cf8b2e3aba3b2c3bb06d11d8614890608eaf143c3cc474f85ea280a3a2c4ed11351cfe2c785388e731a4c35d8daf18991c6e34a8a1f0a5a1fe236ed20f0ee91b6e29986bf04791b4687280988d63021c0468df08d5f203c1ea4685877a0ec2307c6a90aa248d4342868d0b3117c60458087011a383a2cccf7b1621165e2cb85430a7e3f522cbcfd70a823f822a4c9930a69106629180490831151635c868f09a71474269423f83b6162c11f44d38a3600d2256c85b11861782249c4d318a912365898dc0883b18dc2e382890c5110161de828b14ed0dc63d290bd06e1100e29f87e687bb1a5455843cb815a24421cdcff51f2e18547f743898a2a153a1c0ccf50d4a153a1b3c54121110d961e0821f06a10d7607d84fe86b3260c88f908886ab0a2c840433386fe3a9a18ec53d0a7e3aaa180c50702ce183a170c6cb004d011e3658046858b182c2d88ffc808f0c3c11188e90cd20f1436582231a2e)) (q (ReplayFast.packedGroup 6 0x35dc60f859b11420ffc2a545d18b6217bc3f285d08c472c7c65a8ab28c4317a42f38f5c8c3b034c32f46198cae17dc310861d01aa2ffa204c81308120db4450809b1fa5164e2e288a485330bc418a402180420a6455787650585077e03f81df02c108e63508b5680432abc4128aaf00420a6440789090062316449083230d761a5c11c83ff182a1ad416185930d5623dc57a8e6302221e041038b270c4621622c9c323183e269211cc0210532316449084370f02203c4848e6306461ad42c9825d02a208e457a8437164e1864311c557167118661b68f191f7e0f947d54239806248d42a99031047234022c9c299101e00844848033064624cc16185930c46196413545938f02164c301824f048e19a431883d68b27193c32983d685330a6410f8619053239dc3438b57014e0a6410f859316ed0ab615682ca86db219c48a8b1885330b0c35a8299044e334214cc2c31a4213a469082c309de2d9c57a80211a420db421b829915f202f41e98cdb13d62c9c2088fd293d7182c4338e1f160e28ac04e89ea85330b0c69084ef004234841b682c316122d9c21b8af519b6008457c8d2106da0f4c4338fd301362a34019829916de3e2a584c4ef18e115362cd854c86db04c41b64af9844a43f2176c26d05da09a2557c02114ab47fc5ab49d19fa227447c84a1190ce2cdc46a8b6a93a32c244338a11122b10342088b0290cf103c2088af68d7b1af42c08add13a2272a010c02110a33484412c6b514611b7e4dc8c528beb1a2431789b88b270c3c31e8d708a8f1acc16f8cd28043008407a8d1285871ad45bb40218d6a00841918e630f02089463380210f02085c1918e771a421a5c2c38b7705fe0f5c185816784d6245431140219a420f4c0b380190052033c0f08825004204f42c382c322562952161c85102cf059c10f8eb50a8d059e0b3834b0d02423c4db416782ce0b0c66f822717b23c745bb42c382ce2cec66686b515ea059c59d83d30b262f943ae82c320ae1e52161c6970585164e57a816716760f4c690869716ee13a4449875d13ca164c2bf85a716c2347428082c3a22e414c2a982c3186641622c9c4e90d2e33fc3ca90590bea415a230c6b91761059e6908167043e11842a3c61916ed059e690816706db219c1a541679a42161c34b812506da14c45578593175e059c2a385a515f20bfc36f4547975e151a0b3cd210b0e04941b68531155e164c5d7816714a92be635a895e8b2730b4640436d8d1a315a0b3c1251a42161c1e98697225614345248af508162abc6858baf15f215443408349040e154c4f2859306da0bfc0b3436d86da36947ec84711fc52abe20f8aae904b023c04889e51bda20925d7ca3f175d348635a8b569a3f034c1264d1da276250a638cecd0b7e23dc3278c70914b18c44528626818b2a2445280c495bb00c42c089af8946272a4d2c17d1a0126566d1846d1fa9257e4d78943132a266c4af89a512fa2b744a74d1b8526335242ccb75161a2c9c42c8b669a2f18bc2cc4d158d6e195c36b825d0e312ffe32f8cd2893f127c5ff4d13a18a020c0278350982f30542a84b1b963622824d8ca4913ee2de24b0c031182d059e4d3897f12c226744a281671361342e52483f716f12eee24f8bba8beb1a5c136805b0686085c67785f504d50be617c83d887eb3ea475183f51e9533fe07d866709f533ee832855099f303ec4004cf78ac236e2469c66909da1c5a3cacd470f2a34844694cf38d6e16fc677cc33163600d2676d1d10cb53386018843c99bb2a8c7f64567829a29820b3c1670acd335e66b85e90bd63f1266bcf510bce3d6a13bc2771ada179c6ba4cd58cbe18a2669c6290c5602542fb4cd18c722d12666c05d087909de2f48276998f3c8c70282a31e7d2c2658f840d16112cee018801f02790abe1578f3491a71e544694aaf96760b0a508caaf04e6284265ac273142532860c48ee68bab10442ea8cc097b32f641a84b138d522c4a610caa314ee2fd2324c6491491208e807882315490f6e31e830f0492308416942a787b60a9a64ac093011e0b42576caed1491324e286864a917718f4049808f117532462778016917722ec1674c8f960a32361e9809898ff001c9004c7d8d7247da63dc38b198d31661c582270f012a4654882270d163fb2601c6d516ed1f4e35c857f0fa52fbe5248b5695f31a942868af885db0bb41264a178d2e2fba230c63d043e0c3c1e082d30d2a161c3848b0507a6285c04c440188c210042984bcb81ba300a59dc68d18b124261918908945f16dc5e5437f86fe2cea507c57f145d1f5606e87d48e030ef4380437781f20dda4f8c031141d25ae2dd89f08d630224358474f87561d3a35ec51112d50d6e36086bd05a60d6c1684ab58d522ad2306c39102b9117e350860c807b00f422f4a4f8642293a601c045180531ce0e59112917f00ec45f4c6f88e6463a532d07514c9112631b8448952f395454b4bd980ba2f62634c63d0e11319e09e81051a010c1e16982d1060e0a6a53fc4a7175d0d961b28e7702721a344668a7e8a271a34289851114e60d32629cc531a0d2bf61e18afc8d5f03543574c6386421a9c1bf902898b30c945a4829714fd2a361c58a7f1519315e28882c298a710ac20d8b49189f26e44274c4d8b1e318a546ca8d005e0b0a624c2bf1d2124261c583bb1212398a0c8c1630321) (q (ReplayFast.packedGroup 6 0x1cac08780c50716004c0f981250272089c14944078f5e2c9a149c111052504e609280c50716004c0f9810f022204e4149c293062b246c5bb429396ce0a4c59383150f4e254209cc38b00260c844844125818a0e2c00981f30afa043c09c8125042e101c36f8b56880f0314092822716ce0e2c00981f3040e0a4c1bac9210fb61fb418acb75168e2c3424782c396de3192149cb67161a103c57a41258716004c06281f30afa043c092813916ee3374098895e85030f5c5b8410f8716004c39580c50716004c0f98cb1044e2ddc087891b040b3cb421b816716ae15b4096416786da2442096cb75168e2c342478b6f1f25043e1c58013018a07cc2be8512818b0e2c009919b16ee246c1c5801323360e2c00981f30fae03140b38b77042e24ec0878347136e04b42c9848702222bd41b68b27161a1e9c77a852882cf0e2c00981f3021e301c0b3801d003e0a0402785450e560a4c350876482cf0e2c009872b0716004c0f987d7018a043c49d8167058604742fb8205114a121c57a8b6716e230a45864205802624ec161811d0bee0c84120820521a20dba161c01303e6159459d85450586077485582df0ec90b0e25288a482cf0e2c0098c070d96043c0f98293023a01dc0b3861904d2099403f831485271b3445c8b52821f0e2c0098321196208948cd893b021e19f42fb8a991161043e090838b002632c410b86b7064207cc34b88a5021e101c252410f8716004c190867f0526439c08742938716004c0f98cb1042e048484e8225233626dc3658813136e20ac1498cd31efa01fc2a3412187160b0a062c38b00260c8434b80c50242049409c862f0bee0dd4351891b0716004c34b8321024204e4092862f0bee0dd43518b7682430e2c0098cb1042e08948cd85f5109e2d5a062c38b00261adc19086970242049409c862f0bee1784318919b06ea03141a3840886eb1adc1ba868f048217d2062c38b0026301c36681f30fae17840908139024a18bc2fb867f0d5e031429846af970a14c22f0c12109ee04c42c388b882cf09041228d1a82430e2c00981f30fae427465886cb0d9a085c11281670d5e04822dec2270b7616f45a48cb086c71b2c1b185e101222a8a1a4c67f0d0219f41a486cb0d9a17845d68edd151122f649087e1162a1edc8398b2c825304a45af457d9252218445e887f11be15f448048cb98261b2c34b88cb2081145e28b8c169243174c46a85b116d50a2614482ac814b02942398d18922b1b342d641098212153a484c9f921da0dca45cc5a5131122a6353824911550f3e1e788c891431a5c84e8cb10d822bec53945138a26193a43acb570d52283c52484ef169e26c4433d177013120864108d5d183d2166122825690a31b2c1228661049d209684f815884af0f5412b4043808604f240ec321151d010e34b83210d6e345c2e280428d670c840218a4e8d5f10ec8bf8a890b25084612b82110d661abc122803112120f52409c25302bd093e12786688fcb21d435047658c62129431547138d6e217490788a48dcf09141ea8ca88d672cac35b83210d2e095c10886af048217dc2cc46a1800a09b22a2c7a511720dba146c54b0bee151433f8bad094600d41208205051a27ba2a5c54b0d65197e01a84a30bf9196e66980930bee2c4401a462f8d5e0774317464fa1ba4272021c01b1952010c1ea4619848a3e9c13245ef842e134c4d78a728a8b15141208b0b040915c66998c34864f20fc193454b8d1235da1c6c01307170e2c1c689b68a6f2924593449d947e30e2204c70916ad0f5e3058af4864f17dc5cd43258e42099a099c5871a0e2e1c373402188362d22009c85105da0b0c01086cb064e3484009822715220064274876a80270f5c01083bb07860f0416183271a421ad466d8af507a613a421b801322b20db45b389eb1fa5004e21b8af50d9604cc19284f50616004a1ebc02107760f4c16182ed064e348435a8cdb15ea1b2c274836d086e3f447e9847b0136367403f8659174d0d463059216869733d482c83438066164a193c2c3064e1ad44f9432785860bb4098834300421b341a58147064d0d2e09885388687089c7f6868b06990c9e2898532864b19a438989d685db1ad44db421f89ea43120b3c1670a6e085c11285f48267087c0998994843f3f3c6ce84711fa1059e40e834c826711dc2348d9e82532afc1398a26824310ec8bf8a890b8a196a03bc5f70c32024c66940218d2e0084690858b05860bfc03b8b0507ae13bc19187810616034c10b81291a26059a03bcd21058613a469082c309de3484010858b0d2e0b0c17f8133044e087c09481211e5a1ad41e98cdb00ee0bb2090cd21058613bc69082c309d234848958133044e2bd4010858b0d2e0b0c17f8cdb217e087c7968225040e0f4c094843706da3e2c311832506960444090832711520db45b38a110fc21edc294850513350c9e66786971fa6026c58d4325844a087c2c5868d0d020c9c1a1854b214a3b82099c0211a420b0c2c5869705fe0f4c1a4868706d23794340908f19b604cc0948afd0daa1a3456f84ef05db10dc57a850113a104ce0108d210b160b0c1a486871bca2bf4340908f0d2e0bfc66d83690d1a0f4c094854b16d22d9c59384ef06921a34340908f064a1a2c1a8813315fa10dc57a849d05da10247e9845b01362282176c2ed0ae2347c689454b8b16) (ReplayFast.packedGroup 6 0x16c41068511162613a45a381670a0a174c3f087b70a5215f6088811511da05722b2d211164d15269088013042613a453685cb02ce2c245938b75167228e410688d50fc21edc6608af48a232bd459c8b710c16175224ec32918e9101e02b8a8486df17140ea407f8aca15dc274837b0aca15dc2778bb70b0e1a542e5840706de2c1424e807f048a144203fc30f09de172c2a4826b00fa01fc627436f86f615942bb836f048a291a288c5a51eee03621b7c5cb0026144403f879d1a0e0844134407f880e2edc2c3807f02a216b41b7857d0b4914462e580130b0e213c29c851104222d8c21d457d8a3a12722bbd21116ed15c610082ac804300845b84565a4222d5a120c32b04822a3a2aacaeb20d10f5635b83d48a93090410a8264804b0a1c01243d78ca60f5a109c24906de40bc4e482128a8f2ecc54d45458c6a164435b83bf1b56133a295c67b153d133e250855482e7133c0b945219fb217b47b245138516276a267c291152d0dae25080230e021a241b5449f851641ec32a89da8893016c562813a84232e1489c41e383be078c589868d0d16084464b4413800e0f1a113c227060d10262098528880f342c90443d780fe03621eac5bf15490f3e3188e56878702742478e308757020407a84fa874b14cc5c3853122fe04ea1b9c9c306e507c61c281f08737143c56e438d8b8a127a1c5c5111199028e051908687071ae435b906502fd01ee03d8a2886ff004c90a437580262ab21b9c6b707490dc634a86da86d7245c319403d88f200f21b1c3ab11910a6607a84f881e73cc48d882491a1e09a40798298869b19f44588aa2836f24dc0db434b80d60f1a113c055044d0d262868548868f161c1584333945e3fb2191c43508463082184cc3919b22b4c1fc8a7e824b143409242c38a1a32cc0f58bdc853718e434988170d063fb2149c0f305a50a361de828b0705095e3fd8b92846b112402c836a844f0ab413180d3053508962bf8576842f2bdc04e8a128423419c40242058d6e243a0ffc9f703e500b6015802d0b9107ce0fb8c1883bb015c624414b813a04e624788dc826f18f4069830905ea2f5426782ce825b1f2c813412982522a0434c8a9482531a6c34e8b3280270e346318012824301641834013871a466c009404393e62dda009cb7713e6004a010cfff15e9004e1c580430716004c09083231cee00841e18129015e15c41e78b768253008409086bb16ee18c450b8b5682430e2c0098d0516ae1a5c090838b002607cc19080210786304c43b8137066604446038207042e3cb45188167025204b44108b56825b0dd45b340cf819e020a094c4370a02059c7ca8623025214ac49041218716048408e8012824300841e1838b0d2e162c17f80c5002500861c58013004204768cd8b56804300841c5880f0026048427a80d90a3a34ca062cd0516ed02f6129836e80430e2c0108043a336004a010c3150716004c8cd838b0042004c19086e710390086010838b002607cc4db8b2b017a04b409c843702ce052c08e81ff0086081c10b8f2d03ba031451b84d301aa026c4948661073503160b38ae5117a2d9a021c1ff136e052c096838b0026008409c81f316560c846038205048a0f541b987510d9a02f433f8bad090e453402180c480ef01dc5b8404396e2010c58642058716004c6038b7706de0f5417e82ef172907fe4db814b023a0e2c00981f3004204b409c8b2b03fe081c10b8b770c62196c323865121c6197c04d88fb119e247c4898849089617420ffc9b7029604741c5801300422cac1908697180e1b341468b7682970e2c0098021136e427465886cb16ee052c42889ef0a420dba0eec487229a031449087db0fda0b0c5ba414b802632c484e86cd1656152c2f7814b0cfa07744f488b08297004c84e86cd0a9632c40a5824504a6036427a882482971b2c00989ef06de194411a862882732cac35c83210d2e089c6098c7b023a0d8c1a48c0a825b23d4010410f961e2c742258ad8818b2c0c4f38a2716622d740948ae9013a112c706407787ae2d9a021cc2915e900861c5801323360e2c00980c50d52043c122802103e615f402189c716ad00861c5801300ee00840628211167604b41a386b2825b0e2c00981f3018a1aa401080770422043c3d28b3b0aca010c5bb87130eca1a84240923480ef00841c58013018a1aa40f983210d2e427465886c1042e089c03b83710afa2d9c57d88a11552470c203812c80ef0e2c0098cb1044a085c84e86c10d96010c06283210d2e345c48d807721ce052a087d1f10025010e062838b22560e2c00980c50642010c42c8a8e8087043c010843702ce010c1c5801303e60314354832106e204e459d84ab0259010e01081390716004c06282110aca07fc112804283ff0e2c00981f3018a008409c8b7704222cec2b285450fca1d9209cc38b018a44ac1c5801303e632c40628021021e10dc5bb8205042220741a5897304a61e52087c38b0026031435491f1048a095c1c58013018a1aa4010822706420d3460986c1119500861c58013018a1434087919b1276008452481258b423262010c0130a1a193c010848306fd043e062838b03fe043c1c58013018a07cc19086970afa049443a8b76824b143460985bd0d822172087c38b0026031435483210d2e1adc3eb89b117ea171482c85a116522d5a062c38b0026))))) (q (q (q (ReplayFast.packedGroup 6 0x3a5c2a087511eb218d45b6866709f90f7687d9119089a00440a4411b87ba046c3b2cf550eaf3d3c389c4751eb10f7657a912b07b91936857883c87bb3d541b383dc82370d9c08d8f5515ca0f768ff864c823714ec08d8f511eaa1c4c6b483dd0ea3133425d8e050e563d4a389c05d0c6a2954041411b80ba0d9c63b8c79150e046c3728107155616dc6198a1f0d3e2b947aa46e58026230a08dc11b084b026c7ac411b86ce017454383f718ee31e4212811b0bae117450f411b8c6a046c7568268884b0d9c02e8425150d167e02e8a8701220414212c3f7087218fc6029058871714ec82b43678c6a0e2c27c84251e9e167c7a983f10716147c31a84671eaa268409582631c0a011425884150f1a1e4c87d86f312aa35a42408f5106ce3a5a360c9771319192e2408d688b3f3d541c5863509f213f42128ad316d2419c7a8859f0a823a5a2cfc4670cce3d62212c38b0c6a20047aa8f51084a119c7ac859f16da13f432586678c26026c7a8863501b20b7c16a8f5b19ae1384372464b8a7614f43a7459f884a120c6b48467071618d44008f511eaa14bc02e851f1ea6167c7ab84fd0c9614ec2d1464b98ee31e4844872b0f3e38143798a01130a199c7a4459f87e6122a212c38b07bb18d427c438b98ee31e41c5859f1ea2192c212805d0a5a132c217903d231611741ee800706ea09a4390811f04ca3d644b686c08c97192c33f908f16ad167e7aa851f0e263d3c3258ad308d20fbc286848b0b3d1d3e2d18f568e5711c436d471389763d4c7aa84af0a3e3a5c389871b88de3d62389c54107e6122c1ac8f570e07157c2d046e78fce3b62370cd691d2e1b7e23885410db71dbc4aa46c1813630722cfc59f1ead1ace17b8f3e802b3a5c48e810300291abe0ee82688d43004c09f469d8312198234dcf491e0a1a661ef8f4c8ce7004c0a14661829a3b6232fc53d1ea9196e7aa865588f63d62327d22d1db118d607a80fb04d518ce5fe8bfb0d9d00de13780368a8b1514057462f8e362592293c683243d08d647582348a0b141408a85268c533e9c5ea462385fe396436746198d362a82307c07d0ce50c7618e87ce8bab14f42ea45f5881623e4421437d80fa29441be8a808bdf1c840ae85e180b2023c3908483099a0764545811b025610dc551921e8bab11a448e855d8f361f042ae45d18ae612922decb4b0141165e31e885e8b27004c536457d803a46b224fc08b17d50f562af859e86d7062470e418f93ea063c536428d80fa21aa11ac5b90efa1a4c1de836b051620ec5dd8a9714e22aec652849f0f320f520b8c58f08bd003632085b911d60a2c0b8828d001a08d2116c53d0a863b1a067c019019d086e116821b006915de7b08da31faa3f847f188b31f5115262bb86390a9236f22bbc6391b7a23e42dc88e923a215ac2878577105a16042be45919eda14fc74c457d84321d020fbc68f03ee042c47145778b72152404a85770eee2d5a2bbc82b148d15262dc809509e720ac2794535a43616ec2dc84a6837b06f40dc810522bd048602f81208a2727d404e8b0c899f01f44ad439983ea004c118438d877e1ae431a84cf124e19dc8224355877a16e41aa828b0efa0e3454b8a7105fa144a153c20d17d909ce106831b04e6235464f87db0fc62d6c3ad82a7073114a600382d30cce0d72281c00718610b1e02b8a0123f60b1c82244bf80ae28046c68be718f90b6607282d918dd12f625e84be863b0c742cb42d1850a0b42256c01b19c110a60be8a60859f034c27c4281937214d210bc9490aae252a0b3cf5109be3d5a03ec28102ce004c03e410f93b2043c31182171c1903ce53b80350b3243a407940eb81d62f5214dd20908ae264a03fc74f059d01f63d5807d023a01fc1118047053601aa119c58717be26e42118530832b1d5c0a6884e81e70cb45f040c58852341a03ec37b00fe065403e852901e501f608e80c509de01fc0628639145a065408e919b002e0d1c2748549145e25842b28693095a08cc03e80350c1e0fdc2ed4195818a0474277807f018a15dc08e919b09d229b459c8017164e0f9c51c8af50a062c344fa840d032915264be894f06f6250c09f89570a9115de03f811d06f634140628639145a1f1c1048bdf136d03161bd80c48acb161c0f6407f80fe466c5b34549813a00048ac80ed0f8a09b20c1c639145a060c4b580348a5308a429445478b723352294c249156914461518f82886710842198a7687c71a34195832d170e14cc2a3813a85030a044db43d78a8e0cde09a842b23dd01fe03f82818d4630ea03fc07f136d078e5cb843b0a69077e1968c2280ff01fc0b3d211127501fe08e92111462059c08e81e300fe15dc187863d077a0ca433484f50a3a31d41e6407f83c6059c194811d242201fc009837b050232a40ef851c85032c9c140833707c6291219bcb2705020cdc504860b14550a065368281066f08342884281941228643708a2a83c7059c1bd82491959059e08e8167242228c20b3c3d724220a042bb811d242201fc2e584e902ce14a419b811d16260dec03f85770aca484400981e314da2d1c5ba85050afa2d520f1c63d03c50cde9088af500fe0f5c2b29211002610445b88a6d167214442d883370aae3dfa1ebc52906f615dc31e830f0cd20f5c3814529a422004c536837b00fe04742bb85492422172c2b28b711472) (ReplayFast.packedGroup 6 0x15fc2978f5509b203f46b486a11d2e054478280df0d3a019a07ec0030c6a01a42498e051eaa030c395853d0b4e3d5a034cf55000601a47a881d91c0a03f47a986e1029201a47a880fd1ea6136400181d91c0a3d54061848320be3a5c782854101be019c5708189183e19820a4c0691ea2040e38d8f5481fb01a47a88f5501fa35a423880fd1ad20fe425d8b6d012a000c0ec8e0500d23d4402e8f5512aa1ba437791190f82040c28f843f11d204c40828e971db215043f34131843a050a081cf55231a3a5a07ec3f909762db481a809509061c844638a3f023e3044474407b829a1b9a034c0fd1ad211fc1fb805d0c6a020c74b838b002a000c37280c300d2381482f8f05026231dc63c886900f61c942658aed208a104c0a683951db206245ac40fd80d2381400a805d000631dc63c8071231640f435286e50a5a01ec2578a6304ae0a741ba826880f70054001847d0dca14b481e918b0d4a017431a8c790efe13ec6f2842500f501a600181d8802b000c00a804583b2381200ac3f708fa3a5c0828ed9038e03f47aa838b029244b482e87350dde1fd4782905f1ad219544aa4003808a3d3c0018e05034a3c140ce8ed9037e061400a8d69007e038c0eb87350dda01d4025c4771ea900560018e05033a3b640d78055030a030c31a8c7718f23d5400a84811d2e012c05c86d509f5012e0818c7718f213042688f53208a3d5c2b0853f09b631ca00acf55008a3d3c0018e05033a3b640d780c30b1631dc63c8f5108d2005426084e509a23d4c8228f570af2154c29e8744802b01147a783ef1eaa01a40018e05034a3c140ce8ed9037e02240d78055030a030c31a8c7718f202e414a82cd057e0acc8228f231e7e3d5c02581ef00290a5614e8c7718f23d2407381d70e6a432c39d891d1eae0b1c8228f230576012c79f8f5903de2b22022c0031c0a0694782819d1db206fc02a8185018618d42668417008a17846b440459ea2038c0eb87350e6e1bb40228f230e0a11c47aa40459516133463b8c7914fa0adc1638f491e7e059c4c3400386ce3b640cf82951e0a000c6b480451e9e01740618f55012203740c28635073a105c7a8847112aa1bac377915b0e6e075c0e18f4d14ae28f4213cf3f0faa3d2220bc47d231644ac3bf801709f50e7601c80dd18ee31e425784cb0142411437d8f570e6e309a1b3c2951e0a000c6b487f50e6a1bb432d8954852b01147a781850186065c76c8e97038e16a47ab8f5508061c54881919d0abe158408dd0351ea5019e0e085fb0a820f743984003818601147a78067030a120c390905f1d2e04ac78285fb0e6a44b40018f5107ee167c1c586e6800701147a78e97030a030c033848320be3c142fd873322b61cd489681c10e4204ac31a8f550b1631e42a081490fce000c76c80a1033e12bc21b8de509f5019e06f8f0503b61c82022c0c3008a037406f8d691e0a16a482f8f551eae12042ea8f50808b3d5474b8045030a019c29d85410a7e3d447ab811b032e3c142fd873322b6028425784b123763d4a08dc045030a3b640e38103023612bc14a411b9db2040c0e380c3008a061408d829581421bd4066816d0353157c2d2411b881612c47a98bdb0b52419c52c877502c22b4c27785f480cf030c022818503521e6c37d811b01423d4425784b11ea6419c2af82951db2071c033429594b2419c0c280c30c6a31dc8dd8197033e3d5c782884b08aa192c27d41a9830a417439b87e70bf63b640cb8f0482370fbc234804518ee2474228844d21123d5c2f280c909c23d4c2d48f5b1e0a17ec5de87350e660a74896915b000a1f9c0508f491db212bc15082951e7d030e63b8c790236119c36d8f4f082e0e740c281a9095e13047028045036235a42408f551ea23a5c2a080c301421be489687e71db2067c25e40c38236119c1ce8185035212bc20b84c11c0a1b6c7a78045036235a42408f511eaa3a5c2a080c301be4774782879b032e417437341b192aa037460041a9882e18d427e839d0236119c1b38f5903623c140d481a71eaa109c24081511ea23a5c00985411a6e199c25344278c6a13f463c8c7709a906c636d8f4f0236105c1ce81b10a6a121435a8427023514d6702818508ce12047aa8d6912aa11543778f570e6e46ec3fa8ed8836306c41cec4170c6a0e742608262873b0e746b483670d42020408d44278102267a1cec11b08ce38144aa86e9223201c420b86db0c6a1d44017801b0062041474b8ed90fce14ec3a7801304d6109c27e85350739109e08d846700e21b6c25788f3053a08c421391a48ea30d9c3a7801310b51d3e0388268836301545f381b118ee31e45c644179ea61b6c7a7811b08ce3d647aa874f00aa013c02d8e051ad23c8c2e684168e9f3a5c3a8853b0a7e1d3a3a8ce971ea61b6c7a7811b08ce1d442408f5121121e5c3cd915b20ba1f9c76c8777030a065c0ce8f051c0a011406f8d668eef046c23384811ea242243cd905d0fce3b6436d8f4f0eee12bc25888331c091dde08d846706b2157c0a647519d2e3d4c36d8f4f0236119c1b386351ad200fc3a8876f0dd244643f38ed9162e079c0b0476f80f235a23a8c6db1e9e00fc08d8467030a2f2c70281a5033a3c1476c881f10791b6e08d8467090611f47aa8d691ea23a5c2a087511ea61b6c8448e050f36076482e819d0dcd1d466b48f511eaa)) (q (ReplayFast.packedGroup 6 0xc7328573206a12447a7853b0a461562061c067022e3d5c6b48f5501863b642d4870681870ffc06e80031cca062c22980fd01863d3a033cf550006399431a8c7701920ffc0338f4f0a4612044349039018e038429d8e9702163b6448c8b3d0fcd042e83285bf012a05940858555051e4292085c3ff08ba33d43ba8095005e006c086810b0a9e33cc56040678006019a064c00300f63d447aa8e9708d23d440018e650a4615040a191dd0192365438e87c30ab5050e2918464827b045c0018e6500823d5431a80df038a06345e081d7095e019c39a8f4f219624747a88481018d03860018e651eaa18d406384bb1e9e148c1ff845d0eea03841c441179ad2037403940e18abe000c73285731d2e3b640e387fc818f0ffc3ba90670a9a13e2050c0a11e0a18d463b8c790982031c2408d6901ca1abc7a440c78982419c1ff87750cde13e490e846113fa001c44940a187fe038c06f8d691c0a120481c88b70cde117445540739eaa000c7328d69007601cc3749119216e3a5a038c47b1ea900460018e65008231e402f80111ad2120c12e8f4900e23d6c16e87a915e60a741508b9517063cfc6f2839880e300446b4825d1e92038404d80031cca010431a80710dea027c1508f3f05ee0362038c0111ad209747a480e10e42120c04d80870c6a31dc63c8071014217642eb8223018e13fc27c818309761084086810b1ea63a5c34788d300ca11747a68f5105b607348cf40c79e9218d406c82f705fa3cfc7a682a113760f7c0ed8f048143120c31a8117018e10dc26580a0818f18d424181170006031a08bc4c909f2161c21b40a18906000c63b8c790d9e0284063ccb323162b847a8865f247e3d5a050c0130906017c21b86e3087a00cc89c8743078a05ea038c0cd002235a412e8f4901c2120c0018e65008231dc76c810100e20a741118215013e1be437e8af30e1e1d8c48c83050a3e031c16b843702d63cfc2648395056a413c50a830280e3000c7328ed921f600446b4825d1e920384009848300be010403884af01421be438787e91232147c36985cb0c2101c600981f904ba1c84241805f013618d41d5821109f218e410c8233196e10e42b583f71ea62c847a890890a76197c7ab84910e2e1a6a008c09b0006399402080710362255440684af0dd21bac14e90fb21a645947a480111db2040448c81170a3e0cd40fc86f1154e176431a8145055e0bac558862680233d2402f80031cca04f40a18f5b028a1dfc7a8814f07da00441d488fe828b3d6c2eb908116da3d4c0a28f5108fa0fdc737903c828b0fcc0a741438c6a0bc455c413d9e920bac2444131954e189a08dc3f9116a419a07ec095000639940208955036212bc83385d10abe02d476c40c38186119c1fc845d19ea1dd4001863518ee31e425d8a590dba16fc0fb816f09f23cc46fc84368187030c23384bb19ea0fe43ba910f0b7e419c4168d03086e1b2467340c388ce1dd431a9035097615cc7e584f8816b000c732818b02021ba437580cd22b605b40018e65031618d40e48f4d14ae294c213407b80ce3d3a01fc03f1ea901a617882fd0d323d22033c3f900a6120c462403f837e000c73281011d2e00fc6b480e3117e114c3918f4f02da013e2af9034807f074c001815d1d2e399408087211e9e2b0c3859119236e1f9c7a8853b17b500560018e650202137c29e8c730abe40d47a7800b923a3da456140039d2e019c7a880151e9e3d5400180c30c6a002c01881051db2013c0348d69007e1dbc37486ef22321cdc3f3840307163d5c27285a904c63c143fa8e0480d3002c027803100ce3d44240886922562bd2027c0150ec9002e00a8f4f1eaa1c4c0338f51002a000c0618c7718f2002c76c806900f635a402780130286161c52485310cfe1a34606407b9e0a00547a780030c6a01c403781610dde1cdc3fa8e05011e015405a8263027a0d9409d4069818601a42d48f5680d3002c76c8f55000614fc201871d20ba1f0c37785590a3e01a46b481510d4101a600180c30c6a31e44aa8e05016a01a4131400b80ca3d5407e8f570a7e073c08d8003183600540058ad300f605446b480c3072a157c0338f510c6a31dc63c8ab905aa04c40a183bb036a411c702808712aa0374374910b14ba3d4c27183ff097a187c7ad413185aa015402d8e051e46021c4aa80dd0dd2297486b84e320361acc7ad411b81fa3d5c7aa853f00ce3d4400a8f4f0006030c782811b1ad200fc326411b809e12045708a490ce503f600a8003018630ac0a28d0700f603f40b0804f0ce503f62d480c280f704fc09e805b0f0101be01f883c80cf019c74b4069814e2342033c06701863d5400a8f4f08d2150403484e515c101a60338635000601a470280b50c86110c0618c7718f2154c003904480d3019c7aa80151e9e11a422180030186139474b854115c2154c2cd85a9029a3c140348ed880cf3a5c0338f5309b218d400182631c0a00547a784b11eaa11a42a08bc906b21e6c2af905d00f5019e31a800304c638142218f5501863a5c2a0806702ce16a4782864f00d301bc3fa40679eaa00547a784690a8215745e44015818601a42bf80151ea203f4033811a81fb030c03485890a5e000c233801304c1005606180690b1214bc36686c900ba000c1fb8015087e230c5a28f59013604c2033c0030c6a01a42498e050186) (q (ReplayFast.packedGroup 6 0xc732800b1ea6365438e879f0e364222020c00b1ea61b7c7aa403f9d2e002c7a98f5109b2001478280031cca31dc63c81d903323b640e3803f1e9201046b4803b01ca3d54238854100ea0f74374404187f6099201fc1d900b20b344fe4011801e13e405b8a01102d003e26880d119d5001601f800b1ea6003c7a7800509b607140468f5500ae35a4008800b1ea602340078f4f000a136c0e2803f00ae35a40018e650a460fc4233848109163d4201fc2d50c6a3d6404d80d8801f3a5c0018e65000a00fc7dd912d0e6a003c02080c10bf501060028e97007e000c73280ff00163d4c26d81c503a6023481980df01c638142f78d68807f14ec2a1918b1ea1003e0018e65030a0634022400583a6002c7a980031cca001426c8f51001e00fc6b4803b107a1ba488c80411e9e11f41fb8e9707163eea020c1d300163d4c00284dd1eb6003c7aa80031cca00fc6b4803b107a1bac3c786350a460fc420a84b11c0a023c03480d8807f074c0058f53000a13647a88003090200fc7a78011800639947aa852303a6002c7a98e9702ba03fc8eb806f1c09003e7aa80030caa35a401f8756800b003c7ad80111e9a18d40208065000a2b2c172404181be039c7028f49011e2a9a002c00f1eb600447a681c300163d4c04686352346456c0028e05011e036417883df1e9100160018e6515260f7c14e80051e91003e0088f4d0386074c0058f53011a000c73282e9001e3d3c0398e050082037c03d804f00c6027a03dc0031cca01cc702818d01be00447a682e903863d540058f53011a01ec6b48063224e22fc74b407b88ce000c0078f4f03a618d4029815d010501ce0078f4f1eae18d463b8c7900f6119c54581d9099a01ca03dc0111e9a0ba40e1800b1ea602340018e6500f635a4031803b01c6027e85a883c80f7003c7a78f570c6a31dc63c8a8b03b213342418073878a034482284f8801f003c032c0651d2d01be2588d80801f3d54389800b1ea602347aa80111e9a070c17480571ad2000c732852308163d5c00780df01ce38147a4804d059a3d64037878d21f61e847a8848104ba227c79185e30a7221c2037c00b1ea60fc40018e650a46012420c84150b9a12bc0ee8f22801f002c7a9808d03860ba402b8d6907e2000c73285230092449c8d1870f0f22453c20a84af09623814026883301d2061414e83df15863d2400782b30bbe3cfa02bc06308ee038c85a806e80233d540058f530006399431a8a571e7e00447a780490a460fc402b8d6900c611dc071806f0dd61bb43c784150962381404787171eb6127c0e08e9680af000c7328f5500223d3c291800b1ea618d402b8f5b10821c5c702809109623604033c1011db1015e0018e6500223d3c024863514ae3cfc0e9800b1ea60b8c02b8a3d0122023c76c81b3149a381440d84b12465015e79f82e300163d4c30a8647000639947aa8f4f0a463d6423a80571ea212045798b830a72457456b40578f42179c25b401183a6000c008804f9ad200fe0ae872080233d5432a80e30006399401d863514ae20f4375915b007e38140c6809f198e00447ac403f8dd6434c37490d70dda038c0018e650076018c31a8a571e7e0f240058f53011e2a2c0ec871701b228f414e81851eb645e416a8f490bbe127c13f8f5f001e06fc5be401582d2150c38e879f1791002e001804f1c0a0054026800b007e3d3c262847f023500fe02b818500160ffc0338ed9007e3d5c0e580031cca04040278e051eaa2b0c38580cd02da157c26084a480af013c7028015009a18d42ca400b809e381400a804d0c6a165401f8f571eaa3d4400a80031cca019c76c8101030a002c03d4015807e3d5c0338ed9009e38147aa8d6900e602847a8847100ae061400a40578a7a000c73281d91e9e148c232891c807f00fc02784c11c0900fe0018e6500ce3b64080804f1c0a3d5431a80c31e9e00fc05d80b901d2061400f8d691586114c252870b017e157c5cf403f800639940618f4f0092019c76c81010112013c7028f550c6a0a7401f801f009a015c2538d691e46184c031847715620b541428f3f03de09f43a686ed0db201d41f780a11ea100fe0618f4f000639940338ed90202013c7028f550c6a02dc0c28ac30e16033401f8f05035a031c5b4855f02da071c74b403f80ce00fc76c40c7878a31dc50a40c3809e381431a8c77224a130c6ad8c55016b0f1450a4067809e381431a8c7718f213040338f57016a061441980b7112635a4039801f01ca038c2538f491e0a18dc160904703cd02d605a856f0006336463c8635009e38142608f551cca2ac406180b71126076400d801f1e9e05ec253852313b20ef431b8b80818702d463c8c770c6a013c70280671eae13047aa80950332243478280c3094e031c6b480e300e5031e02680e9006a01a420e40c3800639941f683f907fe3d3c7a8852308d214f424d40b598f231dc31a804f1c0a019c7ab84c11eaa000c73291d320ce12947a78f5107da148c234848a80cf13042b985d102ea421400f81a1017218dc82285a0809f3d540018e650082013c78280df031a04f47ab80671db215cc81a8f4f0a4637bc74b4067809e3c140018e65031a00fa027cf55012a000c73280671ad203740618f5108e225540638ed90316114c05a804f1e9d031e0338d691eaa030c7a8847112aa1bbc3e081171eae) (ReplayFast.packedGroup 6 0x3c74341868b0cfa014c7448c0a8023013c024891500ca097c024815d09de014431c825d0026097c35a804f009216b42c38c91044613a40748045145a2b34334864704a6216c11781070ace098464180291452486c82c85af145e0d345b8810f00d600443ff8a0706fa01a45338301148101a6146840d0aae0f9c78c401180d20042035c9ed13ba26fc4f089d50fde2712034c0690bd62f146508f0e80d33bac1b58f1280cb13bc10f87211e39013e27785a50c7228b400984e9008a1a4c356801700d62b34032866909ea169c02780d90e2e194c311806912c205f4037841280d3019431c84f50cd2013c06c8653008a1ab400b8a2d00262dc430c806900e229b45ba8b4713ea2a8459385b50a0901c6473823280d31ab431c80650cd213d402780d905f6004c6cb404f89d21ab400b804500d6224c5b4804e80cb011427486ad002e01ac5b4865901da013a031c3f51b1501262d48048809f026c43f88611252237c1e18900809318e427480451b7a012431c8693208e018c470817f0cd1012631c8049009e19a449d8658809f0124027893b1301013e02284e90d9a13bc31c8069009e004c032404f809e088c03884ef00e6004c1e340738092005a038c4f50c721a4c80381e080d31d1c0394067891a3afc238853f20090196024804500c9012631c84e9008a36f402785ab210e14ac0d5878320f21ad435684ef0b521a4c2548669060617c4351913f1a82097c2ed918b23fe2624803819b03a2279418e857700922b82027c63919c6004c02284e9009e076c2d484ef03a6019c0b180690e8e01c2039cdbd0b8101c65368b0d13ea2bd40c78b270e52045420687670f66241c19e807d154101a631c804f03b6019c27484ef032a05f400d876a80cf01140278f3103b6019c032c06514d9019e2d585a909d2303c28d822480cb2dc42d484ef09d2076c2b68b4716ea2c344fa848f0b6a019c30c8aa10a0a2c9c392806480cf2bbc032c463167200847fc8ff70a7e3ae2031c6930c72118427485ab0c45013e277801709ea0782022c4e9008a270c31c866909ea0b7a024c04908f611c47ec404d8c1a2512024cc251b4901162a489c3062621ea01fcf991e6d002e01f863b008a0124005404b8d261892024c5830d7215140bb83bf071a0132005c0450d72160c31d8049007e012c250804f06e60e640058a0b00c501363678679100d012e0328067008a00fc35c85830c760124026800b0f7e01a4025406f8a3a2702034c1f51599019e032803f009a011435c85830c76012400584e900c62d0c11c85a280cb011401f86b90b0618ec024804d001602b41e580638c76139c3b4840709ad013631d803f008a086456685830452013426984e904f101364b580450452160c31d8d7714e2060c0bc83b90cb2234a022c045009e013202bc679074e1b3a027c63b0b0612842a5862b0ca22f1a026c4e90b0609e4026830b178d013601f863b008a01342c1804f09d209e43348bc705f60994133915909ae0c941c88b56809b05dc0268f08809f011435c85830c76012405685730097012c04a863b0d020ee432c804f1a8219a2027c63b178e19644a9404d8d8e19e4830404ba10e27ca024c69723f101162768a6f15962b1a01fc583077a1ae468889f2801f06e422380ef001d00f600984ce8077475c0de40158056024c00c8095046218dc316400b8066007c11840058c0e0bec127400380220054001847d1e9d000e00884670006399401f8d69007600143758078800b000c7328f550a4600fc6b4800b1ea60fc4008803b08ce3d6401e8f23000a3c1431a878f21a6105425784b11c0a131c0c2819900ce2b0a008c03f1ad201147a7804b002201147a7803f000639947aa8cc30a46057c4b24011800a3c140248011153a3d5a024c0450ec900460018e65007e35a401d876f00163d4c26d8011002a415c01880451e9e0fc40028f050dd21e2c24b844f0abe3b640be8ae703b625d2008c01520ae007c0228f4f00163d4c31a8c7718f212bc25880111c09011600a80450a76462a022c03f1ad218d463b8c791eb23a5c0228e0500e2000c7328f59013600fc6b489550dd244640898f4d147a09aa022c4cd00b2004201fc01509020014782800318ee31e401f918b207a014c1fb86a5008a10e454384cb145e3d643008a2d013633bc88b8981106d01169148df9139900fe74b803f000639947aa8f4f0a46002c7a983f10092005424080051e0a3d6435a8475008a381425884150f1a446485b8be51ead0116419901115b100fe0018e651eaa3d3c291800b1ea60fc40248015090200147828635030a00fc0ed8e9709f203fc25781190e221e4c7ac8475082900fe001873f1cca3d547a78523002a12043898964802b3d4474b8811002a3a5c0058f531ea200fc081908880830ebc6ab403f800639940058f5307e6136431a87970f361e8c82e849910121f9c08983531db23d34048871718ba45e200ac0031cca3a5c07f800b1ea63d4426c80051e0a18d463b84af007e3d3c2588e05011e01046b4917b002a3d5c2d48a4309fa011429d859d097e2b6a022c04917921e6c3cf905d0de620bc6ca40418006399407f800b1ea613640028f05009a20cc1d081851db23d540e384690a822b0c1ee870a807f3a5c2578f51000a3c1431a803f1c0a01046b4848322e63d5c0e78f550a82)))) (q (q (ReplayFast.packedGroup 6 0x1fa042c031010a016c09a832b0642001c60480491535021602d8321065a0cac1948015000e04ec451805511322dda02dccc300930124195832d00b6023c042803480b70124018832d06520c8400a811d1bf21924617813b03e20e14109834680930cac1948015009100c61958329002a00c4024c049000e143432180b1052e016c1834049803e0064003850d170e1b242c781210692330c451822680630cb419583210d0e001c34a8c31006200d40248df91492161c2b283e303d60c8c22f8c0280930cac0188687000e30c402486c90c7a19040f681e5008a05c45bb406f8c7a2dda024c0310d0e001c6188329002a488c49e8a03139e03aa018c031107e0492018c687000e1a542c386cf0c7a08aa00ac03106560cb40248015012a00d41ff9208802b0054003869500de14bc50a406f806218dc345862d0126005419486a9149202ec84b91f300de168205dc04900620cb431b8013002a1adc911813a80d7097c05e4049802a18dc35b869500b601544738049179e16342944049802a00c402d86370d160154024800705a6007c00c84a50261005600a8221002a01ac02c8cc280d7005431b800700d60b4c00c8a3a809318dc63f40158c6e1adc911803106560cb40038637002a325401a80490d162a2431380691bf218dc4b68c3c8107475c1498082809300c419580070c6e005464a8280802b00c43458013002a0122034c41b198500564e18014809300c4195832d006a37e4194868b00d202ec0248124817718dc003850d0b1e47bc0dd8a89056e18b2057cdf916ad01a6018832d065218dc35b922302f500c6018850d19861adc5fa85b900261aa4003869500d202e421586ad040a22ec49640318d52004c35b8bf50b8e17140578031061e14945bb4031800e143434a83b71326081409a8030815f048c0258028806318dc1db86b703d61fe45c7813a805329242868c9915a6168200dc04b0062006c014802f0d26175c079404b8d52435423e80af01761aa486a896100361f24009813f006214641968b4d00960dd4281917e817702bc009813f0a5e1c84009813f0586077c0148249070e099c32c8b76815f00bc0148031132602e483884ad015e18fc91b8960815f0cb400d8029005e01f4057838516a2094c39e40b98d5211f486a40af8d2610cc2eb8598804b0094057405188b2014205bc9ab167102b621b843d00b2215a052c00516ed02861648ca304cd027e13881870e9101ee2dc888f0a8e18743144079811e2e24419407380260e4a038c97b074901be097811f073629dc193406b8c6e0b42034c5bf06dd0126287804880cf01f4580406581f245ca028c5c30495013e1c28240809b01f43ee404980621af2023c639145a088c7e6804703b20c1a011c5b91386008c471835513c500fe173803e808b14341eb40118b121d0a002c4ef000a18e42748051009e2c840b1857f1aee307c033869308c21ae40248045002200cc018801f0b7608244e5876b0bb60eec58283a70746216c2058aa90cb219a4523865305f61aac35a860d04be01344c5897f114e12e44a385850972085a008c0050afe18e42748051009e2c846bb80670d26118400980470cb219a452382fb002228b40348b730069013e31c8d2b009d0116002857f0c7213a40288d7700ce1a4c2308049008a004c516804723360194566889309ea36f4037851d183e05e406c8659048a01a45b98035041208bc51c806b12ae0e143a5892480d7144c00040698bc6176c2dd8c1080cf019c034919b002d01a60348045000a13a44f8863905e501a6002857f09d218e441f8d7709de32da033c6930c72401c002846107a60114274804909de005c1cf86ad00a22c840d0819f19c61e0c35a84631442097c0ad89e504b6094403385011fba3ea46d18fd51ec2136416c40679fbe3acc6d28e251fb21b7c7f140518a1e32da027c4e9008a129a008c179078d001602780491d1201a431c80711fda1e0c008919b00090046277806900d6004402886ad09d201145a780730f0601e40338ae108e61b044c885eb1add01ce03c806709d201140358b4f081601a402880110f0601cc239844b135226644bc80cb091e150c69e407389de01a4035878309d201e4033840b00a20114039896f12d225944b889630b6a179c15486170a7a310203cc06b09d213bc034878300f628840338443008a2d3c3568051009e01242d6858b002601e4741892b0d8101e631784f1089624fa033c4e9008a01ac5a780690d5a014400884ef009e01e43c184631ff601cc3608067200101e60348783013601a431c806b0d5a014400884ef009e13a4024804508c601ec510807920e23b7400985ad09ea421c366858b09261a04317804d014a060421483cd062219a203dc051009e012400985ad0b16161c09f407980d21ab4277846309d201140358b4f00a2013c73c8e7d1c721b0429f8e7a80e725a44b8848f12c501c683c806880d701a431c90790bb501a602889b680cb004c1a5405180a2013c277801f009216b42c3801109d2019478e88c702b5019611480518c7201442ed84e9009e01242d6858709de162c008801304c2056a028c04f009216b42c584e90b0e18e4277876b002216bc33e85bb0b6e175c84390590f2a0d140b08013070a29e456c8ae313a629140948504802313bc02784e9009218e434980110bba) (ReplayFast.packedGroup 6 0x2ee414f8bbe815f1b1436386c3004602bc40c80b30a76017406b863281671a4c34a847d150d02c65d48475174102b605680af88f611dc67440ad99ca02ae23c8d08814f0d3c2778abc81271a4401e408f8d222ddc3498697061e1964049808f01360f446368c9d17ae0a8c440409989de0d3a023c05d150d00c627780228053336c1e98073197232ec36a4023808e2bd200bc029077a00c2006cc9b002e003401188f8811b0cbc3b0408ba01a404c2b08f0081131da4056404b84ee012a043c53d0fa1021618e8b3500f701ec3364083a3fe00144d04047a3fe25d200bc027102a0c3c111804719460dfc00b4027a43e16dc1de868b079a1904013407f97aa30fc8d9407b8c42148203cc3bf02e501be0028298805b00b436c406b82b226da034cb4723fe267202cc2a1054a3c9a02acd55094d014602882a3054a322a028cc5b0542317a027c5f90499012e6b98db30bda370a024c689175501065b384110c1d00c6145823500f500b6018802d111624e2018c93923fe211449c804f006201048ff80508083021c045888d0dfe277a018d19b23fe20c2016c03112720104044808d010e240c431802d11de31843e6872f190e064c429889d02220f041c78f3d1d1500b649c890b0082218c01889030096022404680870b0e00b447e85070ad21c9c3e681d30e5e064c08880488063242c018889d0fa624c2018c90b006223041de8335127201040258759096900c60208863072a24e43488041009601542c0890b19b20444018889d0782029c50a83088063022401882bd00fa22b202ac089010e23bc02a877b0e5a321c027405591b6013e009889c8093161c46b884f03b240d42d68c2b0d61010649c890b00aa0f144b3804100260122020c08d010e1ae444a8041009e2f42020c895230a1ae405991c10082396202ac08d010e022c02a8895230e46fa02ac01300aa13bc498405580aa21944438a25077e221402c888909d2225a02cc08900b222443c18923058a1f6c5ad919b1436220a02cc005112d015602491ff077e021c0458829106a236c3bc86f7111a014642380051099013e6a490a6809743a444a40498eb22892018ccab11b5006600c82748053024c04a80d50cb9005634a8007005200c45248df911ce012432080ab0846001400a86b70b72012c0838c330a9a33b2025c9c30c82086c1448034802b161c0248007002a02ac5248649169e1b440784049808a292425d8015008a001c3688c30808b02bc0148bef0a5e28cc5ab8b77002a001c34a8c8f18d100c60188df9144500c601890970d5a26ca018c771212e00a400a850d10da1ae433d86b70aa233ec04c90ad1d5a0e0c38b871e805b001c618802901e2117a014c6ad0052001c5118c6916ed00a65e780150d761adc35c86bf10f22d3c64640158a1a1aa400a803100d600b40248029179e012c02f841b009e1a0c35c8ba3095602640378013042a016c022814101363452027c029002a00c4035802d0092012c354850d0d2a1c340ff404b90f2330c7688068805300a40248525068e267a014c02d0442012c0038c310a1a00c434a804b201e01ac21d80288097482435f850d08b614c4024804b0136033c38c404b8026143401686bf13f601ac21d875d0d72012c2d0850d005a1afc4fd868300621aa45d182150211012e286802d0d7e27ec0248df914f6016c17782f50859012603580310a1a48248f980490096116c02786b90d7e0e0c3ae85a10a6243fc2668b78809f48242868695047a2d42025d2090d2a0ac482c86bf23d501269049097005a01ac01880150d52143434a8bcf0e1a115c0f9868307061d745d183ad21fd00b60358031002a1aa4286869500a2012c02a870d009200b4027829a8097012c028909700621aa4003850d0d2a330c298812f0d921afc64a82ad0a2e08044c9405580960144904806b0062001c2868b8522fe051c1fb81ed132600d482c86c906e2016402981a305a6294c0ad404b8a1a2f3c3218c93172e10c4025405180d600c400a86a90a1a1a540288055005b00ac047802d06b61a3a02acad10a1a015403c80150a4a2f3c0248ed108360cdc09180350d2a1aa46ad88670402165c5bb405180aa01e4768841b0a1a0cdc024812300fe014401a407f80aa116403c8c4d00d61aa400380d5117608ec1248bb480f30154024850d00f214c45c3807e80f30154024806b00620054034c6bf0b0e16045fa8069002617ca034c5a10ebd01265e7806b0062005435480070a1a1a54659806919862f347d786c90d7e10ac05c8c9515aa0122037c6831681015602a8df90a4a267a02ac0550a4a01ba02ac06b0062005435480070a1a1a5464a8079003a007c02a82d3060e0d6c52f85c9241208f41bc830d0a3901e60358031002a1aa4286869500f22fd4042808303fa172411e855081070214018807917ea001c041804b00d6005405885c907b629241ae8266816300c403c8bf5010a170c0ea4085806201e435486950a2d01e6025850d00f1012e0038c9500d600c4354850d0aa232641fb90590876012c35c83830eba0b2c17a8a7b0b41012e286869517ea208c3c2804a80ff004c02d40798d7e14c2035c0310a4e2fd46238a2e80b7012c09d40498b9207cc00e857080631494024803106560ca400a80070a1a016c042909719260e140b0853100f21b24113806b04ba)) (q (ReplayFast.packedGroup 6 0x26c1af824900be006c217841f14ee011c5a8805903c5011e00a891b00a60d7c02f801b013609248c586030ca62f1a00dc2490d4e026c00d918b0f76180c478917f0ca645ac023401b8492026c4a0843b1e62006c608405f84920d7c218843516e603ac0998cf880a7246c00a805306be0372029c0e100a610c448d801501d2462c02f80eb8c0619945b9405f923603842188053002a03a48c5809b00be04d412380dd0cfe1a242ff866504da01cc506815a81d304d44739097139a01ae039806a81c3026c00a80e1048626e406e40e19236005406e867f0d1214347b840dd991226da06dc83911ee2dd42d98a5b13ea28e457f809d041a04e206ac16300d1005606a801516ad035600a91ff1341034e0888017018e14ca00ac015018713bc03dcb7723fe26d2031c0b122ae0a9a00ac0e923fe005400289a7018626b200ac9ad01d21ad451090870d4641e4061806304f60052031c42f16c9005606187d909f618744d1801501ba179c0708dbe802b487c00a404b91ca02f200aca8b0fb240f427d80d301b603ec30e8b8b00961764133824d03f600544a6404b99c60944025807b01aa3c6c1ef806281d3029403b407588ce01d2073c4670ab1008e236802281cb11c401140e188e6008a06fc47700450376237802281b311ac01140d788d2008a06ac47b00450346225802280d315ec03440cf894601a2066c17900d1032e0bb8068818f160403440b58afe01a202dc6b900d1016602e805a801f1b2c007404f85f6013a007c6c9001d005600a80591c1a0a7c709405980b21442055cfe30a823aca043c087016a02ac76040b58bce08b2043c0871d8214fc80140ab8b2214fc2f490008133103c011409780022d9a040c31b063229d200acf271bfe0a84794400796e200145b38c29004500065bb8001002a001c5ba88d50fc21eb4040806913e61fc45864081800e2d5c2748b57183e121c00a800116ea23543f087ad09662c32003c01516ae0c540038c1f0a2a166c1c0401596ae0c54011840b082214da003c00116ae0c540118007164e00542748096802b2d5c3f1875b09d22d5c00a8a390d6e18c438488e714920c542e58b0d206a2de48bf8147068617f41dd808104de29b46c889f4800f01a4318800116ae0c54011801314da001c08a89f5016a13a404080970fc61db418f8ace812f2cdc1ab8b70800f366485985d30f7219ac19f400196ae0c5401185cb012e1adc5bb8631019228e40038015000202ac04c8b2713ea01a41b68593019228e408a90b3061e0f3c3da8b710fbe0d4204bcb7716ea081c5ab83150046032451c863d000e02ac034830f05960b4c1378097018e13a458640c9841a164a001c00316ad031e2d9848f228e103c2204003861e18f404083bd009a04dc00183631b1d030e305802281833bcc7f285611fbd005e2878068801b18dc0068016817f15d403440bd905a01a203cc3c900f2281205dc58b009a2dda05cc557004502d619a80668167000c5ab40b1841a0d02000c00110f902be0008872815b000405a40ab80021182053c0010405026600083688127000455b408f80020bfa044c0011e110206000900680a3000440b404d80022c12023c001104d00ee01d897b0ee501060008608807713945ab40398b0601a2018c89b09ed00462078030801710440114003802200060618691136e0224001800b0d8a1b1c36180230002055401c8bf70c6611bc23a8bf3008e2fc201cc6910d2a2c9c0478041004602f462883e9195d000602080030016023c36286c70d221a5434b825f23ae00ec4ab803904b20c9400040418006002c04786c70d221b0c0ab825f019e475c169894f00a20bdc52140018d86023c36382d30d8a1a4c348863317c62fa45f880010b9a0a94513403980161a5434b8155027d000e01c800300821a44592804c8083002c34b86910d2a183c01180410d2610dc0408c4b20be02fa040c08f07ca329a026c0030d221a5c0264039800602240494003800600e4005808106c10226040800a808f002c34986950f0d000e00586750ce21a4401c8481199232fc02380030c0a17ac5b840478072332404d82fb138d00e60058023199200e465e8053016632fc2378cc48073332401184751989002e55e80990016029c01c8abd09d20222005c00b0046011c01c40a78ce2002c34a869115ca19dc01180390aa2011e23d80ae8073008c01c80b1173100e60058abd0d2619c434886950cee10dc2748ae5018215440238b7a80172e8404786930d2a002c01c8caf19ca10dc45783f7095e2f4c3b480bb18d500e605580228017008c3498695001600e2044c0230d261a5401cc43710dd002e011886f19e21a4c34a84ad095e022455e808f0d8a19dc65784e9097613340728cfd17a600e42d0855f0016272c4c181850b79022655e86930d2a02e40538023011221bc53584368113029c01180b9157a1a4c34a808909d210dc0564089814e008c05c80ad014e023c34986c70d2a0fdc666876901120ce463580c117c5030e047861b15790306348869515ca14ec06b40bf99ca2fc405ec55701ad010634986910d2a1a5c02040bb854a095a05ccabd0d8a19c434886950d2e19dc5d28b7f1742153c29f80b901ae2dec05e8ae50b5a054c05d40bd957a1a442778b2c81770df45c840b98d221a544cf84ef0a01014604780511786) (q (ReplayFast.packedGroup 6 0x17dc148804107610006041800080b7202c00040599442000202bc0a30001013e4bd8000809345bc0004047a10e0002022c6a30001010e34f800080831b2c66a403f80ea42a4073403d94e20a1c3424039802e007c4c78400800f001c00040378f060002018d19b000100b635680008053013c3344027808200c2011c03900d1008601080231b3e037c7ea402381ae008c6d140219fa236740728fce802f161c4d08011a3fe0002006c6b50001002e00080a3010613da003c08300e1000e04880728003026c5ab8b7709de2d5c021800b16ce000c00f8b770002001c66d859300fa0034187801106362c3404c83e1006e118c0408fa4801b00040098b770006161c006808f078e2edc4db400d94722dd4000859300862d9c5868acf013209ca003c01314da2ddc006801100062edc01e800100862d9c5868099000e28e4013827306762dd45848076800f2ddc0068b6700862c3404c80110636000c5db803d0002161c056877100522dd402d8037091e001a008c001159d0036000801314da2b3c00980670002004c5bb80030b0e010c5b38b0d013200341e38a39011e09cc5ba400d96ee24d45b38043161a02644fa8003003e2ce418d830f001a184c1e78b7100ee21242d8833b242e173c105820f0fb61f8c285850916b61e243b6802d013e2e743a68f5f07d500365bb8001001a2d9c0218b0d013227d4001801f16720c6c5ba85b3193e081c008864705c1004618783fd060209bc00b82c901de098c62a87ea801b0c3c31e80030b0e010c0058c69011e236436b90ab00fd00060098a6d00ce2d9c010820d00c2010c5bb8001161a02644fa8aa1063226f464f8b71001a2dd2000cb6700420834001800100c2010c2c389f5161a027404c801104de3644155875500ee0d7c6974021800228e2008c00316ce2ddc008820d008600845ba805f01a60a0a010c003002208347668b710b62018c46e8111090e0124427400b96ae164c023831b00160114030803f00062d9c00f805716ee00a45928b0d002213bc01b802080af163c0958a65047d011e0058061159d01160058061159e0c542c9831b16ce28e4106803f16ee01145ba8c9f01b245d2022c003003e0084005806118e100fe00980668017002c5bb863d0006007c5ab893b061e13bc01086690ca6291a01bc7f71152081c049400b8086002c5bb4027947203245b3400b93ea28e4586809d0006007c59c8b6716ae03242c380110016005c0138b750b66235446e81270fc2121c1f4872d032201a2013cb6700062d5c00880c9003e00342778020801b0274006400b96ce2d5c00880c9013a017c5ba800b16e2003647b8ecd090e09bc6428db0801713bc0684005802e011a001cb770016004c5368b57164e000c00280670f621ee45b38b5b0eda0034567800100c228e402280b0801b2d5c0028b67167e1d2418f89b713ea0444103820d14722bc401b823e80072d5c02b8b39000641ca005cb2716ae00145b384ef0015000e27780b880032ddc0008b57016a0132000c06f02c6009c5ba8b77000600345b383bd0d7600fc482826f01662c342d9914716ae00043f98c691f7a04b201fc06f02c600345b3802716ea2ddc02c803f00da02cc02b8fbd164e2c34204908b204d00fe5bb83bd0d7600fa037cb7700060ef41da826f07660c5c8f1800d16ce009c5ba85b30d762d5c00080b318d202dc7de8b0d091e3432013cb77000601645918a6905be0c440138404807f31a45ab402785161a1419883bd076a1c040549197019e29c2006cb7700b2000c013803f093a003202bc00100ae2d5a00fc6ad012e1ab400f80a5003e37e465980c700de1a94381850d0a9d01be00f80a7199618e410486ad136e01bc82c815b00ca154a00fc6ad015e025400f40af815e21e421186ad023e02ec49d8c1081770ae40538332815f029c51780af0d5a161c5a940af8a5e486a053c50d0572029c06285632086031c3819052814f1ab404b40a59bf22d4a04ad19b012a026e0528b56812b149404b4093993e2dd2030c06116ad02061c289b680e70254034406b835216b2030cb6716ee01640538061000213bc3a54061836e26da02cc0bb16ad015e0028b6680a702e4005892e808b369c536401b9b8233dc6a8401580361e0c00a401f80e60bb200dcb77002a006c00f918b01d6091c04d8a4716ad007e009801b086a2d9c218801f00a6005420588e7008a036c28680c7170d006e00d891b002600544f980590d4a015c03086830b6e02ba030c91b003627cc02c8057002a1a940098061087602bc4a082f923e9018602c80151236006c4f980570d4a026c00284231e620b3c4e684f907b203d48fa806102b601aa02bc0150d4a143404d8057084616dc39c40578d76143400a809b22fe2e1421d877f1512024c11b86530cc6291c02b87030ea5015e35d80c700ae01a202ccb57000a005448d89f3170a45fc54488f716ea161c8c58c4300a6102c02c884f022202040bd8a4a810300145b3804d14722c344fa805f01aa12e202cc015123627cc5ab8005170a45fc54488f716ea2d9c2c3918b1886014c205804700b2013402fc5b314720324586814b13e9016600a918b1886246c4f98b57000a2e148bf8a89008e2d9c47b8b750b66004c00d840b016e29b40408b39161a141c3f887ad1005011e06380be8037014c48d8013002a) (ReplayFast.packedGroup 5 0x13006e00444d68005000e0c64000800b0012014c001400b80f6004427789a08007000c008898a801300b400889968003000400889a6800f0044018895c800b00444ac4001800201ea001c0370046008400f80030b0e00140038009004a003a003c011136a000c00880050026161c2748006800b030c001c04f00060014019803c800b0014001804f001a03d4390844509f100160158003800a004400f80130006013c0108017170e14cc1ea800b004e349a005c005002e00e40028003009e14c400a800b00350016010800500f6226c01080470d02011468086cb077600440108017009a011c022804f0a66015c2be8449003219640148266800b013c00b85310836011c0228533170e00ec02b8003004202440828035000a13f4017919717160072002c017009e14cc08280030042226c8cb4003809e008400f80c7000600fc05e8005019a4534020803b090a10ac20d80470e8201542fb804509e600be27e8bf9171600ba020c03f000a031c02780410a62002e25d800b146500fe00f85a2804700dc027801f002e14c42998049131e008a010c031004100ae00b8483007d00860158020807f013c298402b80222792010c02b07a600fc02c804b0042003400a8da51fc603947ec403f803e010c597402b80860f4c00b851f008e19fc2998531005600542418fe31d66369478b80e701c607043de803f22324082021c3d30086005c023867f0a6211f4028404387a6005c023867f008614c401c8051802a02ac7ec4021801a0082025c01f2316311402d40498056005c020c04f0a6500ae01b903d090600aa006c7d9001900ce0aa800c805700340a9802b01f20ddc025402b8046106c01d8839001a008c20d805700ba054c205802b01f200541bb804711ca011402480130066017c0888017006e069c0568a83011a0f4c0608a3500f2287403189fe80671254006402b801a007c0198255001a054c07b88e5006e0ddc0238c370d020114015905b0026477c1dc90490afa380a019c00d004601040a980f9002a0ddc4728047008a014427781e5113600cc4f280c080a300340a9803b008e0114340837701f2015c00f8e2d001a054c47281e1001a00dc32b8397034e01443228d010142094401540418cf6011a011c023000210bc13d4023801a010482f852d02a603e425d801506ee239400d80228083003482f80130a5a054c00b8a33074a065c0348065002a006e045801b01ca010202fc37b001901067fd90050ac23bea01ec0170a6500ce5c581e880570f4c0428a3510aa021c7b7402580d6032a00ec0330056007401e8089004a13ac322402f806600740158a71005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37141 : (runProg 6 (evenMask 217) (s37141,get4 s37141 0) p37141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h32 h64 h75 h79 h84 h96 h103 h104 h108 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u32 Z3268 32) 62) 64)
  have u60 := (R u64 (R u62 (R u32 Z3277 32) 62) 64)
  have u56 := (R u64 (R u62 (R u32 Z3279 32) 62) 64)
  have u48 := (R u64 (R u62 (R u32 Z3280 32) 62) 64)
  have good : Claims4 f s37141 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R (R Z7828 u108 108) u116 116),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),Z5227,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),(R Z6172 u75 75),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2661 u116 116),(R Z6955 u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4252 u63 63) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1049,(R Z5479 u60 60),Z1049,Z1049⟩,⟨(R u104 Z1851 104),Z6424,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2957 121),(R Z7159 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4644 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,(R (R (R Z5737 u48 48) u63 63) u127 127),Z1182,Z1182⟩,⟨Z2083,Z6664,Z2083,Z2083⟩,⟨Z3384,(R (R Z7393 u108 108) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z650,(R Z4859 u12 12),Z650,Z650⟩,⟨Z1423,(R Z5964 u75 75),Z1423,Z1423⟩,⟨(R u126 Z2380 126),(R Z6827 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3610,Z7634,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3966 u60 60),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z902 84),(R (R Z5291 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1744,Z6236,Z1744,Z1744⟩,⟨Z2758,Z7002,Z2758,Z2758⟩⟩,⟨⟨Z269,Z4313,Z269,Z269⟩,⟨Z1079,(R (R (R Z5508 u60 60) u63 63) u127 127),Z1079,Z1079⟩,⟨Z1905,Z6492,Z1905,Z1905⟩,⟨(R u121 Z3047 121),(R (R Z7234 u75 75) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z472,(R (R Z4706 u63 63) u127 127),Z472,Z472⟩,⟨(R u121 Z1265 121),(R (R Z5785 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2140,Z6723,Z2140,Z2140⟩,⟨Z3443,(R (R Z7484 u108 108) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z686,(R (R (R (R Z4888 u12 12) u48 48) u63 63) u127 127),Z686,Z686⟩,⟨Z1475,(R Z6014 u108 108),Z1475,Z1475⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6850,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3661,(R Z7682 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4014 u12 12),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z945 84),(R Z5338 u60 60),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1764,Z6300,Z1764,Z1764⟩,⟨(R u126 Z2816 126),Z7056,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4419 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1116,(R (R Z5576 u63 63) u127 127),Z1116,Z1116⟩,⟨(R u104 Z1954 104),Z6544,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 Z3199 126),(R Z7277 u75 75),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z490,(R Z4746 u12 12),Z490,Z490⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5834 u63 63) u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2198,(R (R Z6762 u75 75) u116 116),Z2198,Z2198⟩,⟨Z3501,Z7569,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4951 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1544 126),Z6056,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2547 121),(R Z6881 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3729,(R Z7750 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z88,(R Z4116 u60 60),Z88,Z88⟩,⟨(R u84 Z1013 84),(R Z5410 u60 60),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1815,Z6360,Z1815,Z1815⟩,⟨(R (R Z2877 u103 103) u127 127),(R Z7091 u108 108),(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4554,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R (R Z5679 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),Z6606,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3325,Z7336,Z3325,Z3325⟩⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R (R (R Z4825 u12 12) u63 63) u127 127),(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨Z1363,(R (R Z5859 u63 63) u127 127),Z1363,Z1363⟩,⟨Z2310,(R Z6802 u108 108),Z2310,Z2310⟩,⟨Z3547,(R Z7601 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R Z5034 u60 60),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6112,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2611,(R Z6899 u116 116),Z2611,Z2611⟩,⟨Z3782,(R Z7791 u108 108),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3840,(R Z7832 u116 116),(R u1 Z12 1)⟩,⟨Z869,(R Z5256 u60 60),Z869,Z869⟩,⟨Z1706,(R Z6188 u75 75),Z1706,Z1706⟩,⟨Z2665,(R Z6967 u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4271,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1056,(R Z5486 u60 60),Z1056,Z1056⟩,⟨Z1873,Z6448,Z1873,Z1873⟩,⟨(R u121 Z2961 121),(R Z7170 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4668 u48 48) u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1212,(R Z5748 u60 60),Z1212,Z1212⟩,⟨(R u57 Z2097 57),(R (R Z6694 u108 108) u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3390,Z7427,Z3390,Z3390⟩⟩,⟨⟨Z654,(R (R Z4866 u12 12) u60 60),Z654,Z654⟩,⟨Z1430,Z5978,Z1430,Z1430⟩,⟨(R u126 Z2388 126),Z6833,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3619,(R Z7648 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3983 u12 12),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z906 84),(R (R Z5302 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1752,Z6252,Z1752,Z1752⟩,⟨Z2767,Z7016,Z2767,Z2767⟩⟩,⟨⟨Z285,(R Z4362 u60 60),Z285,Z285⟩,⟨(R (R Z1100 u30 30) u54 54),Z5538,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1921 u103 103),Z6504,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R u121 Z3060 121),(R (R Z7253 u75 75) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z478,(R Z4716 u60 60),Z478,Z478⟩,⟨(R u121 Z1274 121),(R Z5794 u60 60),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6732,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3454,Z7515,Z3454,Z3454⟩⟩,⟨⟨Z691,(R Z4894 u12 12),Z691,Z691⟩,⟨Z1481,(R Z6022 u116 116),Z1481,Z1481⟩,⟨(R u104 Z2489 104),(R Z6859 u108 108),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3674,(R Z7701 u108 108),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4030 u12 12),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z952 84),(R Z5371 u60 60),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1771,Z6316,Z1771,Z1771⟩,⟨(R (R Z2847 u56 56) u63 63),Z7060,(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4490,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1123,(R Z5581 u56 56),Z1123,Z1123⟩,⟨(R u104 Z1961 104),(R Z6562 u116 116),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 Z3207 126),(R (R Z7289 u75 75) u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4774 u12 12),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1336,(R (R Z5841 u48 48) u60 60),Z1336,Z1336⟩,⟨Z2232,Z6769,Z2232,Z2232⟩,⟨Z3517,Z7578,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z719 7),Z4968,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,Z6068,Z1553,Z1553⟩,⟨Z2556,Z6886,Z2556,Z2556⟩,⟨Z3738,(R Z7763 u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4197,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5415 u56 56) u60 60),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1820,Z6380,Z1820,Z1820⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7114 u108 108),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4566,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),(R Z5696 u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2070 104),(R Z6622 u116 116),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3351,(R Z7358 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z615,(R Z4841 u12 12),Z615,Z615⟩,⟨Z1372,(R Z5863 u56 56),Z1372,Z1372⟩,⟨(R (R Z2320 u46 46) u61 61),Z6808,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3568,Z7605,Z3568,Z3568⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5046 u63 63) u127 127),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z6126,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2620,Z6920,Z2620,Z2620⟩,⟨Z3795,(R Z7796 u116 116),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R Z7842 u116 116),(R u1 Z16 1)⟩,⟨(R Z885 u20 20),Z5271,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1726,(R Z6202 u75 75),Z1726,Z1726⟩,⟨(R (R (R Z2692 u20 20) u56 56) u60 60),(R Z6978 u108 108),(R (R (R Z2692 u20 20) u56 56) u60 60),(R (R (R Z2692 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4291,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1067,(R (R Z5498 u63 63) u127 127),Z1067,Z1067⟩,⟨Z1883,Z6460,Z1883,Z1883⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7185 u75 75),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z440,(R Z4686 u60 60),Z440,Z440⟩,⟨Z1224,(R (R Z5760 u63 63) u127 127),Z1224,Z1224⟩,⟨(R u121 Z2117 121),Z6708,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3420,(R Z7449 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4871 u12 12),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u84 Z1440 84),Z5990,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 Z2394 126),Z6840,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3635,(R Z7656 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3991 u12 12),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z915,(R Z5308 u60 60),Z915,Z915⟩,⟨Z1756,Z6268,Z1756,Z1756⟩,⟨(R u126 Z2800 126),(R Z7025 u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z292,Z4382,Z292,Z292⟩,⟨Z1104,Z5547,Z1104,Z1104⟩,⟨Z1931,(R Z6520 u108 108),Z1931,Z1931⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7262 u75 75),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z482,(R (R (R Z4727 u56 56) u63 63) u127 127),Z482,Z482⟩,⟨(R u121 Z1280 121),(R Z5805 u60 60),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2183 u108 108),(R Z6744 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3469,Z7539,Z3469,Z3469⟩⟩,⟨⟨Z696,(R (R (R Z4900 u12 12) u63 63) u127 127),Z696,Z696⟩,⟨Z1495,Z6030,Z1495,Z1495⟩,⟨(R u57 Z2509 57),Z6866,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3707,(R Z7719 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4044 u12 12) u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z998 84),(R Z5388 u60 60),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1789,(R Z6334 u108 108),Z1789,Z1789⟩,⟨Z2855,Z7067,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4510 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1127,(R Z5661 u60 60),Z1127,Z1127⟩,⟨(R u104 Z1966 104),Z6576,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3317,Z7300,Z3317,Z3317⟩⟩,⟨⟨Z583,(R Z4787 u12 12),Z583,Z583⟩,⟨Z1340,(R (R (R Z5849 u48 48) u63 63) u127 127),Z1340,Z1340⟩,⟨(R (R Z2239 u75 75) u108 108),(R Z6777 u116 116),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3524,Z7590,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z725 7),Z4994,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6080,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6890,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3753,(R Z7772 u108 108),Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z141,Z4224,Z141,Z141⟩,⟨Z1025,Z5426,Z1025,Z1025⟩,⟨Z1827,Z6400,Z1827,Z1827⟩,⟨(R u121 Z2949 121),(R Z7141 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4590,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),(R (R Z5705 u56 56) u60 60),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2074 104),(R Z6638 u108 108),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3357,Z7367,Z3357,Z3357⟩⟩,⟨⟨Z625,(R Z4845 u12 12),Z625,Z625⟩,⟨Z1389,(R (R (R Z5868 u60 60) u63 63) u127 127),Z1389,Z1389⟩,⟨Z2334,(R Z6814 u108 108),Z2334,Z2334⟩,⟨Z3575,(R Z7616 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5054 u56 56) u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),Z6138,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2651,Z6926,Z2651,Z2651⟩,⟨Z3806,(R Z7812 u108 108),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3895 u12 12),(R Z7852 u116 116),(R u65 Z20 65)⟩,⟨(R u84 Z894 84),(R Z5283 u60 60),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1736,(R Z6224 u75 75),Z1736,Z1736⟩,⟨(R (R Z2741 u54 54) u61 61),Z6994,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z259,(R Z4306 u60 60),Z259,Z259⟩,⟨Z1074,(R Z5504 u60 60),Z1074,Z1074⟩,⟨Z1894,(R Z6480 u108 108),Z1894,Z1894⟩,⟨(R u57 Z3032 57),(R Z7220 u75 75),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4698 u56 56),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1239 57),(R Z5777 u60 60),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),Z6716,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3427,(R Z7464 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z680,(R Z4878 u12 12),Z680,Z680⟩,⟨(R (R Z1469 u30 30) u61 61),Z5998,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6845,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3645,(R Z7669 u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4002 u12 12),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5312 u60 60) u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1760,(R Z6286 u116 116),Z1760,Z1760⟩,⟨(R u126 Z2809 126),(R Z7046 u75 75),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z296,Z4406,Z296,Z296⟩,⟨Z1110,(R Z5564 u60 60),Z1110,Z1110⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6534,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7272 u75 75),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z486,(R (R (R Z4731 u60 60) u63 63) u127 127),Z486,Z486⟩,⟨Z1302,(R (R (R Z5816 u60 60) u63 63) u127 127),Z1302,Z1302⟩,⟨(R Z2188 u108 108),(R Z6755 u75 75),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3489,(R Z7553 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z702,Z4923,Z702,Z702⟩,⟨Z1499,Z6046,Z1499,Z1499⟩,⟨(R u121 Z2538 121),(R Z6872 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3715,Z7735,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4086,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1004 84),(R Z5399 u48 48),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1799,Z6352,Z1799,Z1799⟩,⟨(R Z2873 u127 127),Z7073,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),Z4534,(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R u7 Z1135 7),(R Z5670 u60 60),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),(R Z6596 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3321,Z7322,Z3321,Z3321⟩⟩,⟨⟨(R Z593 u75 75),(R (R (R Z4798 u12 12) u63 63) u127 127),(R Z593 u75 75),(R Z593 u75 75)⟩,⟨Z1349,Z5853,Z1349,Z1349⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6789 u108 108),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3533,(R Z7595 u116 116),Z3533,Z3533⟩⟩,⟨⟨Z795,(R Z5019 u60 60),Z795,Z795⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z6096 u116 116),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2605,Z6894,Z2605,Z2605⟩,⟨Z3763,(R Z7780 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4240,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1041,(R Z5452 u60 60),Z1041,Z1041⟩,⟨Z1834,Z6412,Z1834,Z1834⟩,⟨(R u121 Z2953 121),Z7152,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4614 u60 60),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1172 71),(R (R Z5716 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 (R Z2078 u103 103) 104),(R Z6648 u116 116),(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨Z3375,(R Z7379 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z644,(R Z4854 u12 12),Z644,Z644⟩,⟨(R Z1393 u75 75),Z5956,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2345,Z6819,Z2345,Z2345⟩,⟨Z3594,(R Z7627 u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z847 65),Z5204,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),Z6160,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2657,Z6937,Z2657,Z2657⟩,⟨Z3821,Z7820,Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R Z7829 u108 108),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),Z5231,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),(R Z6176 u75 75),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2662 u116 116),Z6956,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z189,Z4255,Z189,Z189⟩,⟨Z1051,(R (R Z5480 u63 63) u127 127),Z1051,Z1051⟩,⟨(R u104 Z1857 104),Z6428,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2958 121),(R Z7161 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4647 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1196 32),(R Z5741 u60 60),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 Z2086 57),(R Z6668 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3385,(R Z7407 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4861 u12 12) u48 48),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1424,Z5968,Z1424,Z1424⟩,⟨(R u126 Z2382 126),Z6829,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3611,Z7636,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3974 u12 12),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z903 84),(R (R Z5296 u48 48) u60 60),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1746,Z6240,Z1746,Z1746⟩,⟨Z2761,(R Z7005 u108 108),Z2761,Z2761⟩⟩,⟨⟨Z270,Z4316,Z270,Z270⟩,⟨Z1082,(R Z5529 u56 56),Z1082,Z1082⟩,⟨Z1914,Z6496,Z1914,Z1914⟩,⟨(R u121 Z3048 121),(R (R Z7244 u75 75) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z473,(R (R Z4707 u63 63) u127 127),Z473,Z473⟩,⟨(R u121 Z1268 121),(R (R Z5786 u56 56) u60 60),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2151,Z6724,Z2151,Z2151⟩,⟨Z3445,Z7491,Z3445,Z3445⟩⟩,⟨⟨Z687,(R (R Z4891 u12 12) u56 56),Z687,Z687⟩,⟨Z1476,(R Z6016 u108 108),Z1476,Z1476⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z6852 u108 108),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3663,(R (R Z7683 u108 108) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4022 u12 12) u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z947 84),(R (R Z5339 u63 63) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1765,Z6304,Z1765,Z1765⟩,⟨(R u126 Z2818 126),Z7057,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4420 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1118,Z5577,Z1118,Z1118⟩,⟨Z1955,Z6548,Z1955,Z1955⟩,⟨(R u126 Z3204 126),(R (R Z7279 u75 75) u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z491,(R (R Z4749 u12 12) u60 60),Z491,Z491⟩,⟨Z1322,(R (R Z5835 u56 56) u60 60),Z1322,Z1322⟩,⟨Z2207,Z6764,Z2207,Z2207⟩,⟨Z3503,Z7571,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z713 7),Z4961,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1545 126),Z6058,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2548 121),(R Z6883 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3732,(R Z7752 u116 116),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4119 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1017 84),(R (R Z5411 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1816 u103 103),Z6364,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u104 Z2907 104),Z7092,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u7 Z339 7),Z4558,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),(R Z5685 u60 60),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z6608,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3326,(R Z7339 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z599,(R Z4838 u12 12),Z599,Z599⟩,⟨Z1365,(R (R Z5860 u56 56) u60 60),Z1365,Z1365⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6804 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3550,Z7602,Z3550,Z3550⟩⟩,⟨⟨(R Z806 u79 79),(R (R Z5040 u48 48) u60 60),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u64 (R u32 Z1616 32) 64),Z6114,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R Z2612 u116 116),Z6900,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3783,(R (R Z7792 u108 108) u116 116),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3841,(R Z7837 u108 108),(R u1 Z13 1)⟩,⟨Z873,(R (R Z5257 u63 63) u127 127),Z873,Z873⟩,⟨Z1712,(R Z6192 u75 75),Z1712,Z1712⟩,⟨Z2669,Z6973,Z2669,Z2669⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4275,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,(R (R Z5487 u63 63) u127 127),Z1058,Z1058⟩,⟨Z1874,Z6450,Z1874,Z1874⟩,⟨(R u121 Z2962 121),(R Z7179 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4671 u48 48) u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1215 84),(R (R Z5749 u63 63) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2099 57),(R (R Z6696 u108 108) u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3412,(R Z7430 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z657,(R (R (R Z4867 u12 12) u63 63) u127 127),Z657,Z657⟩,⟨(R u84 Z1434 84),Z5980,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2390 126),(R Z6835 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3620,Z7652,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3984 u12 12),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z908,(R Z5305 u60 60),Z908,Z908⟩,⟨Z1753,Z6256,Z1753,Z1753⟩,⟨Z2769,(R Z7018 u108 108),Z2769,Z2769⟩⟩,⟨⟨Z287,(R Z4364 u60 60),Z287,Z287⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5541 u63 63) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1922,Z6508,Z1922,Z1922⟩,⟨(R Z3069 u127 127),(R Z7258 u75 75),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z479,(R (R Z4720 u63 63) u127 127),Z479,Z479⟩,⟨(R u121 Z1276 121),(R (R Z5795 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6733,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3455,(R Z7518 u108 108),Z3455,Z3455⟩⟩,⟨⟨Z692,(R (R Z4895 u12 12) u56 56),Z692,Z692⟩,⟨Z1484,(R Z6024 u116 116),Z1484,Z1484⟩,⟨(R u104 Z2495 104),(R Z6861 u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3675,(R Z7708 u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4038 u12 12) u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z958,(R (R Z5372 u63 63) u127 127),Z958,Z958⟩,⟨Z1773,Z6318,Z1773,Z1773⟩,⟨(R Z2848 u56 56),Z7061,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z316 7),Z4494,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1124,(R (R Z5583 u63 63) u127 127),Z1124,Z1124⟩,⟨(R u104 Z1962 104),Z6568,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 Z3208 126),Z7295,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4775 u12 12),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1337,(R (R (R Z5842 u48 48) u63 63) u127 127),Z1337,Z1337⟩,⟨(R Z2236 u108 108),Z6770,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3519,(R Z7584 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z720 7),Z4971,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u32 Z1554 32),Z6070,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2560,Z6887,Z2560,Z2560⟩,⟨Z3739,(R (R Z7764 u108 108) u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4200,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5416 u56 56) u63 63) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1821,(R Z6386 u108 108),Z1821,Z1821⟩,⟨(R u57 Z2946 57),(R Z7124 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4582 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),(R (R Z5697 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2071 104),(R Z6624 u116 116),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3352,(R Z7360 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z620,(R (R Z4842 u12 12) u48 48),Z620,Z620⟩,⟨Z1378,(R Z5864 u60 60),Z1378,Z1378⟩,⟨Z2323,Z6809,Z2323,Z2323⟩,⟨Z3569,Z7612,Z3569,Z3569⟩⟩,⟨⟨Z811,(R Z5049 u60 60),Z811,Z811⟩,⟨(R u32 (R Z1627 u30 30) 32),Z6128,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨Z2623,Z6922,Z2623,Z2623⟩,⟨Z3800,(R Z7799 u108 108),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R (R Z7849 u108 108) u116 116),(R u1 Z17 1)⟩,⟨(R Z887 u20 20),(R Z5275 u60 60),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1729,(R Z6206 u75 75),Z1729,Z1729⟩,⟨Z2719,Z6985,Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4294,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1070,Z5499,Z1070,Z1070⟩,⟨Z1885,Z6464,Z1885,Z1885⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7198 u75 75) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z450,(R Z4688 u60 60),Z450,Z450⟩,⟨(R u84 Z1227 84),(R (R Z5767 u63 63) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2119 121),(R Z6712 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3422,(R Z7451 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4872 u12 12),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1443 u96 96),Z5992,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2401,Z6841,Z2401,Z2401⟩,⟨Z3641,Z7661,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3994 u12 12),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R (R Z5309 u63 63) u127 127),Z917,Z917⟩,⟨Z1757,Z6272,Z1757,Z1757⟩,⟨(R u126 Z2803 126),(R Z7031 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z293,Z4384,Z293,Z293⟩,⟨Z1105,(R Z5549 u60 60),Z1105,Z1105⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6524,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7263 u75 75) u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z483,(R (R (R Z4728 u56 56) u63 63) u127 127),Z483,Z483⟩,⟨Z1282,(R Z5809 u60 60),Z1282,Z1282⟩,⟨(R Z2185 u108 108),(R Z6746 u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3470,Z7543,Z3470,Z3470⟩⟩,⟨⟨Z699,(R (R (R Z4901 u12 12) u56 56) u60 60),Z699,Z699⟩,⟨Z1496,Z6032,Z1496,Z1496⟩,⟨(R u57 Z2512 57),(R Z6867 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3710,(R Z7727 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4047 u12 12) u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z999 84),(R Z5395 u60 60),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1790,Z6340,Z1790,Z1790⟩,⟨Z2858,Z7069,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z321 71),Z4514,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1128,(R (R Z5662 u63 63) u127 127),Z1128,Z1128⟩,⟨Z1968,Z6580,Z1968,Z1968⟩,⟨Z3318,(R Z7303 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z584,(R Z4790 u12 12),Z584,Z584⟩,⟨Z1341,(R (R (R Z5850 u48 48) u56 56) u60 60),Z1341,Z1341⟩,⟨(R (R Z2240 u75 75) u108 108),Z6782,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3527,Z7591,Z3527,Z3527⟩⟩,⟨⟨Z758,(R Z5000 u60 60),Z758,Z758⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z6086 u108 108),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6891,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3754,(R Z7774 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4234,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1032,Z5427,Z1032,Z1032⟩,⟨Z1828,Z6404,Z1828,Z1828⟩,⟨(R u121 Z2950 121),Z7145,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4594 u48 48),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5706 u56 56) u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z2075 104),(R Z6640 u108 108),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3359,(R Z7368 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z631,(R (R Z4847 u12 12) u60 60),Z631,Z631⟩,⟨(R Z1390 u75 75),(R (R (R Z5870 u56 56) u63 63) u127 127),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2336,(R Z6816 u116 116),Z2336,Z2336⟩,⟨Z3579,(R Z7619 u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5055 u56 56) u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),Z6142,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2652,(R Z6928 u108 108),Z2652,Z2652⟩,⟨Z3808,(R (R Z7813 u108 108) u116 116),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3898,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,(R (R Z5284 u63 63) u127 127),Z897,Z897⟩,⟨Z1740,(R (R Z6228 u75 75) u116 116),Z1740,Z1740⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6997 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z265,(R Z4308 u60 60),Z265,Z265⟩,⟨Z1075,(R (R Z5505 u63 63) u127 127),Z1075,Z1075⟩,⟨Z1897,Z6484,Z1897,Z1897⟩,⟨(R u57 Z3033 57),(R Z7221 u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z467,(R Z4700 u56 56),Z467,Z467⟩,⟨(R u57 Z1242 57),(R (R Z5778 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z6720,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3428,(R Z7470 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z681,(R (R Z4881 u12 12) u60 60),Z681,Z681⟩,⟨(R (R Z1470 u30 30) u61 61),Z6002,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2428,(R Z6846 u116 116),Z2428,Z2428⟩,⟨Z3647,(R Z7671 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4006 u12 12),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z941 u20 20),(R Z5320 u48 48),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1761,(R Z6288 u116 116),Z1761,Z1761⟩,⟨(R u126 Z2812 126),(R (R Z7049 u75 75) u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z297,Z4408,Z297,Z297⟩,⟨Z1112,(R (R Z5565 u63 63) u127 127),Z1112,Z1112⟩,⟨(R u104 Z1951 104),Z6536,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7274 u75 75) u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z487,(R (R (R Z4732 u60 60) u63 63) u127 127),Z487,Z487⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R (R Z5822 u48 48) u63 63) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2189,(R Z6757 u75 75),Z2189,Z2189⟩,⟨Z3491,(R Z7561 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z703,Z4925,Z703,Z703⟩,⟨(R u126 Z1533 126),Z6048,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 Z2541 121),(R Z6878 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3722,(R Z7737 u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4098,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1007 84),(R (R Z5401 u48 48) u60 60),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1805,Z6354,Z1805,Z1805⟩,⟨(R Z2874 u103 103),Z7075,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨Z334,Z4539,Z334,Z334⟩,⟨(R u7 Z1137 7),(R (R Z5671 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z6600,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3322,Z7323,Z3322,Z3322⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R (R Z4811 u12 12) u60 60),(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨Z1351,(R Z5854 u56 56),Z1351,Z1351⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z6791 u116 116),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3534,Z7596,Z3534,Z3534⟩⟩,⟨⟨Z797,(R (R Z5020 u63 63) u127 127),Z797,Z797⟩,⟨(R u32 Z1611 32),Z6100,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2607 u116 116),Z6895,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3775,Z7781,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4243 u56 56),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1044,(R Z5462 u60 60),Z1044,Z1044⟩,⟨Z1838,Z6416,Z1838,Z1838⟩,⟨(R u121 Z2954 121),(R Z7154 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4616 u60 60),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1174 71),(R (R Z5724 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 (R Z2079 u103 103) 104),Z6652,(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,⟨Z3376,(R Z7381 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R Z646 u79 79),(R (R Z4856 u12 12) u56 56),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1394,Z5958,Z1394,Z1394⟩,⟨Z2346,Z6820,Z2346,Z2346⟩,⟨Z3595,(R (R Z7628 u108 108) u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5207 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),(R Z6162 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z6939,Z2658,Z2658⟩,⟨Z3823,(R Z7821 u116 116),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R Z7830 u116 116),(R u1 Z6 1)⟩,⟨Z859,(R (R Z5234 u63 63) u127 127),Z859,Z859⟩,⟨(R u65 Z1703 65),(R Z6180 u75 75),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2663 u116 116),Z6961,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z194,Z4259,Z194,Z194⟩,⟨Z1053,Z5483,Z1053,Z1053⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6436 u108 108),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2959 121),(R Z7167 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4648 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5742 u63 63) u127 127),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u57 Z2089 57),Z6672,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3386,Z7413,Z3386,Z3386⟩⟩,⟨⟨Z652,(R Z4863 u12 12),Z652,Z652⟩,⟨(R u84 Z1428 84),Z5972,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2384 126),Z6830,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3613,(R Z7639 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3976 u12 12),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z904 84),(R (R (R Z5297 u48 48) u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1749,Z6244,Z1749,Z1749⟩,⟨Z2764,(R Z7007 u116 116),Z2764,Z2764⟩⟩,⟨⟨Z271,Z4350,Z271,Z271⟩,⟨Z1088,(R (R Z5531 u63 63) u127 127),Z1088,Z1088⟩,⟨(R Z1919 u103 103),Z6500,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u121 Z3058 121),(R Z7248 u75 75),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z476,(R (R Z4708 u63 63) u127 127),Z476,Z476⟩,⟨(R u121 Z1270 121),(R (R (R Z5787 u56 56) u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6727 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3446,Z7503,Z3446,Z3446⟩⟩,⟨⟨Z689,(R (R Z4892 u12 12) u60 60),Z689,Z689⟩,⟨Z1478,Z6018,Z1478,Z1478⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),(R Z6854 u116 116),(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3670,Z7690,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4023 u12 12) u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z948 84),(R Z5361 u60 60),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1767,Z6308,Z1767,Z1767⟩,⟨Z2821,Z7058,Z2821,Z2821⟩⟩,⟨⟨(R u7 Z308 7),Z4470,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1119,(R Z5578 u56 56),Z1119,Z1119⟩,⟨Z1957,(R Z6554 u108 108),Z1957,Z1957⟩,⟨(R u126 Z3205 126),(R (R Z7287 u75 75) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z492,(R (R (R Z4750 u12 12) u63 63) u127 127),Z492,Z492⟩,⟨Z1326,(R (R (R Z5836 u56 56) u63 63) u127 127),Z1326,Z1326⟩,⟨Z2210,Z6766,Z2210,Z2210⟩,⟨Z3505,(R Z7574 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z714 7),(R Z4964 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1546 126),Z6060,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2550 121),(R Z6884 u75 75),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3733,Z7753,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4191,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5413 u60 60),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1817 u103 103),Z6368,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u104 Z2914 104),Z7097,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 Z340 7),Z4560,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R (R Z5691 u48 48) u60 60),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2067 104),(R Z6614 u108 108),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3327,(R Z7349 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z606,(R Z4839 u12 12),Z606,Z606⟩,⟨Z1368,(R (R (R Z5861 u56 56) u63 63) u127 127),Z1368,Z1368⟩,⟨(R (R Z2318 u46 46) u61 61),Z6806,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3563,(R Z7603 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R (R (R Z5041 u48 48) u63 63) u127 127),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u32 Z1623 32),Z6120,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2613,(R Z6910 u75 75),Z2613,Z2613⟩,⟨Z3784,(R Z7794 u116 116),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,(R (R Z7838 u108 108) u116 116),(R u1 Z14 1)⟩,⟨Z882,(R Z5266 u60 60),Z882,Z882⟩,⟨Z1723,(R Z6196 u75 75),Z1723,Z1723⟩,⟨(R (R Z2690 u20 20) u60 60),Z6975,(R (R Z2690 u20 20) u60 60),(R (R Z2690 u20 20) u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4283,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1062,(R (R Z5492 u48 48) u60 60),Z1062,Z1062⟩,⟨Z1876,Z6452,Z1876,Z1876⟩,⟨(R u121 Z2963 121),(R Z7181 u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4679,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1220 84),(R (R (R Z5752 u60 60) u63 63) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2112 121),(R Z6700 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3413,(R Z7440 u108 108),Z3413,Z3413⟩⟩,⟨⟨Z663,(R Z4868 u12 12),Z663,Z663⟩,⟨(R u84 Z1435 84),Z5984,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2391 126),(R Z6837 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3632,Z7653,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3986 u12 12),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z909,(R (R Z5306 u63 63) u127 127),Z909,Z909⟩,⟨Z1754,Z6260,Z1754,Z1754⟩,⟨Z2770,(R Z7020 u116 116),Z2770,Z2770⟩⟩,⟨⟨Z288,(R (R Z4367 u63 63) u127 127),Z288,Z288⟩,⟨(R (R Z1102 u30 30) u54 54),Z5543,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1923 u103 103),Z6512,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z7259 u75 75),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z480,(R (R Z4724 u56 56) u60 60),Z480,Z480⟩,⟨(R u121 Z1277 121),(R (R Z5800 u48 48) u60 60),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,Z6740,Z2171,Z2171⟩,⟨Z3456,(R Z7527 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z693,(R (R (R Z4897 u12 12) u63 63) u127 127),Z693,Z693⟩,⟨Z1485,Z6026,Z1485,Z1485⟩,⟨(R (R Z2503 u108 108) u128 128),Z6863,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3677,(R Z7714 u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4039 u12 12) u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,(R Z5380 u60 60),Z969,Z969⟩,⟨Z1787,Z6324,Z1787,Z1787⟩,⟨(R (R Z2850 u56 56) u63 63),Z7062,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4506 u60 60),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1125,(R (R (R Z5585 u56 56) u63 63) u127 127),Z1125,Z1125⟩,⟨(R u104 Z1963 104),Z6570,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 Z3209 126),Z7297,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4781 u12 12) u56 56),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1338,(R (R Z5845 u48 48) u60 60),Z1338,Z1338⟩,⟨(R (R Z2237 u75 75) u108 108),Z6772,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z3521,Z7588,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z722 7),Z4975,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1579 u63 63),Z6074,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2576,Z6888,Z2576,Z2576⟩,⟨Z3741,(R Z7765 u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4211,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z5417 u60 60) u63 63) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1822,(R Z6394 u116 116),Z1822,Z1822⟩,⟨(R u57 Z2947 57),(R Z7133 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4584 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),(R Z5700 u60 60),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2072 104),Z6628,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3353,Z7363,Z3353,Z3353⟩⟩,⟨⟨Z621,(R Z4843 u12 12),Z621,Z621⟩,⟨Z1385,(R (R Z5866 u56 56) u60 60),Z1385,Z1385⟩,⟨Z2326,Z6811,Z2326,Z2326⟩,⟨Z3570,(R Z7614 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z814 1),(R Z5052 u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,Z6132,Z1659,Z1659⟩,⟨Z2632,Z6923,Z2632,Z2632⟩,⟨Z3801,(R Z7801 u116 116),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R Z7850 u108 108),(R u1 Z18 1)⟩,⟨(R u84 Z891 84),(R (R Z5276 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1734,(R Z6208 u75 75),Z1734,Z1734⟩,⟨Z2735,(R Z6988 u108 108),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4299,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1072,(R Z5501 u60 60),Z1072,Z1072⟩,⟨Z1888,Z6468,Z1888,Z1888⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7211 u75 75) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z459,(R (R Z4691 u63 63) u127 127),Z459,Z459⟩,⟨(R Z1232 u96 96),(R (R Z5772 u48 48) u60 60),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2121 121),Z6713,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3424,(R Z7457 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4874 u12 12) u60 60),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1447,Z5994,Z1447,Z1447⟩,⟨Z2412,Z6842,Z2412,Z2412⟩,⟨Z3642,(R Z7663 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3995 u12 12),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z928,(R (R Z5310 u56 56) u60 60),Z928,Z928⟩,⟨Z1758,(R Z6280 u108 108),Z1758,Z1758⟩,⟨(R u126 Z2806 126),(R (R Z7032 u108 108) u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z294,Z4386,Z294,Z294⟩,⟨Z1107,(R (R Z5558 u63 63) u127 127),Z1107,Z1107⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z6528 u116 116),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z7265 u75 75),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z484,(R (R (R Z4729 u60 60) u63 63) u127 127),Z484,Z484⟩,⟨Z1288,(R (R Z5810 u63 63) u127 127),Z1288,Z1288⟩,⟨(R Z2186 u108 108),(R Z6753 u75 75),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3471,(R Z7548 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z700,(R (R (R (R Z4902 u12 12) u56 56) u63 63) u127 127),Z700,Z700⟩,⟨Z1497,Z6040,Z1497,Z1497⟩,⟨(R u57 Z2518 57),Z6868,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3712,(R (R Z7728 u108 108) u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4048 u12 12) u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1001 84),(R (R Z5396 u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1791,(R Z6344 u116 116),Z1791,Z1791⟩,⟨Z2864,Z7070,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z325 71),Z4530,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1129,Z5666,Z1129,Z1129⟩,⟨Z1969,Z6592,Z1969,Z1969⟩,⟨Z3319,Z7313,Z3319,Z3319⟩⟩,⟨⟨Z586,(R Z4794 u12 12),Z586,Z586⟩,⟨Z1346,(R (R (R (R Z5851 u48 48) u56 56) u63 63) u127 127),Z1346,Z1346⟩,⟨(R Z2241 u75 75),Z6783,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3530,(R Z7593 u108 108),Z3530,Z3530⟩⟩,⟨⟨(R u32 Z772 32),(R Z5010 u60 60),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z6092,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6892,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3756,(R Z7778 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4236,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1034,(R Z5429 u60 60),Z1034,Z1034⟩,⟨Z1832,Z6408,Z1832,Z1832⟩,⟨(R u121 Z2951 121),(R Z7148 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4602,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1169 71),(R (R (R Z5707 u60 60) u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z2076 104),Z6644,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3372,Z7370,Z3372,Z3372⟩⟩,⟨⟨Z632,(R (R (R Z4848 u12 12) u63 63) u127 127),Z632,Z632⟩,⟨(R Z1391 u75 75),(R (R (R Z5871 u60 60) u63 63) u127 127),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2342,Z6817,Z2342,Z2342⟩,⟨Z3589,(R Z7621 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5056 u60 60) u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1678 1),Z6148,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2655,Z6934,Z2655,Z2655⟩,⟨Z3809,(R Z7817 u116 116),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3939,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z899,Z5286,Z899,Z899⟩,⟨Z1741,(R Z6230 u75 75),Z1741,Z1741⟩,⟨Z2746,(R Z6999 u116 116),Z2746,Z2746⟩⟩,⟨⟨Z267,(R (R Z4311 u63 63) u127 127),Z267,Z267⟩,⟨Z1076,(R (R Z5506 u56 56) u60 60),Z1076,Z1076⟩,⟨Z1902,(R Z6486 u116 116),Z1902,Z1902⟩,⟨(R u57 Z3034 57),(R (R Z7223 u75 75) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z469,(R Z4702 u60 60),Z469,Z469⟩,⟨(R u57 Z1248 57),(R Z5781 u60 60),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),Z6721,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3430,(R Z7472 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z683,(R (R (R Z4882 u12 12) u63 63) u127 127),Z683,Z683⟩,⟨(R (R Z1471 u30 30) u61 61),Z6004,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6848,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3649,Z7672,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4010 u12 12),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z942 u20 20),(R (R Z5326 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1762,Z6292,Z1762,Z1762⟩,⟨(R u126 Z2813 126),(R (R Z7051 u75 75) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z298,(R Z4416 u60 60),Z298,Z298⟩,⟨Z1113,(R (R (R Z5571 u48 48) u63 63) u127 127),Z1113,Z1113⟩,⟨(R u104 Z1952 104),Z6538,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u126 Z3197 126),(R Z7275 u75 75),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z488,(R Z4739 u12 12),Z488,Z488⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5831 u63 63) u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2194,(R Z6758 u75 75),Z2194,Z2194⟩,⟨Z3498,(R (R Z7562 u108 108) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z704,(R (R Z4936 u63 63) u127 127),Z704,Z704⟩,⟨(R u126 Z1535 126),Z6052,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2542 121),(R (R Z6879 u108 108) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3725,Z7741,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4102,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1008 84),(R (R (R Z5402 u48 48) u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1813 u103 103),Z6356,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2875 u103 103) u127 127),(R Z7078 u108 108),(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4543 u56 56),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),Z5672,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z6602,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3323,Z7325,Z3323,Z3323⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R (R (R Z4812 u12 12) u63 63) u127 127),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1355,(R Z5855 u60 60),Z1355,Z1355⟩,⟨(R (R (R Z2267 u12 12) u48 48) u60 60),Z6796,(R (R (R Z2267 u12 12) u48 48) u60 60),(R (R (R Z2267 u12 12) u48 48) u60 60)⟩,⟨Z3545,Z7598,Z3545,Z3545⟩⟩,⟨⟨Z799,(R Z5027 u60 60),Z799,Z799⟩,⟨(R u32 Z1612 32),(R Z6104 u75 75),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2608 u116 116),(R Z6897 u108 108),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3778,(R Z7783 u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4246 u60 60),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1046,(R (R Z5463 u63 63) u127 127),Z1046,Z1046⟩,⟨(R u104 Z1845 104),Z6418,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2955 121),Z7155,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z387,(R (R Z4619 u63 63) u127 127),Z387,Z387⟩,⟨(R u71 Z1175 71),(R (R Z5731 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 (R Z2080 u103 103) 104),(R Z6658 u108 108),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨Z3378,(R Z7384 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4857 u12 12) u60 60),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u32 Z1395 32),Z5960,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2347,Z6822,Z2347,Z2347⟩,⟨Z3596,(R Z7630 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z851 65),Z5218,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),(R Z6164 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2659,(R Z6942 u108 108),Z2659,Z2659⟩,⟨Z3824,Z7822,Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3837,Z7831,(R u1 Z7 1)⟩,⟨Z864,Z5253,Z864,Z864⟩,⟨(R u65 Z1704 65),(R Z6184 u75 75),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2664 u116 116),Z6964,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4267,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,Z5484,Z1054,Z1054⟩,⟨Z1871,Z6440,Z1871,Z1871⟩,⟨(R u121 Z2960 121),(R (R Z7168 u108 108) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4666 u48 48) u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1209 84),(R Z5745 u60 60),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2095 57),(R Z6692 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3388,(R Z7419 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z653,(R (R Z4865 u12 12) u56 56),Z653,Z653⟩,⟨(R u84 Z1429 84),Z5976,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2386 126),Z6832,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3614,Z7643,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3982 u12 12),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z905 84),(R Z5301 u60 60),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1750,Z6248,Z1750,Z1750⟩,⟨Z2766,Z7009,Z2766,Z2766⟩⟩,⟨⟨Z272,Z4352,Z272,Z272⟩,⟨(R (R Z1098 u30 30) u54 54),Z5534,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1920 u103 103),Z6502,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u121 Z3059 121),(R Z7251 u75 75),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z477,(R Z4711 u56 56),Z477,Z477⟩,⟨(R u121 Z1271 121),(R (R (R Z5788 u60 60) u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6729 u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3451,Z7505,Z3451,Z3451⟩⟩,⟨⟨Z690,(R (R (R Z4893 u12 12) u63 63) u127 127),Z690,Z690⟩,⟨Z1479,Z6020,Z1479,Z1479⟩,⟨(R u104 Z2482 104),Z6856,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3671,(R Z7693 u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4027 u12 12),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z950 84),(R (R Z5362 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1770,Z6312,Z1770,Z1770⟩,⟨Z2825,Z7059,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z314 7),(R Z4486 u48 48),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1121,(R (R Z5580 u63 63) u127 127),Z1121,Z1121⟩,⟨Z1959,Z6560,Z1959,Z1959⟩,⟨(R u126 Z3206 126),(R (R (R Z7288 u75 75) u108 108) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4772 u12 12),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1331,(R (R (R Z5837 u60 60) u63 63) u127 127),Z1331,Z1331⟩,⟨Z2226,Z6768,Z2226,Z2226⟩,⟨Z3506,Z7577,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4965 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1547 u96 96),Z6064,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u121 Z2551 121),Z6885,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3737,(R Z7755 u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4194,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5414 u63 63) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1818,Z6370,Z1818,Z1818⟩,⟨(R u104 Z2920 104),(R Z7103 u108 108),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4562 u48 48),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5692 u48 48) u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2068 104),Z6620,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3339,Z7355,Z3339,Z3339⟩⟩,⟨⟨Z609,(R Z4840 u12 12),Z609,Z609⟩,⟨Z1369,(R (R (R Z5862 u60 60) u63 63) u127 127),Z1369,Z1369⟩,⟨(R (R Z2319 u46 46) u61 61),Z6807,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3566,Z7604,Z3566,Z3566⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z5045 u60 60),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u64 (R u32 Z1625 32) 64),Z6124,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2619,(R (R Z6913 u75 75) u108 108),Z2619,Z2619⟩,⟨Z3793,Z7795,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R Z7839 u108 108),(R u1 Z15 1)⟩,⟨Z884,(R (R Z5267 u63 63) u127 127),Z884,Z884⟩,⟨Z1724,(R Z6200 u75 75),Z1724,Z1724⟩,⟨(R (R (R Z2691 u20 20) u56 56) u60 60),Z6976,(R (R (R Z2691 u20 20) u56 56) u60 60),(R (R (R Z2691 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4284,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1064,(R (R (R Z5493 u48 48) u63 63) u127 127),Z1064,Z1064⟩,⟨Z1879,Z6456,Z1879,Z1879⟩,⟨(R u121 Z2964 121),(R (R Z7184 u75 75) u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4683 u56 56),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u84 Z1221 84),(R Z5759 u60 60),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2115 121),(R Z6704 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3415,Z7446,Z3415,Z3415⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4869 u12 12) u48 48),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1436,Z5988,Z1436,Z1436⟩,⟨(R u126 Z2393 126),Z6839,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3633,Z7654,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3988 u12 12),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z910,(R Z5307 u56 56),Z910,Z910⟩,⟨Z1755,Z6264,Z1755,Z1755⟩,⟨Z2771,(R Z7023 u108 108),Z2771,Z2771⟩⟩,⟨⟨Z291,(R (R Z4368 u63 63) u127 127),Z291,Z291⟩,⟨Z1103,Z5545,Z1103,Z1103⟩,⟨Z1924,(R Z6518 u108 108),Z1924,Z1924⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z7261 u75 75) u108 108),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z481,(R (R (R Z4726 u56 56) u63 63) u127 127),Z481,Z481⟩,⟨(R u121 Z1279 121),(R (R (R Z5801 u48 48) u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2180,Z6741,Z2180,Z2180⟩,⟨Z3458,(R Z7535 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z695,(R (R Z4899 u12 12) u60 60),Z695,Z695⟩,⟨Z1487,Z6028,Z1487,Z1487⟩,⟨Z2507,(R Z6865 u108 108),Z2507,Z2507⟩,⟨Z3679,(R Z7716 u116 116),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4042 u12 12) u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z997 84),(R (R Z5381 u63 63) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1788,Z6328,Z1788,Z1788⟩,⟨Z2852,(R Z7064 u108 108),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z318 71),(R Z4508 u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1126,(R (R (R Z5586 u60 60) u63 63) u127 127),Z1126,Z1126⟩,⟨(R u104 Z1965 104),Z6572,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7298,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z519,(R (R Z4782 u12 12) u60 60),Z519,Z519⟩,⟨Z1339,(R (R (R Z5846 u48 48) u63 63) u127 127),Z1339,Z1339⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z6775 u108 108),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3522,Z7589,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z723 7),(R Z4976 u56 56),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1590,Z6076,Z1590,Z1590⟩,⟨(R (R Z2581 u54 54) u58 58),Z6889,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3752,Z7769,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4218,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,Z5423,Z1023,Z1023⟩,⟨Z1826,(R Z6396 u116 116),Z1826,Z1826⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7137,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4587 u63 63) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1163 71),(R Z5703 u60 60),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z2073 104),Z6632,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3355,(R Z7366 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z623,(R Z4844 u12 12),Z623,Z623⟩,⟨(R Z1388 u75 75),(R (R (R Z5867 u56 56) u63 63) u127 127),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2330,Z6812,Z2330,Z2330⟩,⟨Z3574,Z7615,Z3574,Z3574⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5053 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),Z6136,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,Z6925,Z2634,Z2634⟩,⟨Z3805,(R Z7806 u116 116),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R (R Z7851 u108 108) u116 116),(R u65 Z19 65)⟩,⟨(R u84 Z892 84),Z5280,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1735,(R Z6212 u75 75),Z1735,Z1735⟩,⟨(R (R Z2740 u54 54) u61 61),Z6992,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z247,(R Z4303 u56 56),Z247,Z247⟩,⟨Z1073,(R (R Z5502 u63 63) u127 127),Z1073,Z1073⟩,⟨Z1893,Z6472,Z1893,Z1893⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7217 u75 75),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z461 u12 12),Z4696,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1235,(R (R (R Z5773 u48 48) u63 63) u127 127),Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z6715,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3425,(R Z7459 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z679,(R (R (R Z4875 u12 12) u63 63) u127 127),Z679,Z679⟩,⟨Z1461,Z5996,Z1461,Z1461⟩,⟨(R Z2423 u48 48),(R Z6844 u108 108),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3644,(R Z7665 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,(R Z3996 u12 12),Z35,Z35⟩,⟨(R Z938 u20 20),(R (R (R Z5311 u56 56) u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1759,Z6284,Z1759,Z1759⟩,⟨(R u126 Z2807 126),(R Z7033 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z295,Z4392,Z295,Z295⟩,⟨Z1108,Z5562,Z1108,Z1108⟩,⟨(R (R Z1949 u46 46) u54 54),Z6532,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7268 u75 75) u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z485,(R (R (R Z4730 u60 60) u63 63) u127 127),Z485,Z485⟩,⟨Z1290,(R (R (R Z5815 u56 56) u63 63) u127 127),Z1290,Z1290⟩,⟨Z2187,(R Z6754 u75 75),Z2187,Z2187⟩,⟨Z3472,(R Z7550 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z701,(R (R (R (R Z4903 u12 12) u60 60) u63 63) u127 127),Z701,Z701⟩,⟨Z1498,Z6044,Z1498,Z1498⟩,⟨(R u121 Z2535 121),(R Z6870 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3713,Z7734,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4082,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1002 84),(R Z5397 u48 48),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1793,Z6348,Z1793,Z1793⟩,⟨(R (R Z2872 u103 103) u127 127),Z7072,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4531,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),Z5668,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1975,(R Z6594 u116 116),Z1975,Z1975⟩,⟨Z3320,(R Z7316 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z589,(R (R Z4797 u12 12) u60 60),Z589,Z589⟩,⟨Z1347,(R (R (R (R Z5852 u48 48) u60 60) u63 63) u127 127),Z1347,Z1347⟩,⟨Z2244,Z6786,Z2244,Z2244⟩,⟨Z3531,Z7594,Z3531,Z3531⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R Z5011 u63 63) u127 127),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z6094 u116 116),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2596,Z6893,Z2596,Z2596⟩,⟨Z3757,Z7779,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4239,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1038,(R (R Z5430 u63 63) u127 127),Z1038,Z1038⟩,⟨Z1833,Z6410,Z1833,Z1833⟩,⟨(R u121 Z2952 121),Z7149,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4603,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),(R Z5715 u60 60),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 (R Z2077 u103 103) 104),(R Z6646 u116 116),(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨Z3373,Z7377,Z3373,Z3373⟩⟩,⟨⟨Z635,(R Z4850 u12 12),Z635,Z635⟩,⟨(R Z1392 u75 75),(R (R (R (R Z5872 u56 56) u60 60) u63 63) u127 127),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2344,Z6818,Z2344,Z2344⟩,⟨Z3593,Z7622,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z845 65),Z5193,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),(R Z6154 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2656,Z6936,Z2656,Z2656⟩,⟨Z3818,(R Z7819 u108 108),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3958,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z901 84),(R Z5290 u60 60),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1743,(R Z6232 u75 75),Z1743,Z1743⟩,⟨Z2748,Z7001,Z2748,Z2748⟩⟩,⟨⟨Z268,(R (R Z4312 u63 63) u127 127),Z268,Z268⟩,⟨Z1077,(R (R (R Z5507 u56 56) u63 63) u127 127),Z1077,Z1077⟩,⟨Z1903,(R Z6488 u116 116),Z1903,Z1903⟩,⟨(R u121 Z3046 121),(R Z7229 u75 75),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z470,(R Z4704 u60 60),Z470,Z470⟩,⟨(R u57 Z1254 57),(R Z5784 u60 60),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2136,Z6722,Z2136,Z2136⟩,⟨Z3441,(R Z7475 u108 108),Z3441,Z3441⟩⟩,⟨⟨Z684,(R (R (R Z4887 u12 12) u48 48) u60 60),Z684,Z684⟩,⟨(R (R Z1472 u30 30) u61 61),Z6008,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6849,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3651,(R Z7674 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4012 u12 12),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,(R Z5333 u48 48),Z943,Z943⟩,⟨Z1763,Z6296,Z1763,Z1763⟩,⟨(R u126 Z2815 126),Z7055,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4418 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,(R Z5575 u60 60),Z1114,Z1114⟩,⟨(R u104 Z1953 104),Z6542,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 Z3198 126),(R (R Z7276 u75 75) u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z489,(R Z4742 u12 12),Z489,Z489⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5833 u60 60),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2196,(R (R Z6760 u75 75) u108 108),Z2196,Z2196⟩,⟨Z3500,Z7568,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z707 7),(R Z4950 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1536 126),Z6054,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2544 121),(R Z6880 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3727,(R Z7744 u108 108),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4108,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1010 84),(R (R Z5407 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1814 u103 103),Z6358,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2876 u103 103) u127 127),Z7088,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4548 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R Z5678 u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z6604,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3324,(R Z7328 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R (R Z4824 u12 12) u60 60),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1358,(R Z5858 u60 60),Z1358,Z1358⟩,⟨Z2295,Z6799,Z2295,Z2295⟩,⟨Z3546,Z7599,Z3546,Z3546⟩⟩,⟨⟨Z802,(R (R Z5028 u63 63) u127 127),Z802,Z802⟩,⟨(R u32 Z1614 32),Z6108,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2610 u116 116),Z6898,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3780,(R Z7785 u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4248 u60 60),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1047,(R Z5471 u60 60),Z1047,Z1047⟩,⟨Z1848,Z6420,Z1848,Z1848⟩,⟨(R u121 Z2956 121),(R Z7156 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4636,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1177,(R (R Z5736 u48 48) u60 60),Z1177,Z1177⟩,⟨(R u104 (R Z2081 u103 103) 104),(R Z6660 u108 108),(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨Z3382,(R Z7392 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R Z649 u79 79),(R (R (R Z4858 u12 12) u63 63) u127 127),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u84 Z1422 84),(R Z5962 u75 75),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2377 126),(R Z6825 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3609,Z7631,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5221 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1698 65),Z6168,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2660 u116 116),Z6952,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3825,(R Z7827 u108 108),Z3825,Z3825⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37141 ok37141)
