import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s17053 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1008905279020646452) (lf 286725) (lf 286725)) (node (lf 11732696719620923932718) (lf 137997836304392) (lf 11732696719620923932718) (lf 11732696719620923932718)) (lf 1957999) (lf 1080947480969297944)) (node (node (lf 117108257235091) (lf 8855464076158700388406) (lf 117108257235091) (lf 117108257235091)) (node (lf 119860459299010) (lf 1130512369530224682) (lf 119860459299010) (lf 119860459299010)) (lf 17114783975) (lf 918833285130780700)) (node (node (lf 10847144907794593103878) (lf 8043699256020504772672) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9003002017000365523092) (lf 7674737322161552801800) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244337) (lf 981901273039798300)) (node (node (lf 16174686381) (lf 1026943867054456904) (lf 16174686381) (lf 16174686381)) (node (lf 6913040483) (lf 882798990016888874) (lf 6913040483) (lf 6913040483)) (lf 3506553) (lf 1053936877918814252))) (node (node (node (lf 2483134469) (lf 1026920777309962294) (lf 2483134469) (lf 2483134469)) (node (lf 8338874188302428700867) (lf 137998105034764) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1974385) (lf 1035911484024619032)) (node (node (lf 48929945346069) (lf 1035933474257109050) (lf 48929945346069) (lf 48929945346069)) (node (lf 114912724033677) (lf 138002265882686) (lf 114912724033677) (lf 114912724033677)) (lf 2089087) (lf 1026920777309929500)) (node (node (lf 1351817) (lf 1116998268757917760) (lf 1351817) (lf 1351817)) (node (lf 66526426882121) (lf 909828289194442764) (lf 66526426882121) (lf 66526426882121)) (lf 3391821) (lf 1035951066443415580)) (node (node (lf 1098979476296319140) (lf 9150539935839179931724) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15369789637) (lf 1071965575314260038) (lf 15369789637) (lf 15369789637)) (lf 954863182198259723) (lf 7822239241346715402292))) (node (node (node (lf 40133852274697) (lf 918834384642572342) (lf 40133852274697) (lf 40133852274697)) (node (lf 954875284410613892) (lf 16845094934) (lf 954875284410613892) (lf 954875284410613892)) (lf 1666396739890462770) (lf 1080947480969527320)) (node (node (lf 15101075609) (lf 981896874993221690) (lf 15101075609) (lf 15101075609)) (node (lf 62127843418185) (lf 138004682096734) (lf 62127843418185) (lf 62127843418185)) (lf 3383707) (lf 131948912001052)) (node (node (lf 26941055131685) (lf 9372062987713613070400) (lf 26941055131685) (lf 26941055131685)) (node (lf 136354006204568) (lf 91263626166294) (lf 136354006204568) (lf 136354006204568)) (lf 3440993) (lf 7822230229749414133804)) (node (node (lf 135252212596902) (lf 9371981933915436531796) (lf 135252212596902) (lf 135252212596902)) (node (lf 15503777959) (lf 1071975465952673854) (lf 15503777959) (lf 15503777959)) (lf 1116976278524887064) (lf 1116991671687921716))) (node (node (node (lf 9961593105863934033926) (lf 9150539923744552026166) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 48933703852103) (lf 1130500274499485732) (lf 48933703852103) (lf 48933703852103)) (lf 2007253) (lf 94561892663324)) (node (node (lf 10773132750418740527108) (lf 1053968763756265530) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14295916691) (lf 7305658325498614562824) (lf 14295916691) (lf 14295916691)) (lf 3195163) (lf 5771952156)) (node (node (lf 3288719403) (lf 1117009263874179144) (lf 3288719403) (lf 3288719403)) (node (lf 53332690034775) (lf 7969759141945038684196) (lf 53332690034775) (lf 53332690034775)) (lf 3375473) (lf 981879282807029804)) (node (node (lf 532539) (lf 1117021358502264918) (lf 532539) (lf 532539)) (lf 131407411765419) (lf 8855247886883911794712) (lf 1035926877187407924)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855419039062914973748) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953526449) (lf 138001058430984) (lf 12953526449) (lf 12953526449)) (lf 69826438324327) (lf 864774697110732824)) (node (node (lf 117110136316053) (lf 9371981917422762115126) (lf 117110136316053) (lf 117110136316053)) (node (lf 1679437) (lf 1130534359763107882) (lf 1679437) (lf 1679437)) (lf 2039929) (lf 1008905279020367900)) (node (node (lf 126456052375714) (lf 954868679890862144) (lf 126456052375714) (lf 126456052375714)) (node (lf 52232641372183) (lf 8781587002582412951560) (lf 52232641372183) (lf 52232641372183)) (lf 3522871) (lf 1053958868151468060)) (node (node (lf 1466419) (lf 1035953265466703944) (lf 1466419) (lf 1466419)) (node (lf 7181459523) (lf 107764488110142) (lf 7181459523) (lf 7181459523)) (lf 3416479) (lf 8265096202707324796972))) (node (node (node (lf 11074084997) (lf 1116992771199549494) (lf 11074084997) (lf 11074084997)) (node (lf 55530505183301) (lf 137998641578004) (lf 55530505183301) (lf 55530505183301)) (lf 16175194289) (lf 1143997876692123672)) (node (node (lf 1261056275853262856) (lf 1144019866924613690) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 8117504253868195217548) (lf 138004682096702) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1720444884563509310) (lf 1116992771199516700)) (node (node (lf 828759099600830600) (lf 8486529200181396406336) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 66526963769429) (lf 882782497342472204) (lf 66526963769429) (lf 66526963769429)) (lf 3424597) (lf 1144037459110920220)) (node (node (lf 1098979476296204436) (lf 9150611993433217990732) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9003074083391570215076) (lf 1071971072872398928) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 810731499300290584) (lf 8633895980591412068404))) (node (node (node (lf 106507) (lf 1035927976699035702) (lf 106507) (lf 106507)) (node (lf 1630279) (lf 138000118136858) (lf 1630279) (lf 1630279)) (lf 2023651) (lf 8855446045267516456984)) (node (node (lf 2885984291) (lf 1053958868151468090) (lf 2885984291) (lf 2885984291)) (node (lf 131956429430988) (lf 828743704423596040) (lf 131956429430988) (lf 131956429430988)) (lf 3293449) (lf 918839882200645660)) (node (node (lf 24741897609229) (lf 1026932871938015304) (lf 24741897609229) (lf 24741897609229)) (node (lf 1558297154224275530) (lf 93462649454614) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391845) (lf 819749694074175532)) (node (node (lf 136901614297241) (lf 9372026969911710318676) (lf 136901614297241) (lf 136901614297241)) (node (lf 1974503) (lf 8781623064364780814404) (lf 1974503) (lf 1974503)) (lf 7822194189957278826520) (lf 7822284277342989189172))) (node (node (node (lf 5435957257) (lf 1035927976699150390) (lf 5435957257) (lf 5435957257)) (node (lf 44535120437257) (lf 1130534359360454692) (lf 44535120437257) (lf 44535120437257)) (lf 8121147495) (lf 954857684640038940)) (node (node (lf 99517413499043) (lf 1144042956669141050) (lf 99517413499043) (lf 99517413499043)) (node (lf 1531272257522516036) (lf 882806691161735176) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3227941) (lf 126450682888220)) (node (node (lf 3154468903) (lf 125351037157448) (lf 3154468903) (lf 3154468903)) (node (lf 69825364451415) (lf 882795691482005540) (lf 69825364451415) (lf 69825364451415)) (lf 3482023) (lf 1080958476085575724)) (node (node (lf 532533) (lf 9372063002007264231514) (lf 532533) (lf 532533)) (lf 9224444022773874507946) (lf 8412535036313332006936) (lf 8043699249423435006004)))) (node (node (node (node (lf 1335443) (lf 9371954894725486215220) (lf 1335443) (lf 1335443)) (node (lf 5033746499) (lf 137997836861448) (lf 5033746499) (lf 5033746499)) (lf 140203907735787) (lf 8633941001194523066392)) (node (node (lf 954862087049461892) (lf 9372062982216054931510) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 44535388872717) (lf 1130514568956166192) (lf 44535388872717) (lf 44535388872717)) (lf 25233924184) (lf 1080962874132037660)) (node (node (lf 12416589991) (lf 8855392024062220468288) (lf 12416589991) (lf 12416589991)) (node (lf 1777753) (lf 101164465176588) (lf 1777753) (lf 1777753)) (lf 3178821) (lf 126450683002908)) (node (node (lf 12148170915) (lf 1053968763756265544) (lf 12148170915) (lf 12148170915)) (node (lf 15772475619) (lf 130854232637502) (lf 15772475619) (lf 15772475619)) (lf 3441023) (lf 1080958476085805100))) (node (node (node (lf 13221601413) (lf 7822284278442500816950) (lf 13221601413) (lf 13221601413)) (node (lf 117111747289283) (lf 138000118136854) (lf 117111747289283) (lf 117111747289283)) (lf 132507057660081) (lf 954846689658306584)) (node (node (lf 50031738724379) (lf 119852807815226) (lf 50031738724379) (lf 50031738724379)) (node (lf 5302214727) (lf 1130517869235929162) (lf 5302214727) (lf 5302214727)) (lf 3187075) (lf 112155286781980)) (node (node (lf 90068884478223274941366282) (lf 8634112159970596012096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 66526963769417) (lf 7969786154746709934100) (lf 66526963769417) (lf 66526963769417)) (lf 3359063) (lf 1117019159478976540)) (node (node (lf 11437512784544503578662) (lf 1080980466318360660) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 13208400242012121219110) (lf 936856480001851454) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 83567715778584) (lf 918833285130829876))) (node (node (node (lf 1155085) (lf 7822338321638029361206) (lf 1155085) (lf 1155085)) (node (lf 1630402) (lf 138001997414426) (lf 1630402) (lf 1630402)) (lf 2056403) (lf 8855464059666025971736)) (node (node (lf 11476967587) (lf 128649974693946) (lf 11476967587) (lf 11476967587)) (node (lf 1728595) (lf 882780298318888968) (lf 1728595) (lf 1728595)) (lf 3211535) (lf 1026926274868150300)) (node (node (lf 97318390292645) (lf 1144026463994478664) (lf 97318390292645) (lf 97318390292645)) (node (lf 137453719216338) (lf 130854232637462) (lf 137453719216338) (lf 137453719216338)) (lf 3408231) (lf 819749695953223724)) (node (node (lf 12416622745) (lf 1026943867054456918) (lf 12416622745) (lf 12416622745)) (node (lf 2040049) (lf 8781623070961850581072) (lf 2040049) (lf 2040049)) (lf 9150359763266782461976) (lf 8633941016587685855284))) (node (node (node (lf 12013707411) (lf 1144014369366655030) (lf 12013707411) (lf 12013707411)) (node (lf 12101460473106039078920) (lf 137999849865254) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 8523800663) (lf 1035922479140667420)) (node (node (lf 15369412773) (lf 954868679756546112) (lf 15369412773) (lf 15369412773)) (node (lf 119311307530389) (lf 1071957875511640072) (lf 119311307530389) (lf 119311307530389)) (lf 3227943) (lf 139646433034268)) (node (node (lf 7449600047) (lf 136347495612488) (lf 7449600047) (lf 7449600047)) (node (lf 193520556818520) (lf 7305793449980110340134) (lf 193520556818520) (lf 193520556818520)) (lf 3473779) (lf 8633941012189639344172)) (node (node (lf 434205) (lf 9372026978707803340900) (lf 434205) (lf 434205)) (lf 15906726061) (lf 9371765728147973521432) (lf 954862082821095476)))) (node (node (node (node (lf 872488965) (lf 954863182198292534) (lf 872488965) (lf 872488965)) (node (lf 15235326147) (lf 1130493675819008012) (lf 15235326147) (lf 15235326147)) (lf 131957436268774) (lf 954846689523990552)) (node (node (lf 10256632912558071889926) (lf 105558888153146) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 114912724082829) (lf 138003206307928) (lf 114912724082829) (lf 114912724082829)) (lf 2056411) (lf 864791188308672540)) (node (node (lf 1515687) (lf 1026926274868330560) (lf 1515687) (lf 1515687)) (node (lf 48934106603545) (lf 7969759128750899150860) (lf 48934106603545) (lf 48934106603545)) (lf 3293511) (lf 1008926169741606940)) (node (node (lf 1482805) (lf 1080992560946430024) (lf 1482805) (lf 1482805)) (node (lf 1876069) (lf 972885284000301124) (lf 1876069) (lf 1876069)) (lf 123151744991239) (lf 9371999926323713490988))) (node (node (node (lf 73735) (lf 8486367065097252634678) (lf 73735) (lf 73735)) (node (lf 117111747289221) (lf 138001863180310) (lf 117111747289221) (lf 117111747289221)) (lf 974931) (lf 8855392002071987912728)) (node (node (lf 1946378253) (lf 128649974579258) (lf 1946378253) (lf 1946378253)) (node (lf 7449731143) (lf 138002668699728) (lf 7449731143) (lf 7449731143)) (lf 3449251) (lf 123151745237020)) (node (node (lf 15704883371) (lf 9150639008433912496192) (lf 15704883371) (lf 15704883371)) (node (lf 136904298930389) (lf 765702099425329174) (lf 136904298930389) (lf 136904298930389)) (lf 3473755) (lf 810742494819418156)) (node (node (lf 1107986675685277862) (lf 8634103163766457532500) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16577847527) (lf 972886377069330494) (lf 16577847527) (lf 16577847527)) (lf 1026904284635299864) (lf 1008905279020417076))) (node (node (node (lf 13691363460) (lf 8412670160794827784246) (lf 13691363460) (lf 13691363460)) (node (lf 15436669122) (lf 16845094938) (lf 15436669122) (lf 15436669122)) (lf 1728691) (lf 9150666008041444212760)) (node (node (lf 8338730055520019054755) (lf 1144034160575987770) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5839151171) (lf 6272631650169745866760) (lf 5839151171) (lf 5839151171)) (lf 3227927) (lf 1116998268757737500)) (node (node (lf 792728653582860428) (lf 1026937269984591944) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101305045) (lf 936856480001851414) (lf 15101305045) (lf 15101305045)) (lf 3391851) (lf 864785690750566444)) (node (node (lf 136902151184537) (lf 1117018059967332438) (lf 136902151184537) (lf 136902151184537)) (lf 1630363545429098570) (lf 7822230218754297856024) (lf 98961818452020))) (node (node (node (lf 46731190542357) (lf 8634085132875273601078) (lf 46731190542357) (lf 46731190542357)) (node (lf 120410282221763) (lf 1130534359494672422) (lf 120410282221763) (lf 120410282221763)) (lf 7986667575) (lf 819754091852234780)) (node (node (lf 1368103) (lf 1035933474257174592) (lf 1368103) (lf 1368103)) (node (lf 121510330671253) (lf 972852292208803848) (lf 121510330671253) (lf 121510330671253)) (lf 3244331) (lf 1026932871938015260)) (node (node (lf 11216124826914795126800) (lf 1035947767908483144) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101305041) (lf 891813892698193962) (lf 15101305041) (lf 15101305041)) (lf 3408249) (lf 954857684640268332)) (node (node (lf 69823350956087) (lf 9150666053121420951658) (lf 69823350956087) (lf 69823350956087)) (lf 15906676941) (lf 83568655548440) (lf 8486457135990288580660))))) (node (node (node (node (node (lf 548869) (lf 1026919677798563892) (lf 548869) (lf 548869)) (node (lf 11732696719620923899950) (lf 1130493675550572552) (lf 11732696719620923899950) (lf 11732696719620923899950)) (lf 62129856929895) (lf 1143997876692008984)) (node (node (lf 117110136283283) (lf 9150611981338590085174) (lf 117110136283283) (lf 117110136283283)) (node (lf 128657491853515) (lf 1130514568553513002) (lf 128657491853515) (lf 128657491853515)) (lf 17114783927) (lf 954862082686615580)) (node (node (lf 10847144912192639614982) (lf 8412634137495366893632) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9003002018649834291348) (lf 7969885227341442498568) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3309873) (lf 1008922871206674460)) (node (node (lf 132504104607917) (lf 1080987063388209224) (lf 132504104607917) (lf 132504104607917)) (node (lf 7181475939) (lf 972870983906476074) (lf 7181475939) (lf 7181475939)) (lf 3539321) (lf 1080958476085690412))) (node (node (node (lf 4630814725) (lf 1035927976698921014) (lf 4630814725) (lf 4630814725)) (node (lf 1613893) (lf 1130512367516958732) (lf 1613893) (lf 1613893)) (lf 202317723713616) (lf 1053925882802536472)) (node (node (lf 48929945346057) (lf 1053947873035026490) (lf 48929945346057) (lf 48929945346057)) (node (lf 121510062301325) (lf 138002668585022) (lf 121510062301325) (lf 121510062301325)) (lf 69826438225983) (lf 1035927976698888220)) (node (node (lf 1515697) (lf 8412697187890150195264) (lf 1515697) (lf 1515697)) (node (lf 48934106505241) (lf 936849886958714892) (lf 48934106505241) (lf 48934106505241)) (lf 3490125) (lf 1053965465221333020)) (node (node (lf 1098979476296319124) (lf 1117004865827684428) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15906676933) (lf 936859785516154954) (lf 15906676933) (lf 15906676933)) (lf 1144014369366392843) (lf 819754093999734836))) (node (node (node (lf 9739988966106397196292) (lf 954863182198407222) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1026932878448541828) (lf 138004682096662) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2007251) (lf 1116976278525362200)) (node (node (lf 15033958552) (lf 1117004865827602490) (lf 15033958552) (lf 15033958552)) (node (lf 62128917192781) (lf 6051162634893771505672) (lf 62128917192781) (lf 62128917192781)) (lf 3178761) (lf 136347495383068)) (node (node (lf 3288703019) (lf 954875276826345544) (lf 3288703019) (lf 3288703019)) (node (lf 136354476007576) (lf 972868784883023894) (lf 136354476007576) (lf 136354476007576)) (lf 3490145) (lf 8264952087519248678956)) (node (node (lf 106115288719541) (lf 9150639019429028773972) (lf 106115288719541) (lf 106115288719541)) (node (lf 131407143297191) (lf 7674737355146901635140) (lf 131407143297191) (lf 131407143297191)) (lf 6641602569237720039448) (lf 1144013269854797876))) (node (node (node (lf 1140957193) (lf 9371900852629469298742) (lf 1140957193) (lf 1140957193)) (node (lf 44535120453641) (lf 138001058660388) (lf 44535120453641) (lf 44535120453641)) (lf 2007221) (lf 864785690750451740)) (node (node (lf 10773348927599370608674) (lf 1080990361923141690) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14698569923) (lf 7674593206973476683784) (lf 14698569923) (lf 14698569923)) (lf 3293467) (lf 119852807815196)) (node (node (lf 3288719399) (lf 1144030862041055304) (lf 3288719399) (lf 3288719399)) (node (lf 69825498701915) (lf 7969786163542802956324) (lf 69825498701915) (lf 69825498701915)) (lf 3408241) (lf 1026915279751823404)) (node (node (lf 483381) (lf 1117024657037197398) (lf 483381) (lf 483381)) (lf 9224444023324234498250) (lf 819738698957897752) (lf 1080962874132201524)))) (node (node (node (node (lf 1204357) (lf 8412724202890844700724) (lf 1204357) (lf 1204357)) (node (lf 12953518256) (lf 137997836599304) (lf 12953518256) (lf 12953518256)) (lf 61030076833839) (lf 8043645190834743672856)) (node (node (lf 117110136283269) (lf 9371999931821271629878) (lf 117110136283269) (lf 117110136283269)) (node (lf 44535388921925) (lf 138001058758704) (lf 44535388921925) (lf 44535388921925)) (lf 206716307161176) (lf 1026919677798285340)) (node (node (lf 11879637157) (lf 8412670166292385923136) (lf 11879637157) (lf 11879637157)) (node (lf 103367511432038939215151126) (lf 738667307118805004) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244351) (lf 1080980466318344220)) (node (node (lf 3691421747) (lf 1053967664244621384) (lf 3691421747) (lf 3691421747)) (node (lf 15772459235) (lf 108863999754302) (lf 15772459235) (lf 15772459235)) (lf 3359103) (lf 8486457131592242069548))) (node (node (node (lf 13221568645) (lf 1144014369366425654) (lf 13221568645) (lf 13221568645)) (node (lf 55531042054213) (lf 1130496974890811412) (lf 55531042054213) (lf 55531042054213)) (lf 132507191877809) (lf 8265060162915189489688)) (node (node (lf 10268876937) (lf 112155286896698) (lf 10268876937) (lf 10268876937)) (node (lf 8707800064226900869260) (lf 1130517868967493702) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 140204511772910) (lf 1144014369366392860)) (node (node (lf 1400875) (lf 8634103152771341254720) (lf 1400875) (lf 1400875)) (node (lf 66526426865737) (lf 101165002047508) (lf 66526426865737) (lf 66526426865737)) (lf 3473749) (lf 1053967664244621340)) (node (node (lf 1499191) (lf 9150666036628746534988) (lf 1499191) (lf 1499191)) (node (lf 1892455) (lf 1071975470918910040) (lf 1892455) (lf 1892455)) (lf 819738698689249304) (lf 8855256909476329340980))) (node (node (node (lf 221195) (lf 1080963973643829302) (lf 221195) (lf 221195)) (node (lf 56630687899719) (lf 138000520839194) (lf 56630687899719) (lf 56630687899719)) (lf 2023635) (lf 9150593950447406153752)) (node (node (lf 2886000675) (lf 1144030862041055290) (lf 2886000675) (lf 2886000675)) (node (lf 15034097868) (lf 7969660047360073564168) (lf 15034097868) (lf 15034097868)) (lf 3195149) (lf 954868679756480540)) (node (node (lf 3288703013) (lf 1035940071326974024) (lf 3288703013) (lf 3288703013)) (node (lf 1558297154224275482) (lf 972874282441244694) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3424613) (lf 7084369473998944649260)) (node (node (lf 12953526453) (lf 1053962166686400598) (lf 12953526453) (lf 12953526453)) (node (lf 2040039) (lf 7969930297422576746566) (lf 2040039) (lf 2040039)) (lf 774702704563159064) (lf 864790090273521716))) (node (node (node (lf 5436219409) (lf 1053942375477067830) (lf 5436219409) (lf 5436219409)) (node (lf 48933166948361) (lf 1130496976098770982) (lf 48933166948361) (lf 48933166948361)) (lf 8121147479) (lf 94563771711516)) (node (node (lf 12148121765) (lf 1117024657037197370) (lf 12148121765) (lf 12148121765)) (node (lf 1531272257522515988) (lf 891813890416492552) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3309861) (lf 128649974579228)) (node (node (lf 4228243499) (lf 126450683002952) (lf 4228243499) (lf 4228243499)) (node (lf 69825364451407) (lf 828755801064947750) (lf 69825364451407) (lf 69825364451407)) (lf 3359091) (lf 1116987273641410604)) (node (node (lf 532525) (lf 9150666047623862812768) (lf 532525) (lf 532525)) (lf 16175177963) (lf 8486322012608304431128) (lf 8265060178308352278580)))) (node (node (node (node (lf 1597587) (lf 9371972909123995729972) (lf 1597587) (lf 1597587)) (node (lf 13356277955) (lf 1130534357481406472) (lf 13356277955) (lf 13356277955)) (lf 140203907735783) (lf 9150449835259330035736)) (node (node (lf 954862087250813060) (lf 105557948629050) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1495239061920104516) (lf 138000521216048) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1121531563521802424) (lf 1116991671687872540)) (node (node (lf 11879637129) (lf 9371900858127027437632) (lf 11879637129) (lf 11879637129)) (node (lf 53332287348821) (lf 765688905285713932) (lf 53332287348821) (lf 53332287348821)) (lf 3162439) (lf 128649974693916)) (node (node (lf 12148170899) (lf 1080990361923141704) (lf 12148170899) (lf 12148170899)) (node (lf 15504007363) (lf 891820490707484740) (lf 15504007363) (lf 15504007363)) (lf 3506559) (lf 1116987273641639980))) (node (node (node (lf 11074183301) (lf 864791189785149494) (lf 11074183301) (lf 11074183301)) (node (lf 125907840311491) (lf 138000520839190) (lf 125907840311491) (lf 125907840311491)) (lf 16174948529) (lf 8412670144302153367576)) (node (node (lf 10404368996933625331722) (lf 123151745351738) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 6375989323) (lf 1130522267282505802) (lf 6375989323) (lf 6375989323)) (lf 3195139) (lf 116553870163996)) (node (node (lf 90068884532267569981440010) (lf 8855473088855513284672) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53332287234073) (lf 972878684514615316) (lf 53332287234073) (lf 53332287234073)) (lf 3408215) (lf 1117021358502264860)) (node (node (lf 11437512784544503578646) (lf 1117009263874195540) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 13208400238163494748198) (lf 972885277557686334) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 954846689523630104) (lf 954862082686664756))) (node (node (node (lf 80999653353768227677749252) (lf 8855355989767643299894) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15436669122) (lf 138002265882650) (lf 15436669122) (lf 15436669122)) (lf 2056371) (lf 9150611964845915668504)) (node (node (lf 11476983971) (lf 139646433148986) (lf 11476983971) (lf 11476983971)) (node (lf 5839167571) (lf 891787497707847688) (lf 5839167571) (lf 5839167571)) (lf 3244303) (lf 1035933474257109020)) (node (node (lf 97318390292621) (lf 116554004594760) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101305051) (lf 107756703432726) (lf 15101305051) (lf 15101305051)) (lf 3424615) (lf 8412535047308448284716)) (node (node (lf 16711622837) (lf 1117015860944044118) (lf 16711622837) (lf 16711622837)) (node (lf 136355549855972) (lf 1071975465952723032) (lf 136355549855972) (lf 136355549855972)) (lf 810731499703140376) (lf 8855301945472603127860))) (node (node (node (lf 14161191059) (lf 8265123229802647207990) (lf 14161191059) (lf 14161191059)) (node (lf 1663051) (lf 1130512369261789222) (lf 1663051) (lf 1663051)) (lf 8523800631) (lf 1053936877918584860)) (node (node (lf 99517413499013) (lf 105558888218688) (lf 99517413499013) (lf 99517413499013)) (node (lf 117112149942421) (lf 882780298319216648) (lf 117112149942421) (lf 117112149942421)) (lf 3309863) (lf 112155958018076)) (node (node (lf 1450033) (lf 139646433149000) (lf 1450033) (lf 1450033)) (node (lf 193520556769360) (lf 7674728331454972461094) (lf 193520556769360) (lf 193520556769360)) (lf 3506547) (lf 8855301941074556616748)) (node (node (lf 368669) (lf 9150639029324633423974) (lf 368669) (lf 368669)) (lf 16175177957) (lf 864774695634288664) (lf 8043735278220454035508)))) (node (node (node (node (lf 1409359877) (lf 100061329965110) (lf 1409359877) (lf 1409359877)) (node (lf 13624729795) (lf 1130494775330652172) (lf 13624729795) (lf 13624729795)) (lf 139654084813034) (lf 83568655663128)) (node (node (lf 10256777044238822162438) (lf 981890277923356730) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 112713566560397) (lf 16845832286) (lf 112713566560397) (lf 112713566560397)) (lf 2056429) (lf 100060390408220)) (node (node (lf 1368201) (lf 1035933474257289280) (lf 1368201) (lf 1368201)) (node (lf 53332287348809) (lf 7969786150348663422988) (lf 53332287348809) (lf 53332287348809)) (lf 3457353) (lf 1035947767908483100)) (node (node (lf 3557072917) (lf 1117021358502264904) (lf 3557072917) (lf 3557072917)) (node (lf 195719848542276) (lf 1071964475802632260) (lf 195719848542276) (lf 195719848542276)) (lf 123151744991243) (lf 819754092120686644))) (node (node (node (lf 188423) (lf 8633941017687197483062) (lf 188423) (lf 188423)) (node (lf 125907840311429) (lf 138001997414422) (lf 125907840311429) (lf 125907840311429)) (lf 811091) (lf 9150539907251877609496)) (node (node (lf 1581209) (lf 131948912115770) (lf 1581209) (lf 1581209)) (node (lf 7449862223) (lf 1130534362313244752) (lf 7449862223) (lf 7449862223)) (lf 3482023) (lf 125351036928028)) (node (node (lf 128654404575394) (lf 9371999937318829768768) (lf 128654404575394) (lf 128654404575394)) (node (lf 123709622493337) (lf 792723697592205334) (lf 123709622493337) (lf 123709622493337)) (lf 3490139) (lf 7084360466799689891884)) (node (node (lf 135252279746738) (lf 9150611997831264501844) (lf 135252279746738) (lf 135252279746738)) (node (lf 16040911047) (lf 972888576092618814) (lf 16040911047) (lf 16040911047)) (lf 1035911484024258584) (lf 1026919677798334516))) (node (node (node (lf 112161729912964) (lf 8486457137089800208438) (lf 112161729912964) (lf 112161729912964)) (node (lf 44535120453701) (lf 138004682096666) (lf 44535120453701) (lf 44535120453701)) (lf 9224480056518695862450) (lf 9372062965723380514840)) (node (node (lf 1351717) (lf 1053965465221333050) (lf 1351717) (lf 1351717)) (node (lf 5839151123) (lf 6493992579054663139336) (lf 5839151123) (lf 5839151123)) (lf 3293463) (lf 1144019866924613660)) (node (node (lf 1062946280693907620) (lf 1035944469373550664) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101305037) (lf 936857579513495574) (lf 15101305037) (lf 15101305037)) (lf 3441003) (lf 94562832302124)) (node (node (lf 9150449853405433594008) (lf 1053968763756265558) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1630363545429098538) (lf 8412526029114077249560) (lf 981883680853655604))) (node (node (node (lf 46732801155093) (lf 8855446061760190873654) (lf 46732801155093) (lf 46732801155093)) (node (lf 129206375243971) (lf 1130500274902138922) (lf 129206375243971) (lf 129206375243971)) (lf 17114800375) (lf 98959939239964)) (node (node (lf 56628540137507) (lf 1053947873035092032) (lf 56628540137507) (lf 56628540137507)) (node (lf 9003002018649834406084) (lf 7305793433487435923464) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3309867) (lf 1053954470104891420)) (node (node (lf 91882494649641645491191824) (lf 1053962166686400584) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15101272273) (lf 972878685991010346) (lf 15101272273) (lf 15101272273)) (lf 3424633) (lf 94563771940908)) (node (node (lf 69823216705591) (lf 9372063010803357253738) (lf 69823216705591) (lf 69823216705591)) (lf 15906676909) (lf 1008889885857628184) (lf 8634031088580233429044))))) (node (node (node (node (node (lf 286727) (lf 8265123228703135580212) (lf 286727) (lf 286727)) (node (lf 1581121) (lf 1130494775062216712) (lf 1581121) (lf 1581121)) (lf 69826572574827) (lf 864774696171208728)) (node (node (lf 99516071190661) (lf 9371972910223507357750) (lf 99516071190661) (lf 99516071190661)) (node (lf 1053962173263995074) (lf 1130517867088445482) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 16577781943) (lf 98961818288156)) (node (node (lf 10847144912193109417990) (lf 8633995066380284166208) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 52232775720983) (lf 8781541966586139164680) (lf 52232775720983) (lf 52232775720983)) (lf 3359031) (lf 1026937269984591900)) (node (node (lf 16174817457) (lf 1117015860944044104) (lf 16174817457) (lf 16174817457)) (node (lf 6778806339) (lf 1071950177185021994) (lf 6778806339) (lf 6778806339)) (lf 3187075) (lf 1116987273641525292))) (node (node (node (lf 9463472261) (lf 1053942375476838454) (lf 9463472261) (lf 9463472261)) (node (lf 55530236715075) (lf 137998105296908) (lf 55530236715075) (lf 55530236715075)) (lf 202317723713584) (lf 1080947480969412632)) (node (node (lf 48929945329673) (lf 1080969471201902650) (lf 48929945329673) (lf 48929945329673)) (node (lf 121509793800333) (lf 138003205521470) (lf 121509793800333) (lf 121509793800333)) (lf 1720444884563640414) (lf 1053942375476805660)) (node (node (lf 1450121) (lf 9371927879724791709760) (lf 1450121) (lf 1450121)) (node (lf 66526426882073) (lf 972878683977744396) (lf 66526426882073) (lf 66526426882073)) (lf 3375445) (lf 1080987063388209180)) (node (node (lf 9002839869819446395028) (lf 9371927886321861476428) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15906676901) (lf 972888582535184458) (lf 15906676901) (lf 15906676901)) (lf 981890277923356679) (lf 8412535051706494795828))) (node (node (node (lf 9740205138888510980100) (lf 100061330079798) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1026937276495052932) (lf 137999715434522) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2007219) (lf 1143997876692238360)) (node (node (lf 1335331) (lf 116554004594746) (lf 1335331) (lf 1335331)) (node (lf 62128917192777) (lf 6272523563778688778248) (lf 62128917192777) (lf 62128917192777)) (lf 3211529) (lf 139646432919580)) (node (node (lf 26941055131661) (lf 112155958018120) (lf 26941055131661) (lf 26941055131661)) (node (lf 1117015867454554264) (lf 792726996127137814) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3514795) (lf 8486313016404165951532)) (node (node (lf 12416639157) (lf 9371999948313946046548) (lf 12416639157) (lf 12416639157)) (node (lf 9076870067985174806694) (lf 7969885260326791331908) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 774702702684110872) (lf 864790089333997620))) (node (node (node (lf 3288473613) (lf 981884780365398070) (lf 3288473613) (lf 3288473613)) (node (lf 48933166964745) (lf 137999715647524) (lf 48933166964745) (lf 48933166964745)) (lf 2023543) (lf 94562832187420)) (node (node (lf 10773348923200854310916) (lf 1144040757645852730) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 981901281160872082) (lf 6494019600652427411464) (lf 981901281160872082) (lf 981901281160872082)) (lf 3178789) (lf 123151745351708)) (node (node (lf 4228259887) (lf 119852807929928) (lf 4228259887) (lf 4228259887)) (node (lf 69825498701911) (lf 972878685588357156) (lf 69825498701911) (lf 69825498701911)) (lf 3441009) (lf 1035922479140782124)) (node (node (lf 483373) (lf 1144050653250650198) (lf 483373) (lf 483373)) (lf 9224444023324234498218) (lf 7084369463003828371480) (lf 1116991671688036404)))) (node (node (node (node (lf 1335429) (lf 8486511179185817124916) (lf 1335429) (lf 1335429)) (node (lf 1597507) (lf 1130514566271811592) (lf 1597507) (lf 1597507)) (lf 69826438324303) (lf 8412580072309605793816)) (node (node (lf 954846693886673028) (lf 9150666024534118629430) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 44535388921869) (lf 138000520953904) (lf 44535388921869) (lf 44535388921869)) (lf 25233924214) (lf 1035926877187244060)) (node (node (lf 12416508069) (lf 8486457142587358347328) (lf 12416508069) (lf 12416508069)) (node (lf 103367511405016791359471638) (lf 765688905285681164) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3277119) (lf 1117009263874179100)) (node (node (lf 3959873587) (lf 1117018059967332424) (lf 3959873587) (lf 3959873587)) (node (lf 15369789635) (lf 118759604551742) (lf 15369789635) (lf 15369789635)) (lf 3383707) (lf 8634031084182186917932))) (node (node (node (lf 10000375941) (lf 864791188845625398) (lf 10000375941) (lf 10000375941)) (node (lf 55531042086981) (lf 16844537878) (lf 55531042086981) (lf 55531042086981)) (lf 16175177937) (lf 8855355973274968883224)) (node (node (lf 12416393365) (lf 116553870278714) (lf 12416393365) (lf 12416393365)) (node (lf 8707854109071898083468) (lf 138001997611078) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17114808566) (lf 105557411708956)) (node (node (lf 58827831877675) (lf 8855464081656258527296) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933972287513) (lf 7969732111551181389844) (lf 48933972287513) (lf 48933972287513)) (lf 3490133) (lf 1053968763756265500)) (node (node (lf 30239992635415) (lf 1008922871206690900) (lf 30239992635415) (lf 30239992635415)) (node (lf 61029808136231) (lf 130854232637534) (lf 61029808136231) (lf 61029808136231)) (lf 83566776254488) (lf 864790088797077556))) (node (node (node (lf 352267) (lf 1116992771199664182) (lf 352267) (lf 352267)) (node (lf 98531217785703672605851654) (lf 16845832218) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2023603) (lf 8486529178191163850776)) (node (node (lf 3422871587) (lf 119852807929914) (lf 3422871587) (lf 3422871587)) (node (lf 16107839692) (lf 101164196741128) (lf 16107839692) (lf 16107839692)) (lf 3293453) (lf 105558888153116)) (node (node (lf 26941055082509) (lf 1053954470104891464) (lf 26941055082509) (lf 26941055082509)) (node (lf 1558295504352788506) (lf 108863999754262) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3457381) (lf 819749695013699628)) (node (node (lf 106115288703129) (lf 1117012562409111638) (lf 106115288703129) (lf 106115288703129)) (node (lf 1974501) (lf 8781587036667273412678) (lf 1974501) (lf 1974501)) (lf 8412490000317058220056) (lf 8412580087702768582708))) (node (node (node (lf 1812111379) (lf 1080963973643943990) (lf 1812111379) (lf 1812111379)) (node (lf 48933703852041) (lf 1130500274633703462) (lf 48933703852041) (lf 48933703852041)) (lf 8121147447) (lf 1008900880973791260)) (node (node (lf 15369347237) (lf 1144050653250650170) (lf 15369347237) (lf 15369347237)) (node (lf 1531272257522401300) (lf 936849886690279432) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3162407) (lf 131948912115740)) (node (node (lf 4228243495) (lf 128649974693960) (lf 4228243495) (lf 4228243495)) (node (lf 69825364418639) (lf 972878685722574886) (lf 69825364418639) (lf 69825364418639)) (lf 3391859) (lf 864785691287486508)) (node (node (lf 532509) (lf 9372063005305799114848) (lf 532509) (lf 532509)) (lf 15906726117) (lf 8633895965198249279512) (lf 8412634130898297126964)))) (node (node (node (node (lf 1597603) (lf 864791188308705334) (lf 1597603) (lf 1597603)) (node (lf 13624713411) (lf 137998104707084) (lf 13624713411) (lf 13624713411)) (lf 140203773485287) (lf 9371810764144247308312)) (node (node (lf 47830433718291) (lf 918839882200645690) (lf 47830433718291) (lf 47830433718291)) (node (lf 1495237412451287052) (lf 16845832254) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2089211) (lf 1144013269854748700)) (node (node (lf 1450151) (lf 981890277923536960) (lf 1450151) (lf 1450151)) (node (lf 48934106603593) (lf 7969732107153134878732) (lf 48934106603593) (lf 48934106603593)) (lf 3211591) (lf 131948912230428)) (node (node (lf 12282388627) (lf 1117019159478976584) (lf 12282388627) (lf 12282388627)) (node (lf 15504007331) (lf 909834889216999492) (lf 15504007331) (lf 15504007331)) (lf 105557411463175) (lf 9150593961442522431532))) (node (node (node (lf 13221666949) (lf 8043645207327418089526) (lf 13221666949) (lf 13221666949)) (node (lf 125908377182403) (lf 16845832214) (lf 125908377182403) (lf 125908377182403)) (lf 1085498367919390896) (lf 8486457120597125791768)) (node (node (lf 10404369013426299748362) (lf 125351037042746) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 7449731147) (lf 138002266046538) (lf 7449731147) (lf 7449731147)) (lf 3293443) (lf 5771837468)) (node (node (lf 129204227498147) (lf 9371981922920320254016) (lf 129204227498147) (lf 129204227498147)) (node (lf 66526963769369) (lf 882786895388983316) (lf 66526963769369) (lf 66526963769369)) (lf 3359067) (lf 1144042956669141020)) (node (node (lf 11437512780695877238806) (lf 1144030862041071700) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16040911075) (lf 1071964470836232254) (lf 16040911075) (lf 16040911075)) (lf 83568655302680) (lf 98961818337332))) (node (node (node (lf 112711552835717) (lf 9150503894947532996662) (lf 112711552835717) (lf 112711552835717)) (node (lf 15436669122) (lf 138002668584986) (lf 15436669122) (lf 15436669122)) (lf 1859795) (lf 8634112137980363456536)) (node (node (lf 12013887651) (lf 1008926169741606970) (lf 12013887651) (lf 12013887651)) (node (lf 6107603027) (lf 936823494652641288) (lf 6107603027) (lf 6107603027)) (lf 3260687) (lf 1053947873035026460)) (node (node (lf 97318390243469) (lf 981901273039798344) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832853205) (lf 108856349278230) (lf 14832853205) (lf 14832853205)) (lf 3457383) (lf 8633895976193365557292)) (node (node (lf 12953526425) (lf 1053967664244621398) (lf 12953526425) (lf 12953526425)) (lf 1925227) (lf 7084360455804573614104) (lf 9371810779537410097204))) (node (node (node (lf 1220629) (lf 8634058111277509328950) (lf 1220629) (lf 1220629)) (node (lf 58829979623499) (lf 1130514568285077542) (lf 58829979623499) (lf 58829979623499)) (lf 7986798679) (lf 1080958476085461020)) (node (node (lf 125906229502117) (lf 1008911876090298432) (lf 125906229502117) (lf 125906229502117)) (node (lf 121510599237781) (lf 891787497708175368) (lf 121510599237781) (lf 121510599237781)) (lf 3162411) (lf 981896874993221660)) (node (node (lf 62126769446957) (lf 1008926169741606984) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709890961617) (lf 7674737338654227218470) (lf 123709890961617) (lf 123709890961617)) (lf 3252619) (lf 9150449846254446313516)) (node (node (lf 35738356244535) (lf 9150666050922397696102) (lf 35738356244535) (lf 35738356244535)) (lf 16175177933) (lf 83567716024344) (lf 8265096207105371308084)))) (node (node (node (node (lf 2483101701) (lf 981884780365168694) (lf 2483101701) (lf 2483101701)) (node (lf 14161600707) (lf 1130496974353940492) (lf 14161600707) (lf 14161600707)) (lf 139654084813030) (lf 1008889885857742872)) (node (node (lf 1253401) (lf 1008911876090232890) (lf 1253401) (lf 1253401)) (node (lf 121510062301381) (lf 138004682702958) (lf 121510062301381) (lf 121510062301381)) (lf 1941725) (lf 100061329932316)) (node (node (lf 1450149) (lf 1053947873035206720) (lf 1450149) (lf 1450149)) (node (lf 66526963769431) (lf 101164465504268) (lf 66526963769431) (lf 66526963769431)) (lf 3490121) (lf 1080983764853276700)) (node (node (lf 101716973740181) (lf 1144042956669141064) (lf 101716973740181) (lf 101716973740181)) (node (lf 195719848542244) (lf 936857586492899398) (lf 195719848542244) (lf 195719848542244)) (lf 94561892663303) (lf 819754093060210740))) (node (node (node (lf 319495) (lf 8855301946572114755638) (lf 319495) (lf 319495)) (node (lf 125908377182341) (lf 138002265882646) (lf 125908377182341) (lf 125908377182341)) (lf 811059) (lf 9371900836136794882072)) (node (node (lf 1843353) (lf 136347495497786) (lf 1843353) (lf 1843353)) (node (lf 1712209) (lf 138003205570648) (lf 1712209) (lf 1712209)) (lf 3514795) (lf 126450682773532)) (node (node (lf 15704875170) (lf 9150666030031676768320) (lf 15704875170) (lf 15704875170)) (node (lf 136354476007636) (lf 101166075904022) (lf 136354476007636) (lf 136354476007636)) (lf 3318163) (lf 810742495758942252)) (node (node (lf 1107986675685277862) (lf 8634112170965712289876) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16040911015) (lf 972891874627551294) (lf 16040911015) (lf 16040911015)) (lf 1053925882802176024) (lf 1053941275965210676))) (node (node (node (lf 112161729912964) (lf 8634031089679745056822) (lf 112161729912964) (lf 112161729912964)) (node (lf 48933166964805) (lf 1130494776941264932) (lf 48933166964805) (lf 48933166964805)) (lf 2040053) (lf 810742494416699420)) (node (node (lf 55528357404707) (lf 1117015860944044090) (lf 55528357404707) (lf 55528357404707)) (node (lf 14698586323) (lf 7969732104954111623176) (lf 14698586323) (lf 14698586323)) (lf 3490073) (lf 112155286896668)) (node (node (lf 1062944631225090188) (lf 1053958868151468104) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832804045) (lf 130854232637466) (lf 14832804045) (lf 14832804045)) (lf 3457387) (lf 954857684640153644)) (node (node (lf 3959775259) (lf 1080990361923141718) (lf 3959775259) (lf 3959775259)) (lf 1630361895557480490) (lf 8486313005409049673752) (lf 1008905279020531764))) (node (node (node (lf 46732801187861) (lf 8486529194683838267446) (lf 46732801187861) (lf 46732801187861)) (node (lf 129207314784459) (lf 138001058709546) (lf 129207314784459) (lf 129207314784459)) (lf 16712130791) (lf 864790088797028380)) (node (node (lf 56628540203047) (lf 1116998268757803072) (lf 56628540203047) (lf 56628540203047)) (node (lf 9003002018649834406036) (lf 7674728314962298044424) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3178801) (lf 1117004865827602460)) (node (node (lf 11216124835161333678096) (lf 1117012562409111624) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709823844560) (lf 101166479032362) (lf 123709823844560) (lf 123709823844560)) (lf 3449251) (lf 1026915279751938092)) (node (node (lf 69823216705583) (lf 9372063014101892137072) (lf 69823216705583) (lf 69823216705583)) (lf 15906480301) (lf 1026904284635545624) (lf 8855392017465150701620))))) (node (node (node (node (node (lf 548899) (lf 8486484157588052852788) (lf 548899) (lf 548899)) (node (lf 4362592305) (lf 1130500272620437512) (lf 4362592305) (lf 4362592305)) (lf 69826572574823) (lf 7822284261949826400280)) (node (node (lf 117108257235077) (lf 8855473083357955145782) (lf 117108257235077) (lf 117108257235077)) (node (lf 128657491845314) (lf 138000118562858) (lf 128657491845314) (lf 128657491845314)) (lf 1144050661371723958) (lf 981883680853491740)) (node (node (lf 15503646887) (lf 9371864829330008408128) (lf 15503646887) (lf 15503646887)) (node (lf 48934106488855) (lf 7969930263337716285448) (lf 48934106488855) (lf 48934106488855)) (lf 3424567) (lf 1035944469373550620)) (node (node (lf 131954281685164) (lf 1144037459110920264) (lf 131954281685164) (lf 131954281685164)) (node (lf 7181492323) (lf 972878686393663536) (lf 7181492323) (lf 7181492323)) (lf 3219847) (lf 954857684774584364))) (node (node (node (lf 10000343173) (lf 1080963973643714614) (lf 10000343173) (lf 10000343173)) (node (lf 46734412161093) (lf 1130534357749841932) (lf 46734412161093) (lf 46734412161093)) (lf 202317723467824) (lf 1116976278525247512)) (node (node (lf 1261056275853262868) (lf 1116998268757737530) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 8707854109071898132676) (lf 16845094974) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1720444884563640382) (lf 1080963973643681820)) (node (node (lf 1515657) (lf 8412724209487914467392) (lf 1515657) (lf 1515657)) (node (lf 53332287332425) (lf 101164465766412) (lf 53332287332425) (lf 53332287332425)) (lf 3391829) (lf 1117015860944044060)) (node (node (lf 1098977826827436180) (lf 9150593979034708475980) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15369543845) (lf 972891881070067792) (lf 15369543845) (lf 15369543845)) (lf 774702701744455704) (lf 8486322028001467220020))) (node (node (node (lf 10201669764) (lf 1026920777310076982) (lf 10201669764) (lf 10201669764)) (node (lf 1026937276964839556) (lf 137999849668634) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 2056439) (lf 9150566928849641881624)) (node (node (lf 2617548835) (lf 1008922871206674490) (lf 2617548835) (lf 2617548835)) (node (lf 132506252353741) (lf 6493884492663606050824) (lf 132506252353741) (lf 132506252353741)) (lf 3227913) (lf 105557948629020)) (node (node (lf 3020251173) (lf 981896874993221704) (lf 3020251173) (lf 3020251173)) (node (lf 52232909840411) (lf 101166478606358) (lf 52232909840411) (lf 52232909840411)) (lf 3375461) (lf 8855247897879028072492)) (node (node (lf 12953526455) (lf 9150666041026793046100) (lf 12953526455) (lf 12953526455)) (node (lf 1892581) (lf 7969930296323065118788) (lf 1892581) (lf 1892581)) (lf 774702703623634968) (lf 7527136372163099492404))) (node (node (node (lf 3288473609) (lf 1026920777310191670) (lf 3288473609) (lf 3288473609)) (node (lf 48933703852101) (lf 137999715909668) (lf 48933703852101) (lf 48933703852101)) (lf 8523817079) (lf 918828887084204060)) (node (node (lf 12148056227) (lf 1117021358502264890) (lf 12148056227) (lf 12148056227)) (node (lf 1744981) (lf 101164197068808) (lf 1744981) (lf 1744981)) (lf 3195173) (lf 125351037042716)) (node (node (lf 7449485359) (lf 123151745466440) (lf 7449485359) (lf 7449485359)) (node (lf 52232909938767) (lf 101166076379172) (lf 52232909938767) (lf 52232909938767)) (lf 3457393) (lf 1053936877918699564)) (node (node (lf 483357) (lf 9150593986731289870426) (lf 483357) (lf 483357)) (lf 9224435015574619766954) (lf 7822239225953552613400) (lf 1144013269854912564)))) (node (node (node (node (lf 1597573) (lf 9150593965840568942644) (lf 1597573) (lf 1597573)) (node (lf 4765294659) (lf 1130522262853320712) (lf 4765294659) (lf 4765294659)) (lf 132507192090855) (lf 8486367048604578218008)) (node (node (lf 954862087250813074) (lf 9372026953419035902006) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 42336231399437) (lf 1130512369932877872) (lf 42336231399437) (lf 42336231399437)) (lf 206716307161176) (lf 1053941275965161500)) (node (node (lf 1368229) (lf 8634031095177303195712) (lf 1368229) (lf 1368229)) (node (lf 103367511432038939215052822) (lf 792710503452557324) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3547567) (lf 125351037157404)) (node (node (lf 12282405043) (lf 1144039658134208584) (lf 12282405043) (lf 12282405043)) (node (lf 15369789603) (lf 12348801086) (lf 15369789603) (lf 15369789603)) (lf 3408255) (lf 1053936877918928940))) (node (node (node (lf 11074117765) (lf 7527136373262611120182) (lf 11074117765) (lf 11074117765)) (node (lf 97926090784102505085681668) (lf 137999849668630) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16175177905) (lf 9150503878454858579992)) (node (node (lf 14563877013) (lf 5771952186) (lf 14563877013) (lf 14563877013)) (node (lf 6376005711) (lf 1130534361642156102) (lf 6376005711) (lf 6376005711)) (lf 17114808558) (lf 4832313372)) (node (node (lf 90067113590792198824411146) (lf 9371972915721065496640) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 66526426865689) (lf 7969741118750436147220) (lf 66526426865689) (lf 66526426865689)) (lf 3539285) (lf 1080990361923141660)) (node (node (lf 34638307581975) (lf 1053958868151484500) (lf 34638307581975) (lf 34638307581975)) (node (lf 13208400242012121219142) (lf 891820483057057854) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 864774695634042904) (lf 98960878813236))) (node (node (node (lf 614411) (lf 1144014369366540342) (lf 614411) (lf 614411)) (node (lf 98531217821735768159698950) (lf 16844832794) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2056419) (lf 8634103130781108699160)) (node (node (lf 6644097059) (lf 123151745466426) (lf 6644097059) (lf 6644097059)) (node (lf 16107962577) (lf 74770951618568) (lf 16107962577) (lf 16107962577)) (lf 3162383) (lf 1008911876090232860)) (node (node (lf 3288702989) (lf 1117004865827602504) (lf 3288702989) (lf 3288702989)) (node (lf 1126020867820241098) (lf 118759604551702) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3506533) (lf 7822239236948668891180)) (node (node (lf 136902151184565) (lf 1144034160575987798) (lf 136902151184565) (lf 136902151184565)) (node (lf 2040037) (lf 8781623065464292442182) (lf 2040037) (lf 2040037)) (lf 8633850929201975492632) (lf 8486367063997741006900))) (node (node (node (lf 1812127763) (lf 1116992771199778870) (lf 1812127763) (lf 1812127763)) (node (lf 12101460473106039095364) (lf 138001058676774) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 8523800679) (lf 1026915279751708700)) (node (node (lf 12148056197) (lf 918839882200711232) (lf 12148056197) (lf 12148056197)) (node (lf 119311307530437) (lf 972878683709308936) (lf 119311307530437) (lf 119311307530437)) (lf 3211559) (lf 136347495497756)) (node (node (lf 7449468967) (lf 131948912230472) (lf 7449468967) (lf 7449468967)) (node (lf 1585320401457315920) (lf 882796790993633318) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424627) (lf 8412580083304722071596)) (node (node (lf 434221) (lf 8855473108646722584676) (lf 434221) (lf 434221)) (lf 15906726093) (lf 9150404799263056248856) (lf 8486421107193269551156)))) (node (node (node (node (lf 106663500726404) (lf 100060390441014) (lf 106663500726404) (lf 106663500726404)) (node (lf 14161584323) (lf 137998104739852) (lf 14161584323) (lf 14161584323)) (lf 1144046262788374758) (lf 918817891968155672)) (node (node (lf 47832447000599) (lf 954868679756480570) (lf 47832447000599) (lf 47832447000599)) (node (lf 1495239061920055308) (lf 138002266783818) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 2056427) (lf 100059450884124)) (node (node (lf 12416508041) (lf 1008911876090413120) (lf 12416508041) (lf 12416508041)) (node (lf 66526426882133) (lf 828753600296828940) (lf 66526426882133) (lf 66526426882133)) (lf 3227975) (lf 136347495612444)) (node (node (lf 819754100241744018) (lf 1144040757645852744) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15772442819) (lf 936856486981271620) (lf 15772442819) (lf 15772442819)) (lf 105557411463179) (lf 8855473077860397006892))) (node (node (node (lf 13221798021) (lf 8412580088802280210486) (lf 13221798021) (lf 13221798021)) (node (lf 125908377247941) (lf 16844832790) (lf 125908377247941) (lf 125908377247941)) (lf 974947) (lf 8634031073187070640152)) (node (node (lf 1946378261) (lf 126450682888250) (lf 1946378261) (lf 1946378261)) (node (lf 6375989319) (lf 1130534361910591562) (lf 6375989319) (lf 6375989319)) (lf 3318163) (lf 119852807700508)) (node (node (lf 11544125602) (lf 8855491103254022799424) (lf 11544125602) (lf 11544125602)) (node (lf 66526426767385) (lf 7969930269934786052116) (lf 66526426767385) (lf 66526426767385)) (lf 3391835) (lf 1144046255204073500)) (node (node (lf 101167352135846) (lf 9150593983432754987092) (lf 101167352135846) (lf 101167352135846)) (node (lf 15504007367) (lf 936857579513495614) (lf 15504007367) (lf 15504007367)) (lf 1008889885857382424) (lf 981883680853540916))) (node (node (node (lf 11543879812) (lf 954863182332723254) (lf 11543879812) (lf 11543879812)) (node (lf 1884359) (lf 138003205521434) (lf 1884359) (lf 1884359)) (lf 1859763) (lf 9150638986443679940632)) (node (node (lf 15235113123) (lf 1053962166686400570) (lf 15235113123) (lf 15235113123)) (node (lf 6107619411) (lf 972852292208476168) (lf 6107619411) (lf 6107619411)) (lf 3293455) (lf 1080969471201902620)) (node (node (lf 130304007577741) (lf 1008922871206674504) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832853197) (lf 891820483057057814) (lf 14832853197) (lf 14832853197)) (lf 3359083) (lf 8855256905078282829868)) (node (node (lf 16711688377) (lf 1080989262411497558) (lf 16711688377) (lf 16711688377)) (lf 61030076604459) (lf 810731500642664472) (lf 954862082686779444))) (node (node (node (lf 29139004497941) (lf 9371927874227233570870) (lf 29139004497941) (lf 29139004497941)) (node (lf 99740291233317385788735498) (lf 137999850127398) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7986798647) (lf 1144008871808172060)) (node (node (lf 125905692565637) (lf 1026926274868215872) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311307415701) (lf 936823494652968968) (lf 119311307415701) (lf 119311307415701)) (lf 3195179) (lf 1008918473160097820)) (node (node (lf 11215908654132681342992) (lf 1026940568519524424) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101305049) (lf 7969786166841337839658) (lf 15101305049) (lf 15101305049)) (lf 3375481) (lf 918828887084433452)) (node (node (lf 69823350956091) (lf 9372063008604333998182) (lf 69823350956091) (lf 69823350956091)) (lf 16175177901) (lf 954846689523875864) (lf 8412670159695316156468)))) (node (node (node (node (lf 4630585349) (lf 1008906378532044854) (lf 4630585349) (lf 4630585349)) (node (lf 15235342531) (lf 1130500272888872972) (lf 15235342531) (lf 15235342531)) (lf 139654017663206) (lf 1026904284635660312)) (node (node (lf 13745439023113) (lf 1026926274868150330) (lf 13745439023113) (lf 13745439023113)) (node (lf 130306155323589) (lf 138001997414462) (lf 130306155323589) (lf 130306155323589)) (lf 137455329968348) (lf 1008906378532012060)) (node (node (lf 1515685) (lf 1080969471202082880) (lf 1515685) (lf 1515685)) (node (lf 53332287348761) (lf 882806691430170636) (lf 53332287348761) (lf 53332287348761)) (lf 3195211) (lf 1026943867054456860)) (node (node (lf 99517816152213) (lf 1144046255204073544) (lf 99517816152213) (lf 99517816152213)) (node (lf 195719848296484) (lf 972886383511928902) (lf 195719848296484) (lf 195719848296484)) (lf 954863182198259719) (lf 7527091336166825705524))) (node (node (node (lf 581639) (lf 9150449851752004452406) (lf 581639) (lf 581639)) (node (lf 1026937276964839618) (lf 138002668584982) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 679987) (lf 1008889885857857560)) (node (node (lf 1843393) (lf 139646433034298) (lf 1843393) (lf 1843393)) (node (lf 53331750395977) (lf 1130534362850115672) (lf 53331750395977) (lf 53331750395977)) (lf 3547567) (lf 128649974464540)) (node (node (lf 1417261) (lf 9372026958916594040896) (lf 1417261) (lf 1417261)) (node (lf 123159866671256) (lf 972867685371379734) (lf 123159866671256) (lf 123159866671256)) (lf 3408225) (lf 7527082324569524437036)) (node (node (lf 135252279746726) (lf 8855473099850629562452) (lf 135252279746726) (lf 135252279746726)) (node (lf 16577781959) (lf 118753564753982) (lf 16577781959) (lf 16577781959)) (lf 1080947480969052184) (lf 1080962874132086836))) (node (node (node (lf 385041) (lf 8855392018564662329398) (lf 385041) (lf 385041)) (node (lf 40136939708425) (lf 1130496975964553252) (lf 40136939708425) (lf 40136939708425)) (lf 2007269) (lf 819749693805658140)) (node (node (lf 55528357404677) (lf 1144039658134208570) (lf 55528357404677) (lf 55528357404677)) (node (lf 14295916739) (lf 7231871349203642138632) (lf 14295916739) (lf 14295916739)) (lf 3522841) (lf 116553870278684)) (node (node (lf 1062946280693858444) (lf 1080980466318344264) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1008927827197329612) (lf 828753601907441700) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3285391) (lf 94563771826220)) (node (node (lf 34638576050203) (lf 1144040757645852758) (lf 34638576050203) (lf 34638576050203)) (lf 131407546245323) (lf 8633886957998994522136) (lf 1026919677798449204))) (node (node (node (lf 99516071190675) (lf 8634103147273783115830) (lf 99516071190675) (lf 99516071190675)) (node (lf 129207314768067) (lf 138000118300714) (lf 129207314768067) (lf 129207314768067)) (lf 16712130743) (lf 98960878764060)) (node (node (lf 10846928735012479320070) (lf 7822338327135587500096) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 9002984002601856041108) (lf 7969876220142187741192) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3211569) (lf 116554004594716)) (node (node (lf 12953460909) (lf 1144034160575987784) (lf 12953460909) (lf 12953460909)) (node (lf 1859683) (lf 1071957877793341482) (lf 1859683) (lf 1859683)) (lf 3473785) (lf 1035922479140896812)) (node (node (lf 69823216672815) (lf 137997836271624) (lf 69823216672815) (lf 69823216672815)) (lf 8855504637150434525356) (lf 1053925882802421784) (lf 9150539922645040398388))))))
set_option maxRecDepth 524288 in
private def p17053 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x54c549806706d605ec415436b86d60414279853d09ae01842068c4315810dae24a84970756102420f8ac082a7048c54d4053809605b401c849703be02c4543813d0272054c062813f144a03fc031801900a6133427943678ee206bc614816d06d60d9c0fb836910350d9e01c84950b46207c182830906ce295c52884d900c2134c2ba84f11491207e24a887089b3125c24c8c0100ce018c0348a4b142e29540a9837b14a60b3c2158a5a86d730a424a804103ee05ee05886aa808301bc025849510560dac1b183690076207c05e85e30082205a0b5c49908a6111c24a8497148e07045388a7702d605c41a38a7518020a1c5398015061204f453581df103607e446941718932125461481f503f223620b5ca7709b229c422984470382291c02580390932125424b817114f2106c210816b14d604f409c8015027e0a1c53a8347106a060c536806702ca05ea41ac499092a20d449281fb113505ae53b8a71148e126424a81df02d622a444d8369113105ae538816b092e12540b88a790836108453b84d9143629b41048a6e9437291c025803900ce05ec09f81450282286c02b8a5c82e329dc5388453088e07045238495094605c453581df105622a405d8603012e234a0b8ca7714e2128c0b884d9148e012c01c8499092a125c09e8139002a04fc1438a75068e2494537820914da019c6104799892e03140658798989305ac0b08a8c87870f0c20f44d98932125c26c4c35986e29f40868a5e953b126424b8aa118020a1c54f8015041a0c2461a810894d329a40868a9c985f125424b83bd083d30a624c849510ee07dc40e4c2380c2080c26a855f0a1930260a98a1494f7126424b82b3056e28f46008a3a94c32a340d78a328ff7125c5308c2f14f505463fd8a5a81a303440a847fb83be2a220a9c49702a604e2214c42908351c2653d81df1519054624b8151027502660378098825f013409745df827a0572266c53d099905560aa805689f713ec2ef87fb00f21a3a27dc4fb00ee01ec38444fb8c6e01f42de44b589f6002429e84b4948b02b410548e98856106a445c2d5065e305a25ec4bd0a5921e660483708a6f162429b457b8afa15ea293c5890a4d21d654a812714151e6609e8a7e8ee3081424b8c4d189223a23aaca4f189629143aa8a47189e082c0e388748eab293c24a8497186e1d5443c87670f3207dc3b881c7041521e624d88788eab293c24d875510f3056c0868a4c8eab125424b87550ecd21d624c8495092e02fc5168a59035e222c43a836310f1292601e8497184603fc6148a48989f291c5278453088e125c51681c1035e313441247558f3207ec3aa4c4d892a125c62681f503f624ea626c495092e222c0fb883a948b2914625c123149931260fc88249823042c0dc4a45949a292c24b813f027229240a0811f148912a623883650951162e2c6858b1821294e52483d714a52fce5f98a009887125424b8c4289b30adc15984d89887107c1e4841a9433310c50c8a1c988f126424b8a8318022a02622c57509e1310e0a6814514bd131e2ba84c689b329d46008a72807700ec03084d90135288e24c849718020a0c5118299155513d624b8495126213d4203893a98830c144e54a198282286261fcbe30a8d30ae2208c2b0a8d2ab60ee88d68263013401e80cb155a04c4277858709ed12de0128046896300f4556400389da13cc25884b7098614640018044987b018412684d30aea145a614c0c502792ab60658100927f126424b8c2891c704b447142e5804e0b9249bc04d028a0194002493398022ab20bdc17b00c1132e02981770996140e2c384fe89eb125c24a893f126e102449944d989b215d4269417b89ae05ec25b85028007000c126400582ce126424b8177184213f4002803b007e12c45188a3b09ea300409883d7147930ee025804d149130e608c8a7c986f125c069c0d3027930d61d5824e9867308460e8ac0986316142764c2f81a204f2616c5850a25015e0178056985716342b54c2985320a0a613c58f0ab316242ac4c2589e6018425b84d69847032c07f4c2182ee018427e8585099d307e0168056983b126424b82b705662abe5578c01156d159e21284bb8976159a260c4670982129a5ffc0f117fd2f962338be49837119c246450986620b1460544bf897e142260cc1e70cdd305e175852d091e12f625e8580982b303c260c4c10b15304e234848a9823119c25444c1898215dc247454188ce123a294c37105a6150429482ea981f11cc25445058b1a14122b7c097036514d62b784408a5315f429444dd897a1372292c5250b1a14d225cc4b90a0e06ca298c58d0a61303623c831f0617025c1854c0b89160dbc604c57b0afa1502603c315180b0b4c1744c038016004c1204c0184360a1a5ffc463039606825fec4ed0b0a13f25fdc495093d0b96055804680e701cc17242ad86b60ab25fcc3fd093d2fde22e847b092523a624a849711d12fd6074801686f30de424f4bf3941a0d1c5084bf1892e23425f7c21304a52fb6246839d17d715e42a4c5890a912fa61ad849e97cf09d41a64be5891a129c2bb8be38b1a162a5f0c46b064a123a5efc46d091d2f765ee81e103da1b025eec6d703ce22925edc2df05c2005a5ecc0d302112f5e1b082d70691245e48b831d064223d248bc8f30662245a4d3c2c1058a269a5eac24b04dd) (ReplayFast.packedGroup 6 0x1a401d805f00ae018c5118499092e077c51b8aa915420f5c0298c411549014e00f800500ce01a403081df154630dc029870880c3007c01d8c3715020f0412b405f892a125c20d8061151e10ac5554057800a018c034803b1446019c00f8c37092a02d405980d103be015c065805f156a128c0378ab3060a234a037c03b000a019c03180691446017c55880531521017e01d801f000a019c031806900ae032c61b80b3016a077c0688453088e125c1a383d700be2af45f880a30bfe02ec05e88a311b61dc418e81bb0392239a02fc00500d22ae40338a9300a70dec0294057892a125c20d806100ae2aaa01dc00500d2018c00f8c370932125424b809b00be026406281df11ae233446c810507ae128c037803b1481041656083091485031624c8497154e28dc5548aa314420c2449f80ad1395026624c849514fe28c45438a890612128c4e7405f81360014034806300ce007c61b813301a203140ef803b00de0d1c02f8a928077026401d8a25127e2ae201dc49500750266513893f157501be55b8ab50946026202fc01f186e00140318069026603140ef80d100de026c02f8c3b04220d1c56083d7020a042c53340c5954e2a8c5108347018903460688a15127e28fa099ca87143a2a141a3893f1505015e2158a1f152624fc02b41058072007406484b50265034652083471479032e56083470932125c55740b58932125c54f8aa718020d1c55040b3988e0d1c54340ad87ae2a82002c01f022a001204cc499092a23644698347061228f2036c01f186e1d545298a5a80c3125424b83c2800b001400f8119151500ee18484a311a5001600f8c2f003e30dc61d8039015a00145278aa914fe2a9c0368a3700c201bc268803b0b0e0d1c27081dd0169001604c801f186e02b4065800500db0ad40364005803e30dc0568099019630ec01c8061099e161427e800509462a1c54d810d0166299a002c01f186e30ec056803900c213542af850d013208040028a3103be28b2002c01f186e30ec056803900c213542af850d01320804267858509fa130c065849b000a29f461a810d003a056c0bb80431432027c60f8a2a800b007c61b8c3b03be1d5409680048197007c61b8c3b00722a245608c1d00c2133c2c284fd14d202ce0a08176813300e400f8c37015a081c04c406d8932125c15d82b900d9026661b8c3b149e2a9c04c8a3700c201bc268858709c200ec1a380b28077026403084d30aea145c24c849715422a7460081ab153e0c2401d40c5927e2a82056cc4902ca29fa04dcc2f003d026624c849705660adc5508c01153d01b64998ab480af0d1c548405388660b3a020c3d711ad007e0208039092e28b45178a410096014c53d801f146204f400a8057148605bc04c806d00ce018c6048a3281330eac1d682531475015e0208a2d1482125c00f8a31145e04e453d8053009600e424a841f08360eac02b806d02c60604519406d984a040200fc041148229ec5178053145a012c01c8495092e05a400f8a43083e106c1d5810109e614f426b806100af019c0348a33085628fa00fc041145e290453d8a2d0932125c00f8a3d068e0f5c556401f80a628b402580390932125c6008283050e28ec1448013001e083410a83ad1472007c12f824d0a2614542c285870a2212cc117800905ce01b45148a35015a0232029c497018a032c09e8a308083114c223816b02a6015c0d781c101a2041404c8063035e014c03781af02da00e424b804103be026c07f80c5018e04f43fd8a5f02aa287204dc49909e613c429e857509b6142c04d820306ca0da441a80bf10e502660d780d100de012c0b6803900a6026406380ff09e613c429e857509ae136c285806101360db4101405395362a4c104883500a62052082c16b02a6015c0d78453088e0704068816d0072019c08281511582012c0b68495092e05ec54381df10560dac412417b8932125c09e8139002a04fc1438c21056a2ad20a8c03902da06bc033810501a2012c020815109460aec6114151892e30cc0a8813f0271041624a8497083e106c1d5842102f60412068c16d092a125c52c8a4909da13c42c2857509fa142c10184a314b6106c21084291496019c0be40998082077c3fd8099041220d40588698813329f40688a6280831264020881c80af293c0b5879908a6111c0e08aa702a600e404c8a9500ae1334554842914c2019c2064429892e125421444cd952a293c0258799057613340918a60899b05bc01c806700c2133c26985850aea13f4278817d0202108420183ab09e9015e527804b0f3200e424b820914c2019c0b1840d15520aec610813f027229fc49b81411442015c532440d82c6125424b841f08360eac210810102f72ff40be415382a6293c0a98aa702d6114c2238495092e070404c840d02c605a40b7817b14c110363cc806f0072133408084f30a7a146426c8aa1068e103226cc499092e30041438a9f041a0c2415b824e899b125424b83ab083e2aa41d68257153d103602584e3016707b405943678b1215b422040998f3201bc02580390932125424b836701fe13cc29e84d709b6026404d80a306122a9454f8c0115420acc1a3806110ee01a41b28aa306f621ca1b3c495092e058c0b4816f151a05ee53f8aa90272060420d415382d600e42298447092a05b40d781c118521dc41b38a590096)) (q (ReplayFast.packedGroup 6 0x20944cb840313392096203840513210e561ca801684b30eec12c481f87de0e5c13d8100903b0c6418f8325136d155623483810aaa12322c3c58709191fee1ae810a8fef0d6c5fd479985aa0ba23c6c4910ee3160415d837287530a8c1d443e386b60f8a3b0c25b15a905860b084228eab15fc2484709818e00f2382c407075d18ce20381f90a1d094e129826e8b47168c575826b1725168e132825d15d1164e235848e8b1b098c5d3458b84da2e72258c169096113fe0e484fe819f0fdc24f40cd819e03340d445898916161e0d4857684a7094c2c0458584be2e5a2c1c4670949015e1aa849e800f15c45754001800e000402b457d819615d608e820a8ae70d5c259457184c609a45c9434787ea0d1a2b7c3fb01ea136c06240038006026a2b6c215050115ae241817a8ad300d4121455f88c62fe22aec46b08da151443645578aae15742dc807b0e09157603b807d0c65155e2ed868b00f21fda2aac5790a920e6a209c4130aa712040bd454d8456152e1c1839a8a8b120c0b844f584520e6a1a4c363069210ec21c83d9184e12921a4c36309ea0d222a1c22b09a50ace14982b30a9d0bfe1c182ff07b114fe0c98083034d0d261b183488a7b100c1c383d88a770cec26b453980ea032a29ac20b02e61092297cb9b15e2097c5d0452d81d60562294c0eb0195148e2048b508a4301e41da451f8582108a28ecbe3094d146e20081a08a330ad4174451783f62f9225fc2d505d512e623c856e876b0b4c18c82ea85630e0c096827507b909de1da845a849f0e0c1ce4211897216420d9c1b3097e160a06bc4110869016e018805a81ab035406b845a80830ac4108824f008209da28ac0c701c1144e0e68511810a032a287c46f094d14365cc8269174d142e2c585768a0f0e0c5f6434b85aa0d2a281cbeb091913f648781eb0f19110622083da89ef10940b0c4bb0afd00de01b801680df05840bb806f025d13d615b85930a7208bc20283d9086e12920abc15700b513ce0fd8c1489e31acc0f6889689db0c4c29444eb87020e72274c2d306260baa273c35302c90b9e29782e7014d138e07580c481270d6424f408f86b20432005c0930016023a1b8c5370a7e0dc2270c3eb093d07660ec80bc85ff0e6c123c2ff0ab508fe11f800f048d137e018829b042a090226dc45702a113661b1837089af0d5416e816a89ab12241e944d38a4e15241cd843b05d1134622f849e899f0b7408544cd81ea069a265c1cd0195130e07880ca896b08dc0a844b388c6127a13ec35704fa054a257c46307e2127a256c579091d12ae1c7838d002d124e0c18434809f013c0268430888315ec2ad443382fe082a218c38307b90d3616a834c885b0d5c0a9424d8062016202bc24d00ae00e2215c39102010096012805887870fb41e1437586ea127a214c35d08c2127a10ec21f043a116a20fc35b054d10360c780c487d30a8c24f43e78862127a021c0630032010a1f2c2cb059a10c41bc43e387ea127a038c08d012601c406243c3871605521d4c42d093d0db6151805886d7084c1284351802a090a1a7c45d093d0d1e1ae849e805300a4023421987de127a0dfc213048906de10c821708b504c60db844d037d03fe02484ca800700fc001404582d204c201cc0390089010e01c8042807b00f407f424d807e0932127c03f049d040e01e810284ef013c13b43058afa14d2181c57d0aa50c062be850685ff15f42a542fd8b12148217dc57509d10b9e28784de857715142a142b78a8a14ea15ac5450a590ace2a2852284a7151428e422f8ad21572106c5690aa908262b4851a840f15a42a641a98b1a06a2101c58d0aad080629e84ea8013161c00441c98b0e139a0ddc573088106ae2b88440835315ac2204009896600220d2c4630349069e23181a68347125c1f241a1892a12ba0bdc495095505c624a84ac82d7118417e416589320d420aac49707cd054e24c834e82a3117c1d4413388c20c0a08bc46105fd043623082fa821711841804105892e0fa2080c49707c5034623181a28197118c0d440c588c6068205ec45d092502d610d8250800b001450740b3800a282a056c3fd02b501be28184f680c30ff4153405f800a2822029c00500a6017c50081171499017e029800500be014c08d806f03be01840298c37000a02cc056810d141102b60028a070932126c501815b015902ce0028bf280df014c61b8c3880c3014c08980050222282202fca0b022e2a52029c053149a00140938a0080a7014c002887480a70014037805f000a014c50881271535014e2298447068e0704029405f80be082c6218127038e0182056c1410ec1026e01e810081330794356406f941a049c54b405f80be114c22381c108520494030c0050932125450289ff14262fcc50881af00c1017e002805e80db1a5c0fc86ac80c3128c43b405f824a282a02bcc2d0985014e0b88834808314542c3851e807703840f48176803f125c09e801509320a1a002c495092e0014033806300d2007c5258a1714aa24fc474806c803f0014034806300ce007c24c84970076288c02b805f00c2014c5538ab51582077c020405380c2015c002806300d200ec5118499092a125c02988d711b201bc25180ac80df125402b849900a6236400f800500ce01a401d805f14862aec466830506ca2afc1bd88d480a7018400f800500ce) (ReplayFast.packedGroup 6 0x2a2c0b98125084a158c2b2854906060e6c2378223049210742974a8787a22a1a546c1ef0d112a2e60d87271513075c1054a8798361c9a53fc1c308190abe03582af18410e761c18207045e29fc1ce4573893215ca1f0c3e108352a165b681af171912a62448342842311c410884a881fb03f41d84a83831206a2540c5490ab213ac53fca4901b604ac0ad4a7d80b2057a178c46108b60bc40d34a7b82e6082a46ac0d5027903de1fe80f6896b0fe425a42ab83d22352154c2ab093a0aa253cc03518060232067c495019d28f619d887294631a940f6883a8f531ea40f886a4813f2ccc577809f169d279e1b18c0e8bc707dc2f149cd946227344f34835947a250231ec8350c7920163fa87991009299e5338317065623ca53bc23505be042a53aca7516ee2c6c0a48b6294eb29d40a0814d163129d658a814516c1299610a8016918f2994459832b118d29961948a74850b0a141c6821502a128f647681f5112106ce23381b30a81258e4b18a648427084c539463f947a18fa53ac331115929ce0c88193002d299645381fb107d27361b289cc936b14fc0d38191002d180e0fa8602912f225c0fd883092c707e40fb882890df119c437464583f62e3a193c2bf064d18f623489de864f089c1938bc6863318f418c832d062a191231ec9b50c7a0c8c4b1462994ca0c5c532832f0c110c664b983190c5129c64d8832112bd29be192863894cb2424192860694c72994531832d063225c22ecc5d9066e1f5a535ca6b06560cbc311463186560cdc3184a6d94da1dec19b85ca94db0c8419285c694d726bc192863694d329a4195831712d929a64ae8321135d299e4788321121129964d9863b06462582531c627062a190a530cb5915a2098c5ab4a5f9076184404b891c94bb0e0c27a4a5b88ce11b44474a5987060f62185c3690615291e523848a94af025c5a74a558eaa0312529c40509ee1502185c2d7061527fe20189fe90df11c4239886e94a308b41158946949f100c0a1439587260e52526c2310215292e200817a8a17119c2854147828e0e72432c46b08da21923aac0e701de005a0a3c2070ea9050e0a185630a92156412781471491162623685888b9f122c5f5824e848f1524293824f048e0baa2b0c1eb0b9d147628e8560848f01d406d81a68297043c0de4143870610940a1814b048e29261c183da947301d41764a1d836e090a4dbc22d14391496235852486e70b0c1b9478f923a07ac3c749ad858628e24abc2d706c230320bac1750849129620284730949234e1138c068483003400a8240901f08cc0a84441888212323ffc46d08d2216a3f2c8d30fca203c19387fe91a7255c46983310fad255e3ee832b0fe914961c38403091d0c4e4ab83130a4a292240ec957062628f431d881d1365255e4ab8a4d1495255e4d689b70642255a526c3170656259a525c985062a274a524c9b306362582523c46708da11a44444a43863a1f62520c38708060f6a51fc46d08d61e8a0b0c2c102c128f619a831d0662186a31fc63f064a0cdc4b3463f8c3a0c8431f4a3b88da11ac419434984ea0d2251cc2bf0f0528de10a828492731ccc0f68938946b0c74198896c946707e42544a3186d20d8c4e9436f857e0dba517c33112d115a65f5848a89af0d5416e810d09ae08542b44a2d83de199a249c3f70925140e281854a943b14642a5473b8456153428cc5190a9d19f633e81e903e2287233ec73b0cf90d36116834c8b13062c2c44a2b845a134a509ca130a9d123e1258321091d28a62258170891f123c2bf820d075d289e23487a6944b0e1c20489fe94470ca43724a21890a06f250fc07b0b6128760f786628cfb19740f5867c943711a42464a19857a285e20084348e7707b40f9873a942b0b4c3664a13856a0bb23e3c68103da1f1a508c22d1809283e076815a941b079c33f48cd919a07a40f18892941701ec4454587870e11a42c34a09856a153a503c32b0dc91f3e34681ed0f9d1b5e36b87d2940315e424648d98af212423eaca010fa91a3e46c868e940b07c4394493f82fe24fa501c1f10de11b5e0f881e90dad28060f881e90db5264e2028409132526fe2028409137d149618e833112a50d3616a834d0a4a0ba2286c50d15dd270620189c08a17142c24749ff84960eba4e7c22b180d1ef646d87bc933305fc0af4825904a26624e5c40509811f4e34881ed0fa51f5634a81ed0fa903de11d80f702a1265e06083408a1f101c2874247848e0e7249fc0ed02bd235e35688d68fa307b434546cb8fa207c40f486ca8fa31a0c0f687c88d1f1a3c0f687d08f7f1efc0f3869088f711ec0b84313864e0ca41898970926f078c2d647b98f7207c4499c1e30d711ee63dc81e70d1124960f181f10d6523a634181e70f65236e0f881e30d7d1ab60f481f103c61ab246cc1e903e21b5246bc7ad11ab07b40f0867a91a70c9c19487e48f7b1ef40f3868e8f5b19f40f387ac919b1f140f087ae8e0b19fc0f387ae89e711cc27940ff80ca03fa237c46f0e0921d62358874869310141a44515803a1452261c1cb09850db6016836c80030eb400044bd897a2f821dac07b076922a6111808e8007158c21240018002000a2eac1e303c21752278c4f103c2079c365487783c2079c3664875862e0b4c18645c18b6616c419585c090e70d640b5483588ea11ac23889f69057))) (q (q (ReplayFast.packedGroup 6 0x21e4e689e881030204043801684f309e4171497f892e2a5a4bac3fd0ae5258e1ae8a4c883f0fd420f463d838e10ca157c183055d103e244863c80970fac20740498092012a2efc3f70bbd2086235848e861711c4185463d88ce18f2318c63114c50a6e4b2897f06ca25d2018c031042a0a6c121426784ce2084132826104ba2bf2133c963141e09ac1338b00941f2f0c1368afa92c7258c5e24007800e2e724fcc381062e27e2269c22d0652134a504c1f5141121e604b80a68423025c108459390f2164a4fcc9f9180908460fd818d042128260c684b889ef13dc24649fd844628e24fdc32514ad27e6504839a897b01e425e82ea93ef0e041d7496392c62f2a4fac3fb02fe283a4f9c2cd06f9101e1628bd4829b05344fa840913f10536202840713e501964fb89fd080627ea01dc0c7029a0194010803a86db03ac27180cb02be114c1b684b2954f1074080451d8a3a108a318caa7064218c2553caa7064a0cbc4a94aa78c320c5c30d463586ba04320a2c635028a2c3239ec1e30e7919960f38664954b073c551c0c5089a02f2550c66503ce1d6a41ac3ed1069198e0c683668133026433181e10cc102660f580988c6b01440a28b39029a2d122eec00d002202322ddc5bb0c6a01e403e85dc8c6b18d403b87f8894b129461f854a953f10442b54a9d890205c254dc12d148106960e88359011205ac22c82df05c2069254bc3f1069d2a561fb8056952712ac07a8888952303d44da48df805a016226dc0f509b50ace1148383056613d226dc49d11be136c0d3418787d60fc40c349ed939a27b2547c2c30845138624b84e0951b29cc0d34a8b845a0e6a3fdc2390ff5029e24880a709ba16020e2c0eb0389070e0c78a7f038630441054a0583da078435b4811902201e403d869090231c2c03b87fc81432814408409f813e028459580a51599028605180a1159128de096824b16f128460c1820a92c720841348b0291cb0e441c583d291bf08d411e82f91369232e201842291130fec0a841b383f6063404b83250365221618b8a108be303cc04581a68bc70a6c51b44c98bc617c40fc81fb0be50806063801d1046039410084c8906b0e2c0a8421f87762fbc12c841907a6087c1f68150843b13fc07241b7843a094201bc1b7006d208e0348038800301ac0b78263000109de1dc82769043208457f8263178d208612d825f160d1dae3ba81e10ed51d061fb81811265166e2cd88e503ea2222383c885125e07d446f46158c2a20dc0fd889e8c2b07e40fb88208c07166c0fc81f7104517c62f186030c29178e2f185f08b93258c41a4145828a05240a08b0e828b2c2c0a28b3a8b87170c2e4866900f619722e4c07700f21d022e1c5c90b4e01f42e145d58baa17cc0f485d2812300d404845bb8b761c1c03d868c8bc7178c2f2486390c6232c0fa8912951307b40f086ae950f07ac0f68664834b1d540d242eb85a60c5c1754a1b85aa01e4175493f87f624fa037c06b00dd24d649a8a1b158605045634a1b828a052456d4935958a2b640a68ae4885b11ac2b442e385c610b22b4c5690a9513461fd84d082bb01640ae493381d6056a39fc22d0a951ca608a83c48e4f09cc52c429985320b32392c32b065e175a391cc2b07351c7e00187288def0304189453d82c6026a150c2a1049904c61ae813088830e1c20184408a6b100c29a853c8bf705cc1ce44d389a612b22dbc5b703ce17ea1a8c00d06a1015e230849900ad160e1b185828d3f153419585688d1300d4086466d880a0f6a01dc4ef188a0724280803a838b0714206441f858e107a207c40f0855166e49a88a103f620e2000c2b9000116661ae8132887f10fc186452f88c2024a210c0d5026d0f9e24f829f07ce0b321f9c747009b078c3b4404b809a012c589406f8192050403743b58de21b941b186e2860712dc09442af87ee056a144c5270769094e04480ca83ff07c439f407f94e6005c03f80d08263125c1f7834e80071b3c098868903fe1c9c1e887250e42101c544817302fe19b412986f707f20fbc38f87231266000a129c721151205cc20382530e460fb438f8381084a158c2a483030735094e1448a8902fe10841ea83cf07fd07fe34487210d9e04c41f98725080e166c2cc852f038e2f941298a1b0d3e07fc15743f387ee0fcc1f5866d0e3e1c8c20489330af2306a344c3c90d9e1a2409849338ab2292409686b88d131c941e5872708ce14bc0e58689078e1c7c60d81ef0af215fc336855909760fc41fe87230dee10142818a590a6b0a2c211452f8a5e10cc336452f83ca1ae2181c2290dc9094e0e58a8c83fb094c24541318d9e0c0c2bf84bb02620f2c0eb872107a21c94203853482631ae4098871f0e4e14bc5f283cd03fa1c92297c1310e3e1b3c0fd869f032614ba0fec407078e1c820c9c0f114fd04c609886b903ca19b2098c6cf12661c943938467060615dc2828be30afe04fc0bf8a871332056c5458723026a1ae40988be50a1e078c20087210d120e4421581cb09c610340658189089a064c34f802d0362005c07c821b078904c6367859b0b3207ec0fe869f038e0abc2038721020e04c2157c57717c615fc25d84230b060abc2124a8b880a0e72543c0eb0a5d24ce250852f92661a22250c18508df072c1054303950e1c942508c1b0e4e0f2c0eb83cf0e421c7c3728381080e) (ReplayFast.packedGroup 6 0x7b437740b186da0f44058836d08ba0d5c1fa849509660d340dd43dd87ba23ba1b6c47b03760bfc22e81bb01620db40f281e30f0625d43f1436d88ba0db40dd80b109960c4c2a281e503c62afc269846d0e9a25d43ce44d383ca079c2458579069a125423189750d3608643c083830cc60b4c3bd44cb86da02c422e8357099613ac26981710ac615942258465034215642bd827d02a61004245827314b229a2275c99706f9134e15e851b0845132e058845d03761db44ba88cc88bb117455f81ba895b1004393448386a627ca22ec36d0376079c377845d08ef0c5c370445d95861b721eec88511e50db63da81bb88f606ea117c22d09a610dc21c8519073506ee45e88b503760db415888ad045e0b4c457436d915a22ac2a2836c86e328ac25641bb919a224c058837112ea06ea1b8c8ad11560db40f581c50eb50db645a822d117a205c23685550a0622dc2a988b88697231c45e40b181622b0215bc1e50e7902c6058866507b502de0f787ae816306ac15b80b1016e0d2c1a6c1e314190d2e05882b70356073c5fb82d5039e0ff407585291332015403840b78d5e02dc182c1f10f5d02de22e83fd0fee22cc45886af039e2fdc18888af06c213b405b837106950b560578528856f2b040d580b110e20adc16a82ff83ce1bba16ac0b1035621c415b81e70dc6079c0f180b10cfe0b540e1c48303850b5623182d503ce0bfc34d866508da079c1fe87f70dd61b941c1832912f50bfe23182d503ce0fbc3fb869b0dca11b4194848b0af2198c1c085530dd10ade45e88b105aa08bc158c7af03e21aba117c545102e11b411788b91566072c2e78539182d08be2a2881708da118c1f787f70d5e231c60b848b00ea01e42bc85f50a92132c06d855309d622da0d5c1ab0a9d077625d85fb084906ee0f5875a835707840f386c6816302c41e881ba816306ec05889471156250c0d588ef07920adc16a8949129e252c1c0846903ba253415884010ad608bc42042b7831a151442042b1860a06a42ad85471492093c095812d01b60abc3bb41dd929e252c234894907020b5454f88410cc615e44a28317182506ae0f088aa816306ec4aa87b307920db44bc836d01620bfc4ae896112b611a415b856b108606340ee838304ea0c140d5855b040e0f7415884eb02561de406d82ae856f25741c18275080229642ad81dd056d0bfe1a6899b07060b54116854b05fe151c232848303520634426434d85aa0d344db82ff062e120c3be896a869b08b44c889f912d902c605881dd153e210c4b0895b07021ffc331857918260c4c060863081632a7c11682d5016226544268381031a11da058ca9f07d6104416a822d0efa21240c6846d0e460dfc080827312d60c5c1a680b10dd11df6116838108d227e4391818d10890db64bb895906da262c3be841313111df616a898d070e11a43be84010ad625a4423897b8cc612b23bec27507b2156c2a28305031a211a1b6c41107d607940f1877d0fbe060c24981cb06d91ece4aa8ab503760f243d9822d12f623f447c89f911e525ee0f089548f671ecc4aa4969931a0c5c4b44955837622d445688bd1572104c45b454f9512224a0ddc47b03750ade182818d0a8a210a0ddcab70376251c4a788ab129a250c4a482d507061514420846d0cc62802117c18d0b0d06ee55b854f115a25544ae895912c21514421818d08da06ec0eec2d712a506ee1c18275035606ec11782b7086207745f342ff84ea08b417f454f956e2b143da822d149625f44bd854b0a9e0ad4442896494972adc1e98ac50f6a079c11684810dd609d417fca4b05fd2b1645c88b5116222f416a8ab3136d2ade23d8ab6958728ac46c4ab9845a2ae2560c8ad157f079c36f447788ee1c8a528c8b5117a205c459846d09a525e64aa897d12f229444fc8964957b2af43b6c1e503c21db255ec75b03d6224a55dc391082a041255cc9f9115d2ade2a983d2956b078447847b383c223da02ec1e7116100be02e805b005e20d210cc357043105360a687b2956722bc18b88ac956308c431a416182c2122a557c25f16e527fe1c389fe90f30c9443c4aad81ea057a555c3ef06b612ca547ca4b151d2a2e54581a6952f2a5c0d34aa986b22fea29cc0db0a712a5e22c8872899f0d542674175880605d2545c459021513de234840309ed2a1618e859294df2a145a74a6388b20342526c3f70965154e20a8552930b02240e68575099519960f286648f8f07cc3ad47638ec607cc35d43db8eb607cc3574347839a14a215cc07905d5083e2358346807f083c01f82b9187901ce1798072828312342bc855909ee05041ed444188d21102383c7c703d21c1a349c1e703c61a4a03dc31714dd01b6036807b0d8925ce1b1836112e51d7605a83c48bc320442df807d0bc1189e0f381f30eb90c7e0f985b4829b18fc4c2831f0c4d01960a6806492e308b45098a8a8f6718fc32189710666274a36dc38109e91aae0db83c483eb1054215406d80da01ee0fa807b0db50246601809080f707ec34c407780ee01ec2e9407780ee01e43d941f583ee07d4355407b949a1acc03d85ac949b01f403b85f69473045406981588e0f07c436446158c2a1c1a507c89f03da1aea222c44d088a114c22c88d493d31efc0f181f10d8121c645a87b583ce1b9a342c7b503ce1a121a3c46d08ce21c2171c461068d)) (q (ReplayFast.packedGroup 6 0x7b449540a7887a184452f80a6887b07b437d85bd0e6a1c4c27a81f9087a12e2069c1d10a5203ac0bf80ad01a602ae05581288dcf00b40138a3902511b1e0bf830b039603ac04586c700b228e236fc0eb015a034c36346dd87fa138c229842887830f2451c83c10236088414c82668d8f03ac0238128822303ac069811101591b0623185f11439182619086088d77218c44b81f903c220620d4c2db004606a2355c4890ded182e53d8a528b4b03bc01a80ca831b11b448a889b0c1616940c686630d170b6c0d444e785ba139a33ac0170eaa032a336c191002e1fec53945b786620cdc2db406f88da122c2bf84bb0af215642e7838313961014529866d03f601ba21fc097087e12e232ec9af012e18da008c1d114e600422ecc1cb08b20b8416f8a548a2707a43d544f38ec6079460c41b5836a283a1c4c3890d82079433a438983ce07cc3b442d98df207b448141b583c213ca0d4c505012e12e40da80c702da026c277800907120b640d4401180fe004452a429581de144a05cc0b9052901ee03d89b1065e19022ebc5d70bb21972267c075099d1a2634487ce8983130448d468983c607a4450466f83c607a444f46038016155c599459b8c06166a2e5c46d144d11a623485ca8bf717ec33881e70ec917ee0f981e50d7917762ee81eb03c21d222eec81503ca1d2a275c19109d517660f2867a8baf07cc0f387388b9711ac23688688b730ff421445938f2207cc38a455d8aba296a2bdc2350322005a00fca4d0e82007c029431f863e172a2b9c57303c207ac3b445738ee60794452456b8ad607940f381e30cb915ae2b2873903e219822b2c1f303de19ea2b1c4890361156e0f587528aa32f6c086404d809a1d1c0f98690809b07bc026454f87f62ab229dca070e050d3628b834c86970d2c1824533838a026228bc1ed03d619ba279c1e70da113860f886ba89b317f40f385b8898307b4388447786a6127a0a9c2dd06aa054a239c1ed0d691156230849905ba116a1e8c2231809026604c81ed03e6079c3ac40178116005a040c35d05be2f6c04082390265090e1ac845507260f44121808e87a31a240b543b588ce0d8c605436d8e4a17621a6c6d103e61dba17fc1e30d8104b60968b7a802f020c00b41bd85fe1a2c0f186ba832b06540de434b83d21f42182c89f03c61f3217fc1e703e21eea116c22d10590b5e1ff84b2851f1ba40f887e080df01bc211422d83da1a6a0e1c1b1016106ee0dd81b1836206ac1b683d1045a070c14782d703ce22cc19a85f5130a0c1216bc28f036206ac1b683d1045a070c23681e7062222d41ac846103e613843ad88b907ee127c22888a90a050a3e0d881ab06da0f4411681c30d5e0bfc14789850699070e02e81c303ce01740e185410b020aec16b88b303e61d6c54a84c085af0b5c54a87c685af15042bb85311162030416b41c38d5e13cc17f81c307690bfe06085b103661b82116c1ab045a11cc0f388ad06960cbc17f44738dbe11cc19780c10b8108b61e8836d035606c423b81e7036206ac1b683d108ee15042c082bb0af2149c45a88ad03e21ebc0f9875b07ee08b44598a51115615cc260c4d9116108b606085f500f2286c17688b1045a25d4455447788da017436f86e70d5e07ec27984c1080219941fb84770dca0ed411786dd0ae60d3223bc493058e0dc436e43d180ba0f42239ca230dbd0d1e14d836306d2259a0d8c1b101610ac6044853a8363156c02e83d103560db423682b1130a0d1c33281e7031a07ec3768517183610142bb86eb0a0a0fc40d880f9039603ac0bf830313310d1e1b682b1035626142fa86af03e61d6c185807510f222ba185c1cb0a510b5e2fa830b115d0ac616b834d05620b5e058805d07a20db41a3853303ce079436f86ed0dce0b5c0fd847306e2272c36e86eb06ae11da299c8b5115a1abc5598ac303e622ac4ba875a8a1710140ee44778932118c259821907e21dda1a3c0b1068e2acc0f382d6868f01741e8836d08da0d1c0fd866503ce130428586df0dda1b9c20283b506e21bac36e849707b70d6c2af434786da11b424585790a4e06ac45686af116207cc50d84bf0eb617d403a834687a322fc0f386f086db0f6c40b42ff818217d216bc4770dbd0ade22681a681ab1d74215405d8aa20f4402e40cf81aa04ea02ec05d01630bfc45e405d819e0adc02e81e70f8d01762a880b1152a017215bc0cf0aa202c435786e303872a5433240cf83560db4067863d03860ada067c0cf069a0db2067c36d07b6079c0d580b1019e26141b688710dca16c416b86e087b7079c34d436d8d5e0c1406788b3035602c44c285f5066a0db445740cf87b602c4230855106b2033c33243db816211842a88359019e0f6a05bc2b7016d069619d81a488f30514051893485af11e41b082d7181a14cc29b866317ae19941c1838104e61bac2a786e88aa311ec2a8455b869a0ac22a9c1d50865106620c817a8aa32a741e9429188b2023a147c6ef0b620cd437240f382162a2c17082df01e62fd2146cb11167a05245a3428b851e0a44146828b163d0a465ca829116410a3e5918ba3051e2e5a2a7c3f103e902de05b875a8a73290c3ee451988aa116435544ed80fa287a275c5dd034d11de23b86ee89a707b437244cb8ab2154222ec1ed0dbd0fd61fe87f680fb01f403c85d686db0d842c941bb91fa) (ReplayFast.packedGroup 6 0x122c2bc854900d620c4416854d106e0f1c41688331476122c2bf820d08aa20e2035c073091228ec245857906821524035837103b60f1c2b180e313f605de484854d1231038e303854d0c1901ae03984891476122c2bc83410afe12ec106854901c623cc484891b0a9a0e1c48c8475033203c41e6891f1196100c03583af16ca098c0938adc81c701cc51d848b0aee14c42bf820d01c6181c307860505a605061c3858704960ecc0d6887481c701cc51d848b0aee15e4298857f041a149c04b80e302820b4c15c88750da628ec2458579070e092c33188928283243448881b311e1038e1e68097091615dc29885790a92038c43a814111f2153449441418496158a071c90b121a23c41c1848f080210240d0891280d70e1c07e8441080613dc46580c9028201ac0bb84ff01c5139e2bb85791222091c49644b98aee15e44868929048e246a256c1ed03c21a5a242c1e90f4d11d63e581f10d9903f61c3840b01f911ce07c884a88ab06cc1e6883c887703b407c430382b6057c5ec8302885b276c32a8a0911c107e629885050daa16f43968713012e092c186843f087607e4410851b0e690e4e2568434831b1a9c34e81b30d4501ce04c8073079a030c1c9807303020fdc0c68469091615e42a48489038611543d486ad0f4a1e9c3d1838314ba2084216879e88ab1224039839303b60634234848b0aee1414347845501b6173c33787bb10061f3450485da88ab06041fb815f0a5e12dc02f442d858e285a1c9c0730186007e1ac801e80e7122403981db07260634234868f0dae03b4245857f041a1a2407cc3870882100c27b812b076205cc0ac80f9060501ce1c980ed031a12240398343078208d411e8a9114e60be40628127000a13421e0c53f1526222422b85f080e703b41fd846106b22fec24383c1046a08f41d08a9114e6115417b8073018a116c0938004878314fc549808b15150e4e0c684d4870b220443e887f0366219a194c4590cd908be194822e8433126410c434b83ca159210bc497155501ce10b8072852b01744c7422585be258a01dc163007506ce23a89fe835308941c2839a831b034c0c6800b0912076c1a08b33078e155c27d81c3092215e42a4854d0d950636069867d01a60eac1e3868f119a06a40c684910af215242bf83c708c20d641e481b2835312442bc85490aee07a40f88a3b0d9a16542cb86d10d3216bc2168383049e062c0d4858883671f4c1a58a5d0e0e0ff45fd850b0fa9034e1b881cb0372034a0d8c53b06520c7437f40d381a60dc401189850d55034e0118371130a139c0118371052a00441c98985039612241e380eb0a52138c0bf80c101a606c422c833d047e0f0405540238046063c2428371039606ca011c37100460c4423981cb0971139e1e384f3099e139c0274519806a01c2273c48907320a9c0d844cf8c4e1acc0f28668897312e40f981e50b5a1a5c4fd86b4897312e40f385c50ebe27ec3a444b98cbe19ac4fd85a680470dc425c8a9d004512e60e581b9890a063c0d9c1070371008e239804f041e122c2bc85490046036c078824f09e5008e1b88473039603140c48023078e13ca011c20f08e6013c1b881cb0756173c01181f303ca0f24362860b0711013e25c81f303ca1afa011c20f091615e42ac8577097215a41c1804f00460d9c0d9874903ce197a0d9c1b303ce16742e2868b0ebd06ce330866b0b4e06cc33b44b98ece079c339447386e210e60bf81cb0a5203ac373807107eb072c294808b02fe1b7c363437180a20dc404c81d109120f1c07581c504a613c419581ba856721dc23982b286e3026402881d109120f1c07581c504a601bc27881b503760a9e34f84390e7509261fa81ed03c216b2028c09900a218fc12442478706091a124c3ab00a20f1c0e2818d0492122c2bc8489036a13c42a181b0831b092424585770a6215e42ac8549036a01bc2a5824f009e0e0c1118023054e0acc1b883f5087a255c43c84cf031910f640a81e70d310fd62d781e70be50dc636781e711390ace43b8898854f07b40f086b90d2e1ad42d68957140a133c43c405180a20262123c2d31506091a0eec1dd157a07f619b860883bb07ac0f685a7064a19aa028c46300a207f41fa81dc83fb07f415381e710ee0c942d742a78be60c9444c41fd83da07842d683250d6907760e283c703ba06d40fe824988d611b451d81e1103507f6088837109e107761e481c5078e139c03781b503562f7408882c104520acc2b4827510c9044621e889503ce1b22037c06f014f228c0f386d480a3071410783c7091206d40fe805109e21a7c0d84051838a0f1c24481b1014e0f1c0da80eb079201441fe8bdd038a07f4107848b0afe077420085790ab215a4111835908c61b740888123015a04ac218827300a60a9c1ba808f089614620fec06f0c2224ec451891d036620ea028c3c7038a122402881c3014f0cdc19088770bf101be0f681e10d7d01465ee8359078e06d40e2820f01d6122403781a71516088c2b481b100a207f2037c1c5041e122c2bc8549078e01d403780a683fb10f4482405188ae1134245857f097615e417e82290a3e0b040fe8297080209240288a39078901be5ee83c7036a0714244806f14ba070a037c43d120e01bc417443d83da078435840a7841e122c2bb85050af2152424481c3087a029c518443d8e56)))) (q (q (q (ReplayFast.packedGroup 6 0x14a4075818107c6021453e400980122464040890b08da0c5c24585790a4e0bac03a8095000a03e41a64009813211b424685790ab215fc2818081012a118c071800907fa1fdc06e85630d3e02e448840dd8446056a05cc50b1225020604a80e3000a0cec044835902d604cc158846d04460b7c1688089091a140c2bc86d1124602e411c8081069a03a454640b98a6e0bf4481827501722f9a04ac14708da12342bc8549060a0e0c06f80dd012a1f220adc3fd0302107c163839281bb11b406e848c81bf149c23680df0f960bac3e4414781c6001433e88cd08da12342bc854906b20cec182850314ba088c383810d07fa1144297412f8a4e03d42b780cb044601d417684f081c7026415980e301ca11b409780f5122e122c2bc8527028e133422b84f107a222220a3c917091615e4293807505d613c20a0c457099904be00280890207026407dc4db01ea0f042668a77047a29ca071c46d01ca245c07d848b0af21524081857f041a038c2b184e703660dc425c410382ee23ca071c0fb01ca11b448b848b0aee14c42bf820d0206249c47b890b01522a1407189288207122c2bb8579048e13c207dc46d01ca00140448917020603ec1a64103800a03f604480f881f7122c2bc85490706140c0a3822301b62a2c1ae81ab14ba044207cc1d10a51039635687ac81c70d94209892e81bf062c0f88367142a1b2a06ec5790a92066c127409b846629ca04ac54d0f89002653385270012242c48c88f711a6240a004c5270a92002415383dc80a30ca4068400580a200142f281ed0b5500160028337045a014602881dd0009014604a8051000a07b4066409580a200140fe860480a30144002832f066e117402886290009014606e8005066e026c231846d06b2037c0f0848d0aee2f8c04a83fb17f6014400f88bb117e18cc45b40df800a0cdc19288f281bb001419a833709a6001419a833711e903362da83210b61026e2ea8005066e233204ac005066e158a039c49906a62932035c5e1102218e2033c417175500f623680398d3e017200dc4951499002647f8a5d11e100160398005001221742f6886b097a1a92004c00500361e3c00d800900a211a4002848b0aee14c403984fd00721584234848b0aee14c42828097141221d445c824b085900e60288a5f126221d412588fa8037001400d891d03c2234200dc073000a00240288469091615dc282801b01e200f42448341007218440f085fe80730b4c09f848b0aee14c40cc809710ea27ec091812702322b5c59f8b4b1686019c00e8163019a145427281c91862131404d824b007100f631b890f135e2824464401b801201440028073003600f44ed896d13aa08ac2aa403d80e600140048051003611a424585790a4e00f431189cf0c9d00f603980050012014400d8469091615dc2bc8527057207e4375401b88d2122c2bb85310a0a15fc10689b90c6e26bc4ae89bd0cba092c4fb843f061e100425181a1138900263de80058036177400280e300a211a4245857f041a15e42ac8527003601cc1fd83cd007a03f4035886d001221a2035c06b0bd60ae40c6406b91a60b4c1fd8463070e20840d985870812214c0c4888f099a1fdc03a84e910f500f6424884b001313dc5208173025624ca002c06b01c60144234848b0afe08342bc8549003601cc07280050ac600242a6855a801311a424585770a6215fc10685790a92179c2cf85a110ae216442d874f0b9e0e0c0d488210496037c06e840b076600f4277800905b6025418640e588d2158c1c2869f01f9001607585270a92118c244834107ee0604181815f024e001407280f90a9a17a443382b90d4103e61fb885914ba0e744288401075210d2072c84900ba211c5408409109d038e00d8073091201ac0ed84910afe12ec07183c7079a039407d80f90a2612442bf820d0366121207cc8490e9a05d442540e5878e11a41e68399092215fc10680ed07f6039443680f910d10396248857f041a11a4097848906822d9409f8303024a04545778b6d003a031c07284e51862040c384838708162082097c473109103f6421885710b6149442f40e380d612442bc854900e6006c2b180e30a9a1e942f4828910cd01f65ec8128803701ac0bc807d00a203f400d40a985a611b40a0401b97be15fc10681e103d6006c054857303661d9200dc77f0b8e1dec00d878281fb01ac0f6807301fa05e403e8051035a2f7c2bc852703d20fec07884890682049c091811902b604bc09582d90e2a110426042d9812e09220f4c0f1019627f42b741ad80fa01440bc84d480fb05e407e806b17be15fc25d820d08da01cc244834103b601f41e3800b166617842dd81750876170a03ec07301fa11b4244834103b601f20bcc3cd02f203f423685630d3e0d320bcc17908c603f40358bdf08da01cc244834101d60fdc0c0815f079a12dc00281ad07c6030a0d6c5790a4e07b42b1869f0e1e234c16c417981fa11b403984890682076c1e6807d8016180c599869f00fa13b433f412f833204fc1fd893302562cfc5a58b4315ae031c0b1851500ce139417d8c310a02026c220817881fb01cc27840fb90da21a40ba875081c707a43d040a983d607843af401b812e2f7c2bb85051412160426e857f09760834236838701fa05d4220840311960ec407d812f09f221e405484c70036208a035ca3b00e6) (ReplayFast.packedGroup 6 0x25cc4c340fd95be096c57040e581ca09a41318b7081cb2abc5ba40dd905605e2068c26904be2d6a05ec5d106461e4a01dc0330002072c01d40b18052011c04580ca807700ec090805185ca032a01dc98507ea00ec02880b104ae0dec05e40cf880a1472058c35900be12cc1bd80fd15de2e7c1ff825f053e2e62028c03b06b2017c259805101fa2bbc5d383d304c602f45cf405180760d6402f84b3130a0fd40288007016a02c415483ff078e095a058c3590bb2307c0854051874601441ff4007800e04cc2c28aec80a30bdc11880508077261401d80a381460ccc18d86428147192c19189d281070d742ec863502d608c4041832914a901960328aed04c22baa032c2650b1500ee05181cb130a0d0c03283ab130a02f45cf80b115de12dc090811b024a2c945b28b6d170e031c01d853c817b26141fa8a99016a0eec1df8ba517560f5c5bd84630bb2033a058ca9904c6097c5d380b11731028e0e580a281630b2414f8428814712544c2834302ee0b3c5d389a7058a0d7446e855f027204b43ca4001839e0004188857515490006051800101460f2c0c68417130a0374058882b017a1b840f388ae817b073c5a88bad04ae0c245d040b19306267c312884b12de084445d40a3839e261419c8a9901c900060e780a3154a02f45fb8a9908fa105c0908bab021e0474577815b02822db45c3800117de2e7a051c0a308f6073c4c283cb07ea105c05882cf027203445c88b5d16fe2ea40ef82c5119d0346202840313bd02c60e783cb04160b3c12b83cb039e047409280cb05ee02c400340a3930a0fd42c9898507ea0f2c0e782570272037405185bf03ce1802058c24b0bf502a600b80d0814702a404b8b47169a092c05140a9904e221c51b87568147238c3cb4033817602a41888631154a073c05e8bf7089a11f418c80d1082e00cc046801304aa0484058899316a22e8457883070146186a058c0b102ea2bc2058c405137e102418a89dc815302a405881cb028602a41a08065078e06e45a78189029626cc04b88608313062431d41438396050a0a5c18b012e052a0c5c6a90342220a0a5c717034227620a1c0a9153a0d041e980f1098601c40078035004e0954074c14b173102a61e580a908f6062c0e780dd082e20ac5a8882b039e0f3c07481a50286025c33288ae82871d340a18846834b18842e38a4f0c3d066e30c8843012e254a054c47b0152062a0c4c1890b6a079c2fc418985a61cec26c40a987960f3c0e780e9031202a40d283cf05a61cec27940a981520c7a0c4c1cf01d20f2c06e819b031206ac04b81a88313105c0c489c116a10696279854d0a8e080c0d087110cd62a6c35a41a180f20682054c2d30e7602a42e6864d034a17f20d5c8c503ce1bfa0d4c85b10321d3c0d981a589962a6a0cdc5f703ce16ca0c5c0dd03161894376884b12de257c2908079012e0b9a0c5c47b01ba062c0cd87150c8201e41e789d7034308ac509854c833703740c581cf03360684353809707961cdc20b85230e5d068606e818b03361484295820d07960f3c169873b13e227bc2388a2483370b4c1e7873b0ca106361e7805c831726c44e48639039e217c04b83cb0313105c4df8b5082f3264c4cf417797ee19644f1854514ae22320bac26b04ca2e6c5f78ba08283056c5d382c9053e0a741a741338ae2096c5744067814e1ef2032c06500cd029e05381410265051e4cd89c3062a27820a0c14101f703ec39941418282051a0adcb990242095c0a5caef04be2e7a0a3c1cd03b211340688aa5023a29120a0c1cd015e15f2099c0f9014d03f61d283a30522031207dc1e711cd03e621c804e81eb15bc07a80f78a32032a074c17f061603ac373807081cf20944ce40e5839e02f422680d108962a941ac808f010612cc1d383f501ce19d411883fe81bb073c53f818f08fe052a05cc079070225c2054c6510366193204dc05d0fcd025602c85de8113002407a856f018a021404d4005800a01be256843c800b0014037400981ea0ff40d3800908ae203a004c0f5034e2a3422b80f6800b001406e80b90152002418880e5006f13c418b82b28013001400480dd017202a401b81ed03c213c418b86b4806f0254188846d0112166411185030a2e0c4443982e108b21144225859908c62a5c0748036812b0c4424480950626039604482370b31025604a81ed03610256188846d091a15dc5f18089012a1662054c009017202a40f681eb150e0c8433540a9800a002406e80b901f203ec0f0837101ca07b405440fb811203ea07cc0dd01720c442368009091a15e42a4800501f204cc0f681e10d660c5c07e86f28267022454b813301b6141a07ec73f0e1d03e605c80dd001200140f680fd036102060e8808108a6138a05cc0f901ba050404c846d017102a6236848d0aee14c42bf820d0d6a1abc05486bc828306d4236848d0aee15e42788247056502e624685790a4e03d427882b301723012099c089147a1164228844b06b20cec09986c10a2d03e606e8005011203e404c40df81be0c5c19587d8825f14e419883211001039645683211189038e161878c81bf1fc419087d6812b088c2818095145e274204ac321012903761558008812b260451982948013038c00480e5012a0014236848d0af2299c04c81d1025d02e6175822300ea05044444095834a0012040c46307ee)) (q (ReplayFast.packedGroup 6 0x115c2268459009610ac10d8728809708fc07c80f68053032c2948075004e03ac12984e303220004077809500fe03a40dd80f5005203ac0c080ef09c6064429480850096042405540f5800218542e486bb01ea0014115808505da012c15a8581148d03a606584e3012a000401380ef032201fc07582530a5201d40dd80af01d200a6002833d062600a45df40e98002009c06580eb04a614a4077809509c6114c2af83fd0022115c22c8085103e0b3c07b81bf054a057c03a81bb015e0494189833d01f902be30a85c90d7603d411582ed0a560ad41038581091610dc1cd4095804e032c075825309c60644294800101de043400280950b9208fc0dd82c9015e02d605a80e9137502be5d880af028d043606580eb07e204340c0874102be0f2403ec02500f9043601380ef01960044075825309c6115c1f8845309660d7c13f810108b203ac11f80f7843e088207ac5c906561aea077c0ef0a2101fe13c807e81d3089c11589a8816b08a411589a080e30ddc2594065911a025c4f14027804e0004074846300ca02d406584e301d614a407a845300e203dc551802d037604343188b8c821b13242e48005066e0fc40868379055904165dd8b8307ae2f0205ac065000203a423183110196138c075852901ea1164229844d00e203dc03a800f005a0dec1bb80b1093e157c0b28187050e001405a83cb04aa041401986150b360e0427889710221043630a85c909e2042e5618110820b0a2c0ad40a3893211da032c00101d2118c1ac80cb09c603ac294845908a611340c8808b002e0414051810d1562084c55181bb049a02c41f2811502161324032410b80ca172419b8a6f00dd0416065852909c6114c22c800101d20d6419c82f706f605942af84b311be0fc400282830169019603280fd977a2be41318bb881d3000406140e789ae054a051c45708b215ec05140e5892e10a2068caf904be2ee2065c001013102e609b80d2816b0a2c46181e70df9021e1cb8104808f12fc38e4029939a27b4043836113c9009e0148047004e032a058c15902be0fc446a4033816200cc12f8269176d02c65d88af304c62eba054c5c1065a0cdc38640a78ada2a9a051c10d093a0542000c1cb0001023e04b8144811b189430b82c30c3900ee22c82df002e069a019caf504b62bda000c033130a02c4250800100662614231803b0b4a023404785750a7e29fc06280cb089a064410982f90af629941e980a704160f4c472849702e6045409b83c5157610041f3837d014629bc054820f091615fc2b3838881531aa40f38828814f0fc40bf842b077a04a2047c2f70af9023601d80330aea032c17b8aa48107019407e405181d21924160862a8077000401980a7007629fc062883508b2070c1e980510106023c08682c9093a099c05a83bb085501464c280bf068500ee053803308c603ac078803b07a6176404680510106023c0cf82c902160392046c033130a03c4231834306f60d6405c819f0119029e000849700660f2c1e781310aea03140658aa508b2115c0c8808b05ea0ce416480a9041625fc1a78157026e095c110800704fe2a8402e812d0291000605f8000804729840688022811b042c00381c280c7190c32383690cb500ee1e9810f028100060198001018a032c229803b011a0be403184b2811b000453f80c500760234552845708b200cc086849d02a2070c22982e3130a0b2c051850c811b00cc06580c508a626141a182f5069e018e217820a807700cc00080c50322032c04580e70152114c01d857b05f208c416b403b8002029c5528033130a028c06284590c6a0b24086849d08ae054453f808c80471d8456940018942008c00080628047039c019898500460f2c09c8033130a0f2c05180230075028e051814c821702d4029813281cf00cc4c283f4814f00cc4c283430003122401982050002029a06ec0dd01cd02a653980a881d30afc162862c8173298c08540a38c7e028a028ca63022d00ee102803b014d00ce01981cb00a20484019408584f60042031c0f107a501262d180e8807f0fc44cc403388de072c05d8033030a05fc08e8a7f09d603dc06280cb106a116422b813700e2003c016816902d604241e98aa506220cfc10b837b08f60ddc06981650092001c550815b02860a2c1ef828d0336018c042803f035e211c42480b90d3505ae0c283cb0682070c13382cf042e0b320b4c0b504b204120adc84112a222ac3228951128e0da44a2414b906a29941e14149964e2d9c0a48b7c81cb099c0724147934e26ac4e3832713d50026004824d0a9d050e2fa81e70b6103f65cf858d15dd03e61f883e104f60572072c5630271034e20e81a2811b14340e14035806a0912019c1cb04160614019406396be2c5c0a48b6a807f2e4458e8b8b15ce2e2403183ad007d02160b4816f02da2e12027ca69028d00ce019804f01f1019e07280fc809f019c0e580cb006602bc552808d009e072c0bf8084811b050c07d4067840a00cc078814300cd004e009800f011900ce0198489029618c40a180d30396064c5ff844d02b5052e0e6814b018a113420680330912030418980d302b705c4523857f0976082c0b9817f0bf60e242018424829703c401981438912034c1e94141831e288209cc6ef03e61e12042c0cb010a022402c854e82670efc0db40fd81fa2b8a096c3470536) (ReplayFast.packedGroup 6 0xb24244833d106a001c0488223005e004c53a8123174e027c01d40138afe08242bc852707e6170c1768012801f0304007402380420fb402b40218012117c1f68aa9079a0f1c003851b08d2122c2bf84bb004227a41a587b9084626b4333402183e2175a00dcb6516da2e9c1008aee802f001c46b40138f121e1c3bc84070f1500261f68835071609046018009026e052a008c32b0f3100361f580d6800f003400080070a660042003c47b000d003e1a08482801b074c003c007000200d2004c00f001a04dc1408154800f032c00081c5000a0fc400980090722120420a8007022a0352003c0cb01d600040e2800507e200241e38013079212240e18017018a14a420a81f5072212040af8299006200b4539821b078a046c0034017819600040e2800507e2004c00483910902105408c80d48013002400b80cb0002071400283f10026125407584630822060421a83a902bd002606580090302005a004c009019600040e2800507e203ac0af807d0041002600080cb038a0744004807500de092443c82b280130004004801b006e008a00dc1d10196006c01980eb034e116425481168037032c07581a708ae00040e2800507e2004c00b801b08220d542b68100802f12241e98009819600040e28005002612540138009046608ec53984e30246153c15284d08013032c07581c50026002400b80c5089a05c200bc00101960714002802703a2048c0108135002e29e2004c0cb0002071400280270a52048c004403b80a2023200bc235002d00a65388317065625ba00fca2904f9004e00f83cd0025007e0008099000200ec00980950022074c2e48005092e01b40e884c900e6007c1ed86bb03760cb403c802911b100ee0098095000200440e881d308c6032c075818107ee057c00f84b709e206ec0da8249016608ac19683e3047e01c45d940138022074c000805b000a010c000801103a6016c00280450026000400881d300b600142e4806700960fec01d80650a1e163c2ac8123126604ac52080588077001401d4067878e004a032c00503da1cc2031c38b01b2052a02dc00100260fb4013806300b6040a031c0010022004c1e3812307160fb401380990a9e137c553405b892e118c17c849e80970014025403b8076229a02cc1e111cd011647681e1128100d601a81e10077079c36c40358d8607b4453403386b203ca009c01103a6004c1e9402187e224ca00ac3ef01c9004e0088127012a004408f8119004200cc009841b0076069c226845700cd004e0008011023e00840e980650b9202cc04a803306b206ec009811902460eac0e8846307aa2a2c177806300fe10041dc84af0b92016c2108059008a005401a886f094e14742c882c10602230c42a80810c5d01fe15b839100cf0dac1e240658022004c019811f0042025401d8063002200040e98311092215fc25d80050722047c0dd8119034e11341b583c508022f7428f811080c7089411c89b480770d6454540338022074c0e883410025008e278810b0369008600980110232047c04a800103a607440ce834105ee06ec01180050b9202cc01d8033057a008400a803510de033c49c403b876e0efc1784023892e0e4417883bf0376125c17b846301320fc41ba8067004600cc0d7806e806b019432c402196a62b3c12f8b54802b279404b865a8027004408c811f0246025400081d303a2004c54b81bb00fe005411f8085076e0eec1df8021000a02d459a8bb315e62ed4052809c804302641f880d4802b069c00a8099088a02b200ac1bb00fe0fbc04c815f00aa29cc00a881f0776021200ac2a104260222009c0110232047c04a81d103a600040ce80130376008401a80050b9200ec00a8351016100ee000801103a6074404a811f023206740918013004200d400285c90166039c07d853f0376022c2318133010a088c1798a6500c609dc46f803b027a14b201dc13b020a11e405e4035848602ac24b835908c600ec00b808f04ee0854043810107e204da010c1bb011614fc23180af000a17240598395006a00540108251010a0a7c1bc4021816602c4179827708b60efc01080fc8163094404240af872200d4055c0d9026a026204bc0971121018e32b86590ca6196c2f7806309490086010809d0646278c4f2840513c1027632b8659080a196a01ac03b1562005a009c1bb00fe00d4042801304a10256008800103a2030a025c04b0ed501165a08145008a2d2201ac0130069023e0458550810b023c04280d0811f2ebc57982651765022631880fc810b09ac12e8af480ff01b435d807f015d020650489a280ff01e42644059907e184c3ba808f1241012e0f281eb114d010e49e81e111d500a629386150d7628ac25f8901118207dc4d2402781e220d2010c02104c209b45824021961209945e64011804e03bc06584e308ae00841e683c707f615bc0088215154e03bc075808907f6057427181910279008606580eb00422a8c01382d501950086065802909c6114c1ed80290196009c04080cb0a5201d401380eb04a6000411f81bb015e012c00280b507a6138c0c8844d08a6116429480eb01de027423181990756010c0108b688087237c0584021827e016409e8b291702008406480e109ca072461884c50962010c5b7811315e5012e01380cb01d6094c29484e301de00441e983f10096237c0af404b87e2))) (q (q (ReplayFast.packedGroup 6 0x342ac8399055e04ac21882730ac61534008805305c500460f888e8801f000c0108c1b0afe00341fe850b0aee2f8c007801900220bfc348401187fa060c54a839d08120f2400840199836000c2bc85490732158c2a689250d05003e0018021183615fc00683fd0a1627a41fe8183058e00ea001c0070f7a001c00780190046119c10283990ac6000c0f881e70f6e1ee41b185090f7d000e1cc856308ce009c00183630a1227a2013c68703c61ada007c56b0032008c00683ef092e060c2148c1b0aee2f8c2bc8527005607c40f18027001e231c019402b983615dc5f185790a4e12243f2802b006620143ee822b0fe900ae3ed85430fe5003e381800f0dc9009e38c86e30e020cc42a1401980320032011c00d092e0fbc21480190732158c0608022804b1adc00786b28047306c2bc802303c623a41b685428047119c01181f100ee23a4017888b0f6d008e233867b0d6e1acc50585ac803b002c01540198432110c13e400d87320032008c7210d461c6c00e86bc801b001c006400f84560042006c00f001a008a007c02d001b003c0f88019001a036c51f848d0af215241cf82290135003e00680db004a002c236800e804b19e4236800d01b6003e007848c8033003406d8c1b001f15e42a4839f0452158a006c00711ae002400c8007001a154c2b5400d801e02fc004800d0b6e0172006c025001a0f2405f80070f7227a401381e303e2038c3584027800e009c5ef802b8f36079c33c4025800e011a006c00d0aa60082006c007017e00343dc8335008600ba006c00f017e003400387b913d20094232848b0b020aec01381e303e20dcc35840278b020aec0038373005900964f4802703c607c424886b1004a15fa013c5cb091615fc016802589762a3a006c02102fe003c00380bf0012017400684910f7a15e41c1854909ea00b4011c1e300450036165800c8033001c0de400f801e001c00481bc801f006400780250662280c0154025803202fc00380a08033003c01b8331063a2514026800f006e0c74198801902fe009c1888031001201040ea8563020e04a40738025007e25bc4b28349146901360048489004e0f4a020c00f006e0cd4021802a806f00ac05f820503e2000a015c00f017e001c0974027801e006405f8a1103aa18fa00cc019001f003c022800f000e004e34a81e70f85003e05f82050026078c0f8871f001e1ac42a0858105760dcc015400f817e081400981f10e3e07bc2a0857717c600c40c2800f0cce0fdc54a80330de9004e003802d002615042c082bb000e02fc01583730f71004e2a0857717c600c400380bf030a003c00987eb07ee00da007c5410b020aec2bf82090af20bf42a48007017e00240078a11038e1ee40138562801f15042c082bb0afe08242bc82fd0a92001c05f8205001e009c05b4037952a00da018c0090062010405f8031040a078c0f8871f124a08bc3584031817e001c24487e5001200c440588130fda1f7c2a082bf0ee100c600380bf0061012e342846b0e0a037c24585790a8623a2023c63d0ad5003e007871e808b07c40f186c4808707c449b404183c6138201dc49308020e7201bc7e90067160c50c83b4806300b4474822f0f7100be2d481e70ba500b634081e70f61009e36d833106de0afc1148a5d06c60d94149804104dd008e0f886b08013005c004817f0043001c2b540098416071c004401d83f6279a005c1f103c61a5a004c017040a001c1cc8489001204fc1fd899913ea0f1c0bf802517b204a40ea83cd0042002c01682c9103a0d14013802300d62b2c59b8b2f16622cb4034801d018e058c10e817c805b008400b800907f62664012817f078e27d45ec83cd02520754003845f014600b4035807b0aba122c2bc8527005e07c4023870a805f1ff425f8808805b001c00b800907f626644fa83c702fe00945ec8021004e04a40ea812b091200b45358441005e07c4054828e805f1c943fc402d800e00241e3801713ea04ac0bf83fb133200945ec812903aa008422f80a3004e12442bc8527005a1ef422085bb0ff212fc403402180420f34015c00713d1008600b8009078e27d401080070056008e0958023025600b60f181f111b6110435e40238f7a1104011880d01c61fba015c01700120fec4cc8027849a20d2010c3fb08be024c0518497050a014a009c0130d0100261e68009002e006600380190041008e3f083311019006600c80b701820cdc066401983e60304536400f83e607c43a14009800e01341e38009002e001c234848b0af215fc2ac820d0976003c05b80190046009c0f7866b0ce206cc33940278f7a14d4346402383e607c43de85350e89003e2348205016e003c00cc013145a1a02009c1f303fd003e245857f097608242bc82fd02c20b041388427052e00640b3814f01fe07c43de88cb0e8900261c58835078e0f3424b800708be12240048487001e004c0118313148e15e42938c030482088c0cb845b05a20ba4267402387da0e2c24b845f05ba10840694013879a002441a83c707da0e2c053400f879a0fb41c58009106a003c12083c70171003e22f849707da024a004c3cd0912003c18880130626120c0044013801e004c00380218f720cc405b401387da117c554400f8046122400b8835079a00841e382410212003c6018007032e04dc031802b01760f1c234848b079a) (ReplayFast.packedGroup 4 0x3c19e4005878e00541c6825507420e2c224845706fe0f3c1e6801307f6117c00c801b082e001449f849f00220d5c151831317a22f245e78bd304b604b2002c40f082e001424685790afe156425d801d17560c4c027802906b6003200ec1190381006e1e38015071611241e6841880330054224840102f60f1c00a838d04aa0e841c583cd01ba006409281230091006607683fb02be0f1c00a838b079a03741c682550742112400983fb08be0154255801907d2099a00cc127023606542198004802b03b400983fb08be222400a849f054a057a00ac45f07f6004c0768889003212d41e3849f053a2fbc08a812301da04941e7813f0732005200cc0130021005619e83130106006a009c3fb08a2125c223844f08a61264076801300a6178c0af81250246017a009c45f02a2126c22d400d884600341ec401188be003e1fc8be8801b0af4139806080171a4c3e081f10d85000e00388d7000e0034005835d08c2000c2b583fd17f60114009400b8022003c00183990016249401e80448023003c1cc801d11d211b401c80030025003e3de800f00961ef4008846d00390046008800d073212342bc8527003e07c40f1802500b900460018044801f00540064003800e000c0108c1b0afe00341fe850b13d2003c60d85790a92000c12780db0042)) (q (ReplayFast.packedGroup 1 0xe003800b000a001c0de800711ae008431e8002800b00840768009002a003400283cf006900361c7838b027a27d2002c0130b720f3c009845f000a) (ReplayFast.packedGroup 0 0x170006075c21980010ad5)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17053 : (runProg 6 (evenMask 217) (s17053,get4 s17053 0) p17053).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h78 h79 h80 h84 h93 h100 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s17053 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5383 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1577 u15 15),(R Z5968 u77 77),(R Z1577 u15 15),(R Z1577 u15 15)⟩,Z2825,(R Z4823 u93 93)⟩,⟨⟨Z470,Z5496,Z470,Z470⟩,⟨(R (R Z1919 u69 69) u103 103),Z6468,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u121 Z3055 121),(R Z4941 u78 78)⟩,⟨⟨(R Z940 u20 20),Z5600,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2187,Z6864,Z2187,Z2187⟩,Z3547,(R Z5013 u78 78)⟩,⟨⟨(R u84 Z1221 84),(R Z5687 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2509 57),(R Z7652 u95 95),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3863,(R Z5254 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5425 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1706,(R Z6068 u95 95),Z1706,Z1706⟩,Z2878,(R Z4844 u100 100)⟩,⟨⟨Z550,(R Z5516 u93 93),Z550,Z550⟩,⟨Z1963,(R Z6580 u95 95),Z1963,Z1963⟩,Z3211,(R Z4960 u78 78)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z5623 u107 107),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2250,(R Z6995 u28 28),Z2250,Z2250⟩,Z3672,(R Z5037 u78 78)⟩,⟨⟨(R Z1336 u94 94),Z5715,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u116 Z2589 116),(R Z7753 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z4331,Z5317⟩⟩,⟨⟨⟨Z159,(R Z5443 u100 100),Z159,Z159⟩,⟨(R Z1760 u100 100),(R (R Z6224 u75 75) u111 111),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4873 u107 107)⟩,⟨⟨(R u80 Z803 80),(R Z5534 u93 93),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z2042,(R Z6708 u111 111),Z2042,Z2042⟩,Z3341,(R (R Z4976 u78 78) u93 93)⟩,⟨⟨Z1077,Z5652,Z1077,Z1077⟩,⟨(R (R Z2292 u100 100) u107 107),(R (R Z7218 u75 75) u95 95),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,Z3760,Z5198⟩,⟨⟨(R (R Z1393 u75 75) u95 95),Z5782,(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨(R u116 Z2649 116),(R Z7793 u95 95),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4749 u78 78),(R Z5338 u93 93)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),Z5471,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1823,Z6360,Z1823,Z1823⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4923 u78 78) u93 93)⟩,⟨⟨(R Z885 u20 20),(R Z5577 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u121 Z2119 121),Z6811,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3443,(R (R (R Z4993 u78 78) u100 100) u107 107)⟩,⟨⟨(R u7 Z1132 7),(R Z5670 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2402,Z7508,Z2402,Z2402⟩,Z3826,(R Z5227 u93 93)⟩,⟨⟨(R u62 (R u30 Z1504 30) 62),(R Z5812 u107 107),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,Z2761,Z4796,(R Z5358 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5394,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z1649 80),(R Z5992 u28 28),(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2836,(R Z4829 u107 107)⟩,⟨⟨Z482,Z5502,Z482,Z482⟩,⟨Z1924,Z6492,Z1924,Z1924⟩,Z3071,(R Z4945 u78 78)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5608 u107 107),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2207,Z6877,Z2207,Z2207⟩,Z3579,(R Z5017 u78 78)⟩,⟨⟨Z1235,(R Z5693 u100 100),Z1235,Z1235⟩,⟨(R u57 Z2524 57),(R (R Z7733 u28 28) u95 95),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3875,Z5270⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5429 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1724,(R Z6104 u75 75),Z1724,Z1724⟩,(R u116 Z2911 116),(R Z4848 u100 100)⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z5520 u93 93),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1972,(R Z6600 u95 95),Z1972,Z1972⟩,(R (R Z3234 u61 61) u64 64),(R Z4964 u78 78)⟩,⟨⟨(R u84 Z1017 84),Z5638,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2254,(R Z7001 u95 95),Z2254,Z2254⟩,Z3710,(R Z5041 u78 78)⟩,⟨⟨(R Z1340 u94 94),Z5741,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2611,(R Z7762 u28 28),Z2611,Z2611⟩,(R Z4735 u78 78),Z5323⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5449 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1765,(R Z6248 u77 77),Z1765,Z1765⟩,(R u121 Z2955 121),Z4886⟩,⟨⟨(R u1 Z817 1),(R Z5547 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z6738 u28 28),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z3357,(R Z4980 u78 78)⟩,⟨⟨Z1082,(R Z5657 u100 100),Z1082,Z1082⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7229 u75 75) u95 95),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3776,(R Z5208 u93 93)⟩,⟨⟨Z1430,Z5787,Z1430,Z1430⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7814,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z4774,Z5342⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z5476 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1831,Z6400,Z1831,Z1831⟩,(R u57 Z3020 57),(R Z4927 u78 78)⟩,⟨⟨Z895,(R Z5583 u93 93),Z895,Z895⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6840 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3491,(R (R Z4997 u78 78) u100 100)⟩,⟨⟨(R u7 Z1141 7),(R (R Z5674 u100 100) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2413,(R Z7531 u95 95),Z2413,Z2413⟩,Z3830,(R Z5232 u93 93)⟩,⟨⟨(R u62 (R u30 Z1513 30) 62),Z5837,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2771,Z4807,Z5365⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5402,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z1672 1),(R Z6020 u111 111),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2853,Z4834⟩,⟨⟨(R Z491 u78 78),Z5508,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1937,Z6512,Z1937,Z1937⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4949 u78 78)⟩,⟨⟨(R u84 Z1001 84),Z5614,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2242,(R (R Z6907 u28 28) u75 75),Z2242,Z2242⟩,Z3632,(R (R Z5024 u78 78) u107 107)⟩,⟨⟨(R u121 Z1270 121),(R Z5698 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2544 121),(R (R Z7740 u28 28) u95 95),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3883,(R Z5282 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5433,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1743,(R Z6188 u75 75),Z1743,Z1743⟩,Z2920,(R Z4859 u107 107)⟩,⟨⟨Z609,(R (R Z5524 u93 93) u100 100),Z609,Z609⟩,⟨(R u7 Z1990 7),Z6656,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3318,(R (R Z4968 u78 78) u93 93)⟩,⟨⟨Z1046,Z5643,Z1046,Z1046⟩,⟨Z2259,Z7124,Z2259,Z2259⟩,Z3716,(R Z5049 u78 78)⟩,⟨⟨(R Z1363 u28 28),(R Z5758 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2635 u52 52),(R Z7771 u95 95),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z4739 u78 78) u100 100),(R Z5329 u93 93)⟩⟩,⟨⟨⟨Z247,Z5454,Z247,Z247⟩,⟨(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R Z6268 u77 77),(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107)⟩,(R u121 Z2959 121),Z4891⟩,⟨⟨(R u65 Z843 65),(R (R Z5555 u93 93) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2083,(R Z6756 u75 75),Z2083,Z2083⟩,Z3384,(R Z4985 u78 78)⟩,⟨⟨Z1103,(R Z5662 u100 100),Z1103,Z1103⟩,⟨(R (R Z2344 u77 77) u111 111),(R (R Z7256 u28 28) u75 75),(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,Z3786,(R Z5213 u107 107)⟩,⟨⟨(R u84 Z1434 84),(R Z5796 u107 107),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7845,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z4782,Z5348⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z5480 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1844 u52 52),(R Z6416 u95 95),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u57 Z3030 57),(R Z4932 u78 78)⟩,⟨⟨(R u84 Z905 84),(R Z5588 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2166,(R Z6847 u28 28),Z2166,Z2166⟩,Z3501,(R (R Z5001 u78 78) u100 100)⟩,⟨⟨(R u7 Z1149 7),(R (R Z5678 u100 100) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z7605,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3839,Z5243⟩,⟨⟨(R u62 (R u30 Z1519 30) 62),Z5861,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R u126 Z2807 126),Z4812,(R Z5373 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5421 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z1695 65),Z6048,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2874 u87 87) u103 103),(R Z4839 u100 100)⟩,⟨⟨(R Z514 u15 15),(R (R Z5512 u93 93) u107 107),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1954,(R Z6556 u28 28),Z1954,Z1954⟩,(R u126 (R u121 Z3156 121) 126),(R Z4953 u78 78)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z5619 u107 107),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2246,Z6978,Z2246,Z2246⟩,Z3649,(R Z5029 u78 78)⟩,⟨⟨Z1288,(R Z5702 u100 100),Z1288,Z1288⟩,⟨Z2560,(R Z7744 u28 28),Z2560,Z2560⟩,(R Z4093 u78 78),Z5309⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5438,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1756,(R Z6204 u75 75),Z1756,Z1756⟩,(R u57 Z2940 57),Z4865⟩,⟨⟨(R u30 Z660 30),(R (R Z5528 u93 93) u100 100),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u7 Z1996 7),(R Z6680 u111 111),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3333,(R (R Z4972 u78 78) u93 93)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u93 93),Z5648,(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,⟨Z2280,(R Z7203 u75 75),Z2280,Z2280⟩,Z3738,(R Z5194 u93 93)⟩,⟨⟨(R Z1389 u95 95),Z5775,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u116 Z2644 116),(R Z7778 u95 95),(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R Z4745 u78 78),(R Z5333 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z5467,(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R Z6284 u77 77) u111 111),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R u121 Z2963 121),Z4901⟩,⟨⟨Z859,(R Z5565 u93 93),Z859,Z859⟩,⟨(R u57 Z2097 57),Z6794,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3425,(R Z4989 u78 78)⟩,⟨⟨(R Z1123 u94 94),(R Z5666 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u126 Z2386 126),(R Z7267 u75 75),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3803,(R Z5222 u93 93)⟩,⟨⟨Z1439,(R Z5805 u107 107),Z1439,Z1439⟩,(R (R Z2740 u54 54) u61 61),Z4789,(R (R Z5354 u100 100) u107 107)⟩⟩,⟨⟨⟨Z453,Z5490,Z453,Z453⟩,⟨Z1902,Z6448,Z1902,Z1902⟩,(R u57 Z3034 57),(R Z4937 u78 78)⟩,⟨⟨Z917,(R Z5593 u100 100),Z917,Z917⟩,⟨Z2180,(R Z6852 u95 95),Z2180,Z2180⟩,Z3521,(R Z5006 u78 78)⟩,⟨⟨(R Z1205 u20 20),(R Z5682 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u80 Z2495 80),(R Z7645 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3859,(R Z5248 u100 100)⟩,⟨⟨Z1560,Z5869,Z1560,Z1560⟩,(R u126 Z2815 126),(R (R Z4817 u93 93) u107 107),Z5377⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5384 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1578 u15 15),Z5976,(R Z1578 u15 15),(R Z1578 u15 15)⟩,Z2826,(R Z4825 u93 93)⟩,⟨⟨Z476,Z5497,Z476,Z476⟩,⟨(R (R Z1921 u69 69) u103 103),Z6472,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R u121 Z3057 121),(R Z4942 u78 78)⟩,⟨⟨(R Z941 u20 20),Z5602,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2188,Z6865,Z2188,Z2188⟩,Z3550,(R Z5014 u78 78)⟩,⟨⟨Z1223,(R Z5690 u100 100),Z1223,Z1223⟩,⟨(R u57 Z2512 57),(R Z7656 u95 95),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3864,(R Z5255 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5426 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1712,Z6076,Z1712,Z1712⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4845 u100 100)⟩,⟨⟨Z555,(R Z5517 u93 93),Z555,Z555⟩,⟨Z1965,(R Z6584 u95 95),Z1965,Z1965⟩,Z3231,(R Z4961 u78 78)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),Z5626,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z2251,(R Z6996 u28 28),Z2251,Z2251⟩,Z3677,(R Z5038 u78 78)⟩,⟨⟨(R Z1337 u94 94),(R Z5723 u107 107),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u116 Z2598 116),(R Z7754 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z4367,(R Z5318 u107 107)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5444 u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1761 u100 100),(R Z6232 u75 75),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u121 Z2952 121),(R Z4874 u107 107)⟩,⟨⟨(R u80 (R (R Z810 u72 72) u78 78) 80),(R Z5540 u93 93),(R u80 (R (R Z810 u72 72) u78 78) 80),(R u80 (R (R Z810 u72 72) u78 78) 80)⟩,⟨Z2044,Z6717,Z2044,Z2044⟩,Z3351,(R (R Z4977 u78 78) u93 93)⟩,⟨⟨(R u30 Z1078 30),(R Z5653 u100 100),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z7223 u75 75),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,Z3762,Z5201⟩,⟨⟨Z1421,Z5784,Z1421,Z1421⟩,⟨Z2658,Z7798,Z2658,Z2658⟩,Z4768,(R Z5339 u93 93)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5472,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1825,(R Z6364 u28 28),Z1825,Z1825⟩,(R u126 (R u121 Z2998 121) 126),(R Z4924 u78 78)⟩,⟨⟨(R Z886 u20 20),(R Z5578 u93 93),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u121 Z2126 121),Z6813,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3447,(R (R Z4994 u78 78) u100 100)⟩,⟨⟨(R u7 Z1135 7),(R Z5671 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2404,Z7518,Z2404,Z2404⟩,Z3827,(R Z5229 u93 93)⟩,⟨⟨(R u62 (R u30 Z1507 30) 62),(R Z5814 u107 107),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,Z2766,(R Z4799 u93 93),(R Z5360 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5397,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z5996 u95 95),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,Z2838,Z4830⟩,⟨⟨Z486,Z5505,Z486,Z486⟩,⟨Z1925,(R Z6496 u28 28),Z1925,Z1925⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4946 u78 78)⟩,⟨⟨(R u84 Z997 84),Z5611,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2212,(R Z6903 u75 75),Z2212,Z2212⟩,Z3609,(R Z5018 u78 78)⟩,⟨⟨(R u57 Z1239 57),(R Z5694 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2538 121),(R (R Z7734 u28 28) u95 95),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3880,Z5272⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5430 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1726,Z6124,Z1726,Z1726⟩,Z2914,Z4852⟩,⟨⟨(R u80 Z583 80),(R (R Z5521 u93 93) u100 100),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1973,Z6636,Z1973,Z1973⟩,(R (R Z3258 u111 111) u128 128),(R Z4965 u78 78)⟩,⟨⟨Z1023,Z5639,Z1023,Z1023⟩,⟨Z2256,(R (R Z7043 u28 28) u75 75),Z2256,Z2256⟩,Z3712,(R Z5043 u78 78)⟩,⟨⟨Z1341,Z5750,Z1341,Z1341⟩,⟨Z2613,(R Z7765 u28 28),Z2613,Z2613⟩,(R Z4736 u78 78),Z5324⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5451 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1773,(R Z6252 u77 77),Z1773,Z1773⟩,(R u121 Z2956 121),Z4887⟩,⟨⟨(R u1 Z823 1),(R Z5550 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6744,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,Z3373,(R Z4981 u78 78)⟩,⟨⟨(R u30 Z1087 30),(R Z5658 u100 100),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7244 u75 75),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3778,Z5209⟩,⟨⟨(R u84 Z1431 84),(R Z5792 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7823,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,(R Z4775 u107 107),(R Z5343 u107 107)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z5477 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1833,Z6404,Z1833,Z1833⟩,(R u57 Z3021 57),(R (R Z4928 u78 78) u107 107)⟩,⟨⟨(R u84 Z901 84),(R Z5584 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6841 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3495,(R (R Z4998 u78 78) u100 100)⟩,⟨⟨(R u7 Z1143 7),(R (R Z5675 u100 100) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2415,(R Z7568 u28 28),Z2415,Z2415⟩,Z3833,(R Z5233 u93 93)⟩,⟨⟨(R u62 (R u30 Z1515 30) 62),Z5850,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R u126 Z2800 126),Z4808,Z5366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5407,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z1689 65),Z6028,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2856,Z4836⟩,⟨⟨(R Z492 u78 78),(R (R Z5509 u93 93) u100 100),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6524 u111 111),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R Z3120 u128 128),(R Z4950 u78 78)⟩,⟨⟨(R u84 Z1002 84),Z5616,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2243,(R Z6920 u77 77),Z2243,Z2243⟩,Z3642,(R (R Z5025 u78 78) u107 107)⟩,⟨⟨(R u121 Z1271 121),(R Z5699 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2547 121),(R Z7741 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3885,(R Z5283 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5434 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1744,(R Z6192 u75 75),Z1744,Z1744⟩,(R u116 Z2923 116),Z4862⟩,⟨⟨(R Z621 u15 15),(R (R Z5525 u93 93) u100 100),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u7 Z1992 7),Z6660,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3319,(R (R Z4969 u78 78) u93 93)⟩,⟨⟨Z1049,Z5644,Z1049,Z1049⟩,⟨Z2260,(R Z7133 u28 28),Z2260,Z2260⟩,Z3718,(R Z5052 u78 78)⟩,⟨⟨(R Z1364 u28 28),(R Z5759 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2637 u52 52),(R Z7772 u95 95),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z4741 u78 78),(R Z5330 u93 93)⟩⟩,⟨⟨⟨Z268,Z5461,Z268,Z268⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z6272 u77 77),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R u121 Z2960 121),Z4892⟩,⟨⟨(R u65 Z849 65),(R (R Z5558 u93 93) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2086 57),(R Z6757 u75 75),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3385,(R Z4986 u78 78)⟩,⟨⟨Z1105,(R (R Z5663 u100 100) u107 107),Z1105,Z1105⟩,⟨(R u126 Z2377 126),(R (R Z7257 u75 75) u95 95),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3787,Z5216⟩,⟨⟨(R u84 Z1435 84),(R Z5800 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z7850 u111 111),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,(R Z4785 u93 93),Z5349⟩⟩,⟨⟨⟨(R u65 Z422 65),Z5481,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1871,Z6424,Z1871,Z1871⟩,(R u57 Z3031 57),(R Z4933 u78 78)⟩,⟨⟨Z907,(R (R Z5589 u100 100) u107 107),Z907,Z907⟩,⟨Z2171,(R Z6848 u95 95),Z2171,Z2171⟩,Z3505,(R (R Z5003 u78 78) u107 107)⟩,⟨⟨Z1182,(R (R Z5679 u100 100) u107 107),Z1182,Z1182⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z7607,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3840,Z5244⟩,⟨⟨(R u62 (R u30 Z1520 30) 62),Z5864,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R u126 Z2809 126),(R Z4813 u93 93),Z5374⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5422 u93 93) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z1698 65),Z6052,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2875 u87 87) u103 103),(R (R Z4840 u100 100) u107 107)⟩,⟨⟨(R Z519 u15 15),(R Z5513 u93 93),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1957,(R (R Z6560 u28 28) u111 111),Z1957,Z1957⟩,(R u126 Z3197 126),(R (R Z4954 u78 78) u100 100)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z5620 u107 107),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2247,Z6988,Z2247,Z2247⟩,Z3656,(R Z5031 u78 78)⟩,⟨⟨(R u30 Z1305 30),(R Z5703 u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7747 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R Z4095 u78 78),(R Z5313 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5439,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1757,(R Z6208 u75 75),Z1757,Z1757⟩,(R u57 Z2945 57),Z4866⟩,⟨⟨(R u80 (R u79 Z790 79) 80),(R (R Z5529 u93 93) u100 100),(R u80 (R u79 Z790 79) 80),(R u80 (R u79 Z790 79) 80)⟩,⟨(R u7 Z1997 7),Z6688,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3335,(R (R Z4973 u78 78) u93 93)⟩,⟨⟨(R (R Z1074 u69 69) u93 93),Z5649,(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨Z2281,(R Z7204 u75 75),Z2281,Z2281⟩,Z3739,Z5195⟩,⟨⟨(R (R Z1390 u75 75) u95 95),Z5777,(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,⟨(R u116 Z2645 116),(R Z7783 u95 95),(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4746 u78 78),(R Z5334 u93 93)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5468,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1819,(R Z6292 u77 77),Z1819,Z1819⟩,(R u121 Z2964 121),Z4903⟩,⟨⟨Z864,(R Z5568 u93 93),Z864,Z864⟩,⟨(R u57 Z2099 57),Z6795,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3428,(R Z4990 u78 78)⟩,⟨⟨(R Z1124 u94 94),(R Z5667 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u126 Z2388 126),(R Z7273 u75 75),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3805,(R (R Z5223 u93 93) u100 100)⟩,⟨⟨Z1443,(R Z5807 u107 107),Z1443,Z1443⟩,(R (R Z2741 u54 54) u61 61),Z4793,(R Z5355 u100 100)⟩⟩,⟨⟨⟨Z456,Z5491,Z456,Z456⟩,⟨Z1903,Z6452,Z1903,Z1903⟩,(R u121 Z3045 121),(R (R Z4938 u78 78) u93 93)⟩,⟨⟨Z932,(R Z5594 u100 100),Z932,Z932⟩,⟨Z2183,Z6856,Z2183,Z2183⟩,Z3524,(R Z5008 u78 78)⟩,⟨⟨Z1206,(R Z5683 u100 100),Z1206,Z1206⟩,⟨(R u80 Z2498 80),(R Z7648 u28 28),(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3860,(R (R Z5249 u100 100) u107 107)⟩,⟨⟨Z1566,Z5871,Z1566,Z1566⟩,(R u126 Z2816 126),(R Z4819 u93 93),Z5378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5390,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1606,Z5980,Z1606,Z1606⟩,Z2827,(R Z4826 u100 100)⟩,⟨⟨Z480,Z5498,Z480,Z480⟩,⟨(R Z1922 u69 69),Z6476,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u121 Z3059 121),(R (R Z4943 u78 78) u107 107)⟩,⟨⟨(R Z942 u20 20),Z5604,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2196,Z6868,Z2196,Z2196⟩,Z3572,(R Z5015 u78 78)⟩,⟨⟨(R u84 Z1226 84),(R Z5691 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2515 57),(R Z7659 u95 95),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3866,(R Z5256 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5427 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1715,(R Z6092 u111 111),Z1715,Z1715⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4846 u100 100)⟩,⟨⟨Z561,(R Z5518 u93 93),Z561,Z561⟩,⟨Z1968,(R Z6588 u95 95),Z1968,Z1968⟩,(R (R Z3232 u61 61) u64 64),(R Z4962 u78 78)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),Z5631,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2252,(R Z6997 u28 28),Z2252,Z2252⟩,Z3707,(R Z5039 u78 78)⟩,⟨⟨Z1338,Z5731,Z1338,Z1338⟩,⟨(R u116 Z2599 116),(R Z7755 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z4437,Z5321⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5445 u100 100) u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1762 u100 100),(R Z6240 u77 77),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z2953 121),(R Z4875 u107 107)⟩,⟨⟨Z811,(R (R Z5542 u93 93) u107 107),Z811,Z811⟩,⟨Z2047,Z6719,Z2047,Z2047⟩,Z3352,(R (R Z4978 u78 78) u93 93)⟩,⟨⟨Z1079,(R (R Z5654 u100 100) u107 107),Z1079,Z1079⟩,⟨(R Z2294 u100 100),(R Z7227 u75 75),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3763,Z5203⟩,⟨⟨(R u84 Z1422 84),Z5785,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2665,Z7799,Z2665,Z2665⟩,(R Z4770 u93 93),(R Z5340 u100 100)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5473 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1827,(R Z6368 u95 95),Z1827,Z1827⟩,Z3018,(R (R Z4925 u78 78) u100 100)⟩,⟨⟨(R Z887 u20 20),(R Z5580 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2131 u107 107),Z6818,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3488,(R (R Z4995 u78 78) u100 100)⟩,⟨⟨(R u7 Z1137 7),(R (R Z5672 u100 100) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2407,(R Z7527 u28 28),Z2407,Z2407⟩,Z3828,(R Z5230 u93 93)⟩,⟨⟨(R u62 (R u30 Z1509 30) 62),(R Z5816 u107 107),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2767,Z4800,(R Z5361 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5398,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1659,Z6008,Z1659,Z1659⟩,Z2839,Z4832⟩,⟨⟨(R Z488 u78 78),Z5506,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1928,(R Z6500 u95 95),Z1928,Z1928⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4947 u78 78)⟩,⟨⟨(R u84 Z998 84),Z5612,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2213,(R Z6905 u75 75),Z2213,Z2213⟩,Z3610,(R Z5019 u78 78)⟩,⟨⟨(R u57 Z1248 57),(R Z5696 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2541 121),(R (R Z7737 u28 28) u95 95),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3881,Z5273⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5431 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1729,(R (R Z6172 u75 75) u77 77),Z1729,Z1729⟩,(R u116 Z2916 116),Z4856⟩,⟨⟨(R u80 Z584 80),(R (R Z5522 u93 93) u100 100),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1976,(R Z6644 u111 111),Z1976,Z1976⟩,(R (R (R Z3260 u95 95) u111 111) u128 128),(R (R Z4966 u78 78) u93 93)⟩,⟨⟨Z1032,Z5640,Z1032,Z1032⟩,⟨Z2257,Z7091,Z2257,Z2257⟩,Z3713,(R Z5047 u78 78)⟩,⟨⟨Z1355,(R Z5754 u107 107),Z1355,Z1355⟩,⟨Z2632,(R (R Z7767 u28 28) u111 111),Z2632,Z2632⟩,(R (R Z4737 u78 78) u93 93),(R Z5327 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5452 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1788,(R (R Z6256 u28 28) u77 77),Z1788,Z1788⟩,(R u121 Z2957 121),Z4889⟩,⟨⟨(R u1 Z825 1),(R (R Z5551 u93 93) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R Z6754 u28 28) u75 75),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,Z3378,(R (R Z4982 u78 78) u107 107)⟩,⟨⟨Z1088,(R Z5659 u100 100),Z1088,Z1088⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7250 u28 28) u75 75),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3780,(R Z5210 u100 100)⟩,⟨⟨Z1432,(R Z5794 u107 107),Z1432,Z1432⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7826,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z4778,Z5346⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5478 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1836,Z6408,Z1836,Z1836⟩,(R u57 Z3022 57),(R Z4930 u78 78)⟩,⟨⟨(R u84 Z903 84),(R Z5586 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6843 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3498,(R (R Z4999 u78 78) u100 100)⟩,⟨⟨(R u7 Z1146 7),(R (R Z5676 u100 100) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2418,(R Z7593 u28 28),Z2418,Z2418⟩,Z3835,(R Z5235 u100 100)⟩,⟨⟨(R u62 (R u30 Z1516 30) 62),Z5852,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R u126 Z2803 126),Z4809,Z5367⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5418 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z1692 65),(R Z6036 u75 75),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2862,Z4837⟩,⟨⟨Z497,(R Z5510 u93 93),Z497,Z497⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z6536 u28 28) u95 95),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 (R u121 Z3151 121) 126),(R Z4951 u78 78)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5617 u107 107),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z2244,Z6955,Z2244,Z2244⟩,Z3644,(R (R Z5026 u78 78) u107 107)⟩,⟨⟨(R u121 Z1277 121),(R Z5700 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2548 121),(R Z7742 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4069 u78 78),Z5296⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5435,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1746,(R (R Z6196 u28 28) u75 75),Z1746,Z1746⟩,(R Z2928 u128 128),Z4863⟩,⟨⟨(R Z625 u15 15),(R (R Z5526 u93 93) u100 100),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u7 Z1993 7),(R Z6664 u111 111),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3325,(R (R (R Z4970 u78 78) u93 93) u107 107)⟩,⟨⟨Z1056,Z5646,Z1056,Z1056⟩,⟨Z2261,(R Z7137 u95 95),Z2261,Z2261⟩,Z3733,(R Z5053 u78 78)⟩,⟨⟨(R Z1365 u28 28),(R Z5760 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u116 Z2640 116),(R Z7775 u95 95),(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R (R Z4742 u78 78) u107 107),(R (R Z5331 u93 93) u107 107)⟩⟩,⟨⟨⟨Z292,Z5462,Z292,Z292⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R Z6276 u77 77),(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,(R u121 Z2961 121),Z4894⟩,⟨⟨(R u65 Z854 65),(R Z5559 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2089 57),(R Z6759 u75 75),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3386,(R Z4987 u78 78)⟩,⟨⟨Z1114,(R Z5664 u100 100),Z1114,Z1114⟩,⟨(R u126 Z2380 126),(R (R Z7258 u75 75) u95 95),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3789,Z5218⟩,⟨⟨(R u84 Z1437 84),(R Z5803 u107 107),(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2719,Z4786,Z5351⟩⟩,⟨⟨⟨Z440,Z5484,Z440,Z440⟩,⟨Z1879,Z6428,Z1879,Z1879⟩,(R u57 Z3032 57),(R Z4934 u78 78)⟩,⟨⟨Z908,(R Z5591 u100 100),Z908,Z908⟩,⟨Z2175,(R Z6849 u95 95),Z2175,Z2175⟩,Z3517,(R Z5004 u78 78)⟩,⟨⟨Z1197,(R Z5680 u100 100),Z1197,Z1197⟩,⟨Z2491,Z7613,Z2491,Z2491⟩,Z3854,Z5245⟩,⟨⟨Z1554,Z5866,Z1554,Z1554⟩,(R u126 Z2812 126),(R (R Z4814 u93 93) u100 100),Z5375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5423 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z1700 65),Z6056,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2876 u87 87) u103 103),(R Z4842 u100 100)⟩,⟨⟨Z546,(R Z5514 u93 93),Z546,Z546⟩,⟨Z1961,(R Z6568 u28 28),Z1961,Z1961⟩,(R u126 Z3207 126),(R (R Z4957 u78 78) u107 107)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z5621 u107 107),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z2248,(R (R Z6992 u28 28) u95 95),Z2248,Z2248⟩,Z3658,(R Z5033 u78 78)⟩,⟨⟨Z1317,(R Z5704 u100 100),Z1317,Z1317⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7749 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R Z4197 u93 93),(R Z5315 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5440,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1758,(R Z6212 u75 75),Z1758,Z1758⟩,(R u57 Z2946 57),Z4867⟩,⟨⟨(R u80 (R u79 Z791 79) 80),(R (R Z5530 u93 93) u100 100),(R u80 (R u79 Z791 79) 80),(R u80 (R u79 Z791 79) 80)⟩,⟨Z2030,(R Z6692 u111 111),Z2030,Z2030⟩,Z3337,(R (R Z4974 u78 78) u93 93)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u93 93),Z5650,(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R Z7205 u28 28) u75 75),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3756,(R Z5196 u100 100)⟩,⟨⟨(R Z1391 u75 75),Z5779,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u116 Z2646 116),(R Z7787 u95 95),(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4747 u78 78),(R Z5336 u93 93)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z5469,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z1820,Z6352,Z1820,Z1820⟩,(R u126 (R u121 Z2992 121) 126),(R Z4921 u78 78)⟩,⟨⟨Z871,(R Z5570 u93 93),Z871,Z871⟩,⟨(R u121 Z2115 121),Z6802,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3437,(R (R Z4991 u78 78) u100 100)⟩,⟨⟨(R Z1127 u94 94),(R Z5668 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u126 Z2391 126),(R (R Z7361 u28 28) u77 77),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3806,(R Z5225 u93 93)⟩,⟨⟨(R u30 Z1455 30),(R Z5808 u107 107),(R u30 Z1455 30),(R u30 Z1455 30)⟩,(R (R Z2744 u54 54) u61 61),Z4794,(R Z5356 u100 100)⟩⟩,⟨⟨⟨Z459,Z5494,Z459,Z459⟩,⟨Z1905,(R Z6456 u28 28),Z1905,Z1905⟩,(R u121 Z3046 121),(R Z4939 u78 78)⟩,⟨⟨Z935,(R Z5596 u100 100),Z935,Z935⟩,⟨Z2185,Z6858,Z2185,Z2185⟩,Z3545,(R Z5010 u78 78)⟩,⟨⟨(R Z1207 u20 20),(R Z5685 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z7649 u28 28) u111 111),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3861,(R Z5252 u100 100)⟩,⟨⟨Z1568,Z5872,Z1568,Z1568⟩,(R u126 Z2818 126),(R Z4820 u93 93),Z5379⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5392,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u30 Z1608 30),Z5988,(R u30 Z1608 30),(R u30 Z1608 30)⟩,Z2830,Z4828⟩,⟨⟨Z481,Z5500,Z481,Z481⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z6484 u111 111),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R Z3069 u107 107),(R Z4944 u78 78)⟩,⟨⟨(R u84 Z952 84),Z5607,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2198,Z6874,Z2198,Z2198⟩,Z3575,(R Z5016 u78 78)⟩,⟨⟨(R (R Z1232 u72 72) u87 87),(R Z5692 u100 100),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u57 Z2518 57),(R Z7693 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3868,(R Z5268 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5428 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1723,Z6100,Z1723,Z1723⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4847 u100 100)⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z5519 u93 93),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1971,(R (R Z6592 u95 95) u111 111),Z1971,Z1971⟩,(R (R Z3233 u61 61) u64 64),(R Z4963 u78 78)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),Z5632,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2253,(R (R Z6998 u28 28) u111 111),Z2253,Z2253⟩,Z3708,(R Z5040 u78 78)⟩,⟨⟨(R Z1339 u94 94),Z5736,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u116 Z2602 116),(R Z7759 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4734 u78 78),Z5322⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R Z5448 u100 100),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R Z1764 u100 100),(R Z6244 u77 77),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u121 Z2954 121),Z4881⟩,⟨⟨(R u1 Z814 1),(R Z5544 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2070,Z6720,Z2070,Z2070⟩,Z3353,(R (R Z4979 u78 78) u100 100)⟩,⟨⟨(R u30 Z1081 30),(R Z5655 u100 100),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2310,(R (R Z7228 u28 28) u75 75),Z2310,Z2310⟩,Z3775,Z5205⟩,⟨⟨(R u84 Z1425 84),Z5786,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7808,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,(R Z4772 u100 100),Z5341⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5475 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1829,(R Z6392 u111 111),Z1829,Z1829⟩,(R u57 Z3019 57),(R Z4926 u78 78)⟩,⟨⟨(R u84 Z892 84),(R Z5582 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z2136,(R (R Z6839 u28 28) u95 95),Z2136,Z2136⟩,Z3489,(R (R Z4996 u78 78) u100 100)⟩,⟨⟨(R u7 Z1139 7),(R (R Z5673 u100 100) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2412,(R (R Z7528 u28 28) u111 111),Z2412,Z2412⟩,Z3829,(R Z5231 u93 93)⟩,⟨⟨(R u62 (R u30 Z1510 30) 62),Z5821,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z2770,Z4803,(R Z5362 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5401,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z1663 1),Z6016,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2852,Z4833⟩,⟨⟨(R Z489 u78 78),Z5507,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1931,Z6508,Z1931,Z1931⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4948 u78 78)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5613,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2214,(R Z6906 u75 75),Z2214,Z2214⟩,Z3620,(R (R Z5023 u78 78) u107 107)⟩,⟨⟨(R u121 Z1265 121),(R Z5697 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2542 121),(R (R (R Z7738 u28 28) u95 95) u111 111),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3882,(R Z5281 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5432,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1734,(R Z6184 u75 75),Z1734,Z1734⟩,(R u116 Z2917 116),Z4857⟩,⟨⟨(R u80 Z585 80),(R (R (R Z5523 u93 93) u100 100) u107 107),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u7 Z1986 7),Z6652,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z3261 u95 95) u111 111) u128 128),(R (R (R Z4967 u78 78) u93 93) u100 100)⟩,⟨⟨Z1044,Z5642,Z1044,Z1044⟩,⟨Z2258,Z7103,Z2258,Z2258⟩,Z3715,(R Z5048 u78 78)⟩,⟨⟨Z1358,(R Z5757 u107 107),Z1358,Z1358⟩,⟨(R Z2634 u52 52),(R Z7769 u95 95),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4738 u78 78),(R (R Z5328 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5453 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1791,(R (R Z6260 u77 77) u95 95),Z1791,Z1791⟩,(R u121 Z2958 121),Z4890⟩,⟨⟨(R u1 Z827 1),(R (R Z5552 u93 93) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R Z6755 u75 75) u95 95),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,Z3382,(R Z4984 u78 78)⟩,⟨⟨(R u30 Z1090 30),(R Z5661 u100 100),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2342 u111 111),(R (R Z7253 u28 28) u75 75),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3782,Z5212⟩,⟨⟨Z1433,(R Z5795 u107 107),Z1433,Z1433⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7829,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z4780,Z5347⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z5479 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1839 u52 52),(R Z6412 u28 28),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u57 Z3029 57),(R Z4931 u78 78)⟩,⟨⟨(R u84 Z904 84),(R Z5587 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2164,(R Z6844 u28 28),Z2164,Z2164⟩,Z3500,(R (R Z5000 u78 78) u100 100)⟩,⟨⟨(R u7 Z1148 7),(R (R Z5677 u100 100) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7597 u95 95),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3837,Z5241⟩,⟨⟨(R u62 (R u30 Z1518 30) 62),Z5854,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R u126 Z2806 126),Z4811,Z5368⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5419 u93 93) u100 100),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u65 Z1694 65),(R Z6040 u77 77),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2872 u103 103),(R Z4838 u100 100)⟩,⟨⟨Z503,(R Z5511 u93 93),Z503,Z503⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6548 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z4952 u78 78) u93 93)⟩,⟨⟨(R u84 Z1004 84),(R Z5618 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2245,(R Z6961 u28 28),Z2245,Z2245⟩,Z3645,(R (R Z5027 u78 78) u107 107)⟩,⟨⟨(R Z1282 u93 93),(R Z5701 u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u121 Z2550 121),(R Z7743 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4071 u78 78),Z5304⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5437,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1755,(R (R Z6200 u75 75) u95 95),Z1755,Z1755⟩,(R u57 Z2939 57),Z4864⟩,⟨⟨(R u30 Z658 30),(R (R Z5527 u93 93) u100 100),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u7 Z1995 7),Z6672,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3326,(R (R Z4971 u78 78) u93 93)⟩,⟨⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z5647,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z2262,Z7163,Z2262,Z2262⟩,Z3735,(R Z5055 u78 78)⟩,⟨⟨(R (R Z1388 u75 75) u95 95),Z5772,(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,⟨(R u116 Z2642 116),(R Z7777 u95 95),(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4744 u78 78),(R Z5332 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R Z5464 u107 107),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),(R Z6280 u77 77),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107)⟩,(R u121 Z2962 121),Z4899⟩,⟨⟨(R u65 Z856 65),(R Z5562 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2095 57),(R Z6760 u75 75),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3388,(R Z4988 u78 78)⟩,⟨⟨Z1118,(R Z5665 u100 100),Z1118,Z1118⟩,⟨(R u126 Z2382 126),(R Z7265 u75 75),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3801,Z5219⟩,⟨⟨(R u84 Z1438 84),(R Z5804 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2735,(R Z4787 u100 100),(R Z5353 u100 100)⟩⟩,⟨⟨⟨Z452,Z5487,Z452,Z452⟩,⟨Z1897,(R Z6440 u111 111),Z1897,Z1897⟩,(R u57 Z3033 57),(R Z4936 u78 78)⟩,⟨⟨Z909,(R Z5592 u100 100),Z909,Z909⟩,⟨Z2177,(R Z6851 u95 95),Z2177,Z2177⟩,Z3519,(R Z5005 u78 78)⟩,⟨⟨(R Z1203 u20 20),(R Z5681 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u80 Z2493 80),Z7639,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3858,(R Z5247 u100 100)⟩,⟨⟨Z1557,Z5868,Z1557,Z1557⟩,(R u126 Z2813 126),(R Z4816 u93 93),Z5376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5424 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z1701 65),Z6060,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2877 u87 87) u103 103),(R Z4843 u100 100)⟩,⟨⟨Z548,(R Z5515 u93 93),Z548,Z548⟩,⟨Z1962,(R Z6576 u95 95),Z1962,Z1962⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z4959 u78 78)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z5622 u107 107),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2249,(R Z6993 u28 28),Z2249,Z2249⟩,Z3663,(R Z5036 u78 78)⟩,⟨⟨Z1322,(R Z5706 u100 100),Z1322,Z1322⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7750 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z4329,Z5316⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5441,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1759 u100 100),(R Z6216 u75 75),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u57 Z2947 57),(R Z4869 u107 107)⟩,⟨⟨(R u80 (R u79 Z794 79) 80),(R (R Z5531 u93 93) u100 100),(R u80 (R u79 Z794 79) 80),(R u80 (R u79 Z794 79) 80)⟩,⟨Z2041,Z6700,Z2041,Z2041⟩,Z3339,(R (R Z4975 u78 78) u93 93)⟩,⟨⟨Z1076,Z5651,Z1076,Z1076⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z7211 u75 75),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,Z3759,Z5197⟩,⟨⟨(R (R Z1392 u75 75) u95 95),Z5780,(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,⟨(R u116 Z2647 116),(R (R Z7791 u95 95) u111 111),(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4748 u78 78),(R Z5337 u93 93)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5470,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1822,Z6356,Z1822,Z1822⟩,(R u126 (R u121 Z2996 121) 126),(R Z4922 u78 78)⟩,⟨⟨Z883,(R Z5576 u93 93),Z883,Z883⟩,⟨(R u121 Z2117 121),Z6810,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3439,(R (R Z4992 u78 78) u100 100)⟩,⟨⟨(R Z1128 u94 94),(R Z5669 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2396 u78 78),(R Z7491 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3823,(R (R Z5226 u93 93) u107 107)⟩,⟨⟨Z1461,(R Z5810 u107 107),Z1461,Z1461⟩,Z2748,Z4795,(R Z5357 u100 100)⟩⟩,⟨⟨⟨Z469,Z5495,Z469,Z469⟩,⟨Z1914,(R Z6460 u95 95),Z1914,Z1914⟩,(R u121 Z3048 121),(R (R Z4940 u78 78) u100 100)⟩,⟨⟨(R Z938 u20 20),Z5598,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2186,Z6859,Z2186,Z2186⟩,Z3546,(R (R Z5012 u78 78) u107 107)⟩,⟨⟨(R u84 Z1219 84),(R Z5686 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2507,(R Z7651 u28 28),Z2507,Z2507⟩,Z3862,(R Z5253 u100 100)⟩,⟨⟨Z1571,(R Z5964 u75 75),Z1571,Z1571⟩,Z2821,(R Z4822 u93 93),Z5380⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17053 ok17053)
