import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s36195 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3228009) (lf 90117) (lf 90117)) (node (lf 15369412773) (lf 1008889886529028120) (lf 15369412773) (lf 15369412773)) (node (lf 44535388921925) (lf 1026937270790029396) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574827) (lf 1130534363923857512) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 81000834017446539126980612) (lf 98959536521227) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170915) (lf 116555749425196) (lf 12148170915) (lf 12148170915)) (node (lf 14295916739) (lf 1130488177992351752) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 6124994653782087483412) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691175955) (lf 1144014369366392843) (lf 3691175955) (lf 3691175955)) (node (lf 4228341787) (lf 954862084163272756) (lf 4228341787) (lf 4228341787)) (node (lf 14832853197) (lf 1130507970141470742) (lf 14832853197) (lf 14832853197)) (node (lf 3227913) (lf 936849887898239002) (lf 3227913) (lf 3227913))) (node (node (lf 10805747853) (lf 139646433312779) (lf 10805747853) (lf 10805747853)) (node (lf 11953940565911115702276) (lf 1035927977370370102) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 9003074085041039229092) (lf 1130514568285077542) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244351) (lf 972886383511928902) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335431) (lf 3359091) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 1116976278525575192) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323589) (lf 1008926170815397978) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856913489) (lf 7969714090555602108424) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1140957193) (lf 7516553227) (lf 1140957193) (lf 1140957193)) (node (lf 1098977826827436180) (lf 1035953265466703916) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9002984002601856041108) (lf 134699301978120) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089211) (lf 8781541973183208931348) (lf 2089211) (lf 2089211))) (node (node (lf 48930482233367) (lf 1144016568389681163) (lf 48930482233367) (lf 48930482233367)) (node (lf 69823216705591) (lf 9371954894725486215220) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523604059) (lf 134702523695130) (lf 8523604059) (lf 8523604059)) (node (lf 3195157) (lf 8560145022098342395936) (lf 3195157) (lf 3195157))) (node (node (lf 4228112407) (lf 1143997876691894296) (lf 4228112407) (lf 4228112407)) (node (lf 6912794691) (lf 9150566947541339553850) (lf 6912794691) (lf 6912794691)) (node (lf 135805726957799) (lf 1130534359763107882) (lf 135805726957799) (lf 135805726957799)) (node (lf 3162443) (lf 1071984267011932264) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 918834384642424876) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 1144034160576168026) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 972852292611670024) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 981883683873701940) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 7527091336166825705524) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385241) (lf 1130514566540247052) (lf 5973385241) (lf 5973385241)) (node (lf 1720444884563640382) (lf 828755799991205910) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 119307280507017) (lf 119855827992666) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564857) (lf 7527109351664846848054) (lf 1564857) (lf 1564857)) (node (lf 123709622460577) (lf 134702523744288) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326235) (lf 891813892429758502) (lf 3326235) (lf 3326235))) (node (node (lf 1319071) (lf 819738702581776408) (lf 1319071) (lf 1319071)) (node (lf 15637995657) (lf 1144016568390074426) (lf 15637995657) (lf 15637995657)) (node (lf 1908841) (lf 134706147819630) (lf 1908841) (lf 1908841)) (node (lf 3391829) (lf 1044953867785846872) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1630343) (lf 819738704125280280) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 102262098051116) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502292496) (lf 1117018059967381604) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023543) (lf 8559955859918876213260) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283283) (lf 1144013269854748679) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622839) (lf 837768493851426868) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930329) (lf 137998642167828) (lf 136904298930329) (lf 136904298930329)) (node (lf 3195139) (lf 8560172038198548529174) (lf 3195139) (lf 3195139))) (node (node (lf 50031738707987) (lf 125351842578443) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161584323) (lf 9371900852629469298742) (lf 14161584323) (lf 14161584323)) (node (lf 7181459491) (lf 1130496975964553252) (lf 7181459491) (lf 7181459491)) (node (lf 3309867) (lf 101166479032362) (lf 3309867) (lf 3309867))) (node (node (lf 11476967587) (lf 8043735262827291246616) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 9372062994310682837068) (lf 1663051) (lf 1663051)) (node (lf 16712016101) (lf 138001997611078) (lf 16712016101) (lf 16712016101)) (lf 3318163)))) (node (node (node (node (lf 155659) (lf 3391851) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 8486529178191163850776) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104516) (lf 1035944470044786772) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856897103) (lf 828743704423596040) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 253969) (lf 112155286667275) (lf 253969) (lf 253969)) (node (lf 12282388627) (lf 1026940568519524396) (lf 12282388627) (lf 12282388627)) (node (lf 981901281160872082) (lf 1130494775062216712) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 206716307161192) (lf 675621314274443284) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 100615985504407) (lf 981886979388424203) (lf 100615985504407) (lf 100615985504407)) (node (lf 11584834533905444192282) (lf 8265123228703135580212) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1843421) (lf 1130512368188047382) (lf 1843421) (lf 1843421)) (node (lf 3178765) (lf 828752502127362080) (lf 3178765) (lf 3178765))) (node (node (lf 120957017735316) (lf 810731499300421656) (lf 120957017735316) (lf 120957017735316)) (node (lf 125907840311491) (lf 1144014369366818870) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 1130531060959739942) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 936859785516154954) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 1515687) (lf 837768490630152236) (lf 1515687) (lf 1515687)) (node (lf 8707854109071898132676) (lf 1026940568922259546) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 202317723664464) (lf 7305658325498614562824) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 5435957257) (lf 139646432804871) (lf 5435957257) (lf 5435957257)) (node (lf 30239992635415) (lf 1144039658134208556) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376071191) (lf 1103463281961631756) (lf 6376071191) (lf 6376071191)) (node (lf 2056429) (lf 828750302432985110) (lf 2056429) (lf 2056429))) (node (node (lf 48929945329673) (lf 1008922873824018516) (lf 48929945329673) (lf 48929945329673)) (node (lf 11732696719070832476190) (lf 9150611980239078457396) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1843297) (lf 1130512368456482842) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 828753601907441700) (lf 3211543) (lf 3211543))) (node (node (lf 10805829783) (lf 7822230218754297856024) (lf 10805829783) (lf 10805829783)) (node (lf 15503777987) (lf 1008908578629353530) (lf 15503777987) (lf 15503777987)) (node (lf 131407143526567) (lf 134703463465030) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342667) (lf 7674755370644922777670) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 1026920777309929516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 9150612004428334268512) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 5903624713299868942348) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 1026919680147488820) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 8412535051706494795828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769429) (lf 1103464382010146836) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153061709118619886) (lf 909828289865531414) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 119309428007061) (lf 1026943869403299936) (lf 119309428007061) (lf 119309428007061)) (node (lf 2105535) (lf 8486340043499488362550) (lf 2105535) (lf 2105535)) (node (lf 1153045214430691488) (lf 1130511269347491872) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3277089) (lf 101166210596902) (lf 3277089) (lf 3277089))) (node (node (lf 15100813465) (lf 8043618169236979400728) (lf 15100813465) (lf 15100813465)) (node (lf 15638143173) (lf 9150539935839179931724) (lf 15638143173) (lf 15638143173)) (node (lf 66528037642341) (lf 1130514569895690302) (lf 66528037642341) (lf 66528037642341)) (lf 3359063))) (node (node (node (lf 1188959098322862084) (lf 954846689523597323) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7449468967) (lf 981896874993221676) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573325) (lf 9372063007504822370404) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147447) (lf 8559964867118130970636) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108257235077) (lf 837769590141796363) (lf 117108257235077) (lf 117108257235077)) (node (lf 1515701) (lf 7822338320538517733428) (lf 1515701) (lf 1515701)) (node (lf 52232909840411) (lf 1103466581167652886) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 8560181045397803286550) (lf 3260675) (lf 3260675))) (node (node (lf 85232590957989897410068490) (lf 126452897759334) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235342531) (lf 981884781841825846) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 1130514568150859812) (lf 15369789603) (lf 15369789603)) (node (lf 3522861) (lf 8781695107665167712298) (lf 3522861) (lf 3522861))) (node (node (lf 12013887651) (lf 954846691000483864) (lf 12013887651) (lf 12013887651)) (node (lf 99740291179273090748661770) (lf 981901274113589332) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076801067) (lf 134703731163210) (lf 61030076801067) (lf 61030076801067)) (lf 3473761)))) (node (node (node (node (lf 548883) (lf 3539307) (lf 548883) (lf 548883)) (node (lf 10847144907794593103878) (lf 9371972893730832941080) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082885) (lf 1117009263874359380) (lf 114912724082885) (lf 114912724082885)) (node (lf 110620845065368920025317422) (lf 828744803935240200) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385031) (lf 123151745122315) (lf 385031) (lf 385031)) (node (lf 1482805) (lf 1117012562409111596) (lf 1482805) (lf 1482805)) (node (lf 1531272257522516036) (lf 1103486371437723656) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905775325369) (lf 828753600833699860) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 819738705199775878) (lf 1035930177937129530) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1126004372998078618) (lf 981883682330198068) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338139) (lf 1130517865746268182) (lf 6510338139) (lf 6510338139)) (node (lf 3326221) (lf 8560036935707285307424) (lf 3326221) (lf 3326221))) (node (node (lf 1302559) (lf 954846689523761176) (lf 1302559) (lf 1302559)) (node (lf 15369674949) (lf 918836586081779770) (lf 15369674949) (lf 15369674949)) (node (lf 57731273252903) (lf 1130507971483648042) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260741) (lf 114361558089808) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 1515685) (lf 1008905279020367916) (lf 1515685) (lf 1515685)) (node (lf 8707854107422429315212) (lf 1035947768177016922) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 891813890416492552) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 819754091852234763) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 1144040757645852716) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5570617367) (lf 1130488178260787212) (lf 5570617367) (lf 5570617367)) (node (lf 2105565) (lf 8560009908611962896406) (lf 2105565) (lf 2105565))) (node (node (lf 10330573015638421454856) (lf 116555346771975) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12819325087) (lf 9150620987438333214772) (lf 12819325087) (lf 12819325087)) (node (lf 53332287299617) (lf 1103509462390210586) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408153) (lf 936849888569327652) (lf 3408153) (lf 3408153))) (node (node (lf 12819095703) (lf 8486313005409049673752) (lf 12819095703) (lf 12819095703)) (node (lf 14564253893) (lf 1026922977138868282) (lf 14564253893) (lf 14564253893)) (node (lf 131407143297191) (lf 134704134553680) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457357) (lf 936857580453101638) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1105927) (lf 119855827861515) (lf 1105927) (lf 1105927)) (node (lf 1400994) (lf 1144014369366392876) (lf 1400994) (lf 1400994)) (node (lf 13893198023) (lf 9371981940512506298464) (lf 13893198023) (lf 13893198023)) (node (lf 1859795) (lf 828743704692031500) (lf 1859795) (lf 1859795))) (node (node (lf 46732801155093) (lf 98963160465415) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 9150404814656219037748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900407449987481624) (lf 1130494775867523092) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 17249067257) (lf 1044936278686892054) (lf 17249067257) (lf 17249067257))) (node (node (lf 7969714099905612644488) (lf 123152416636939) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140750240546976) (lf 7822338321638029361206) (lf 140750240546976) (lf 140750240546976)) (node (lf 1859683) (lf 1103496268653133856) (lf 1859683) (lf 1859683)) (node (lf 3211559) (lf 7969885243834116915238) (lf 3211559) (lf 3211559))) (node (node (lf 2617548835) (lf 837753101091291160) (lf 2617548835) (lf 2617548835)) (node (lf 14564335753) (lf 9150593979034708475980) (lf 14564335753) (lf 14564335753)) (node (lf 1621361844068098148) (lf 1130531062570352702) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3539287))) (node (node (node (lf 1253513) (lf 1035911486239457304) (lf 1253513) (lf 1253513)) (node (lf 3691421747) (lf 112157300195372) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 9372063008604333998182) (lf 1728595) (lf 1728595)) (node (lf 974951) (lf 882806691430170636) (lf 974951) (lf 974951))) (node (node (lf 14295670933) (lf 981884783385329718) (lf 14295670933) (lf 14295670933)) (node (lf 16711622837) (lf 8486421107193269551156) (lf 16711622837) (lf 16711622837)) (node (lf 1558297154224209946) (lf 1103472078725873686) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3350935) (lf 972859989193064470) (lf 3350935) (lf 3350935))) (node (node (lf 14698111123) (lf 1117019160485757030) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 1008906379203444790) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 1130531060825522212) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359031) (lf 104465953439806) (lf 3359031) (lf 3359031))) (node (node (lf 55528894275619) (lf 8265123213309972791320) (lf 55528894275619) (lf 55528894275619)) (node (lf 120410282221763) (lf 8412724220483030745172) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630363545429098538) (lf 138002668699728) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3375461)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (node (lf 12282290339) (lf 9371981900930087698456) (lf 12282290339) (lf 12282290339)) (node (lf 130305886871749) (lf 9372062998708729348180) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040902862) (lf 7969669054559328321544) (lf 16040902862) (lf 16040902862))) (node (node (lf 1302663) (lf 7113900039) (lf 1302663) (lf 1302663)) (node (lf 1387137825643986964) (lf 123152416636972) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121510599237781) (lf 1130514566271811592) (lf 121510599237781) (lf 121510599237781)) (node (lf 9445854497302812360888) (lf 972878684514615316) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 18143619768341) (lf 102263641997370) (lf 18143619768341) (lf 18143619768341)) (node (lf 483373) (lf 8486511179185817124916) (lf 483373) (lf 483373)) (node (lf 8523620447) (lf 1130534358420930582) (lf 8523620447) (lf 8523620447)) (node (lf 3260687) (lf 936849888300892192) (lf 3260687) (lf 3260687))) (node (node (lf 6375612447) (lf 1035911484024389656) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289221) (lf 8412697184591615311930) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808136231) (lf 1130517867088445482) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227975) (lf 1044953873154637912) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 1515657) (lf 98963563118636) (lf 1515657) (lf 1515657)) (node (lf 5436465223) (lf 119854284488794) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 1044936277747367944) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 918833285130780683) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 136347495825452) (lf 105015777091735) (lf 105015777091735)) (node (lf 12618104419557378146326) (lf 134702523580428) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 1153058959936815324) (lf 7010510428015306260502) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 119307280507029) (lf 1144030862645379156) (lf 119307280507029) (lf 119307280507029)) (node (lf 17114325151) (lf 1144013269855191092) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738332016672) (lf 1130493677161185312) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195163) (lf 8781695104366632828964) (lf 3195163) (lf 3195163))) (node (node (lf 1297054836638023696) (lf 9371756720948718764056) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 15638077639) (lf 1035930176393625658) (lf 15638077639) (lf 15638077639)) (node (lf 8781695141208057757862) (lf 16443179102) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211601) (lf 1071965570348073030) (lf 3211601) (lf 3211601)))) (node (node (node (lf 581639) (lf 83565836697611) (lf 581639) (lf 581639)) (node (lf 3020251173) (lf 1008908577555300396) (lf 3020251173) (lf 3020251173)) (node (lf 1712209) (lf 1144037459111051360) (lf 1712209) (lf 1712209)) (node (lf 2040053) (lf 7453151215494289850380) (lf 2040053) (lf 2040053))) (node (node (lf 10268876947) (lf 98963563118603) (lf 10268876947) (lf 10268876947)) (node (lf 101717107974297) (lf 8043618184630142189620) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564368537) (lf 1103486372243030036) (lf 14564368537) (lf 14564368537)) (node (lf 2105593) (lf 8560145016600784257046) (lf 2105593) (lf 2105593))) (node (node (lf 7969822190145161560200) (lf 1035953267681312868) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 5033746499) (lf 8412670160794827784246) (lf 5033746499) (lf 5033746499)) (node (lf 6778806307) (lf 137999447474208) (lf 6778806307) (lf 6778806307)) (node (lf 3326247) (lf 972868785286086694) (lf 3326247) (lf 3326247))) (node (node (lf 2886000675) (lf 8265060162915189489688) (lf 2886000675) (lf 2886000675)) (node (lf 1044949476048404616) (lf 1035940071998275660) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16712016103) (lf 1130534361507938372) (lf 16712016103) (lf 16712016103)) (lf 3440987))) (node (node (node (lf 614411) (lf 83571944325144) (lf 614411) (lf 614411)) (node (lf 3691405347) (lf 981901273039798316) (lf 3691405347) (lf 3691405347)) (node (lf 680003) (lf 1144050653250650224) (lf 680003) (lf 680003)) (node (lf 16712130791) (lf 101164465766412) (lf 16712130791) (lf 16712130791))) (node (node (lf 30238247673875) (lf 100064618692662) (lf 30238247673875) (lf 30238247673875)) (node (lf 16711622809) (lf 9371864822732938641460) (lf 16711622809) (lf 16711622809)) (node (lf 1126020867820175514) (lf 1130496975025029142) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3547567) (lf 8781695096670051434518) (lf 3547567) (lf 3547567))) (node (node (lf 10805797013) (lf 7517061131) (lf 10805797013) (lf 10805797013)) (node (lf 46734412128261) (lf 1026920778115612726) (lf 46734412128261) (lf 46734412128261)) (node (lf 1603338648727093284) (lf 138001058676774) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3522871) (lf 972885284000301124) (lf 3522871) (lf 3522871))) (node (node (lf 12148056227) (lf 9150566928849641881624) (lf 12148056227) (lf 12148056227)) (node (lf 119860593524939) (lf 9150593983432754987092) (lf 119860593524939) (lf 119860593524939)) (node (lf 15906676941) (lf 1103509466550960216) (lf 15906676941) (lf 15906676941)) (lf 3506533))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 155653) (lf 155653)) (node (lf 15369281669) (lf 1008889886931681304) (lf 15369281669) (lf 15369281669)) (node (lf 44535388921869) (lf 9150611997831264501844) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929871) (lf 5460866824533992112136) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 9887797121270329483274) (lf 100059182366731) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12148170899) (lf 1117009263874179116) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 1103469878763061256) (lf 14295916691) (lf 14295916691)) (node (lf 1144050661371723958) (lf 828744804740546580) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 3691241495) (lf 954865384644313146) (lf 3691241495) (lf 3691241495)) (node (lf 3959775259) (lf 954862084565925940) (lf 3959775259) (lf 3959775259)) (node (lf 1810651) (lf 1103489670912180246) (lf 1810651) (lf 1810651)) (node (lf 3260681) (lf 972878684917268506) (lf 3260681) (lf 3260681))) (node (node (lf 14832378005) (lf 136348502524016) (lf 14832378005) (lf 14832378005)) (node (lf 13758931139) (lf 9371981917422762115126) (lf 13758931139) (lf 13758931139)) (node (lf 9003056068993060733092) (lf 1130517866820010022) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277119) (lf 108863999950918) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597575) (lf 3391859) (lf 1597575) (lf 1597575)) (node (lf 1368229) (lf 1143997876692451352) (lf 1368229) (lf 1368229)) (node (lf 114912724033677) (lf 9150593986731289870426) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657386792662138960) (lf 720650713478463496) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 2214731789) (lf 136347495268359) (lf 2214731789) (lf 2214731789)) (node (lf 1098979476296204436) (lf 125351439925292) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9003002017000365523092) (lf 137997836861448) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056411) (lf 972858889681436692) (lf 2056411) (lf 2056411))) (node (node (lf 48929945346057) (lf 1035940071326973963) (lf 48929945346057) (lf 48929945346057)) (node (lf 69823216672815) (lf 8486529193584326639668) (lf 69823216672815) (lf 69823216672815)) (node (lf 8523604047) (lf 138001058578458) (lf 8523604047) (lf 8523604047)) (node (lf 3227925) (lf 891800693458386976) (lf 3227925) (lf 3227925))) (node (node (lf 6375596055) (lf 6715425574329711493144) (lf 6375596055) (lf 6375596055)) (node (lf 6912860231) (lf 9371927876426256826426) (lf 6912860231) (lf 6912860231)) (node (lf 131407277777095) (lf 134702926594110) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195211) (lf 972881979425620030) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 58827026571307) (lf 954863182198259756) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731147) (lf 9372063002007264231514) (lf 7449731147) (lf 7449731147)) (node (lf 2056439) (lf 1071931485487611912) (lf 2056439) (lf 2056439))) (node (node (lf 12013723795) (lf 981883680853491723) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322663) (lf 7822239241346715402292) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120967257) (lf 1130517865075179532) (lf 8120967257) (lf 8120967257)) (node (lf 1720444884563509310) (lf 7305676347593705472022) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 101715631349909) (lf 119855828041818) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819308705) (lf 8043618185729653817398) (lf 12819308705) (lf 12819308705)) (node (lf 141302345441441) (lf 138001058627616) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178785) (lf 909828290939273254) (lf 3178785) (lf 3178785))) (node (node (lf 15100813471) (lf 9150404799263056248856) (lf 15100813471) (lf 15100813471)) (node (lf 14564335813) (lf 1116994970223247418) (lf 14564335813) (lf 14564335813)) (node (lf 62129454243941) (lf 138004682702958) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424597) (lf 1071975465952723032) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 837753102634795032) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 1116994970222805036) (lf 4228243499) (lf 4228243499)) (node (lf 12396716465226540220432) (lf 1144039658134257764) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8523817079) (lf 8781316788803793485836) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268876933) (lf 1144013270459334708) (lf 10268876933) (lf 10268876933)) (node (lf 12416639129) (lf 837768494254080052) (lf 12416639129) (lf 12416639129)) (node (lf 16711884953) (lf 1103509461987557396) (lf 16711884953) (lf 16711884953)) (node (lf 3219847) (lf 7674737329858134196246) (lf 3219847) (lf 3219847))) (node (node (lf 10404224882845061103626) (lf 1117018060974129252) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 15235326147) (lf 8412697182392592056374) (lf 15235326147) (lf 15235326147)) (node (lf 106993846205060452603936802) (lf 134702523777060) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3375405) (lf 1044936280029069354) (lf 3375405) (lf 3375405))) (node (node (lf 12013838499) (lf 8265096191712208519192) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 8265123246295321624660) (lf 58829979623499) (lf 58829979623499)) (node (lf 1908965) (lf 1130534361642156102) (lf 1908965) (lf 1908965)) (lf 3375457)))) (node (node (node (node (lf 286731) (lf 3441003) (lf 286731) (lf 286731)) (node (lf 56628540137507) (lf 1026904285038542872) (lf 56628540137507) (lf 56628540137507)) (node (lf 1495239061920104460) (lf 9150621005030519259220) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856897071) (lf 7969660047360073564168) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 385041) (lf 116553870049291) (lf 385041) (lf 385041)) (node (lf 12550824099) (lf 1035947767908483116) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 1130496974085505032) (lf 1744981) (lf 1744981)) (node (lf 206716307161176) (lf 828750302298767380) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 100615985488019) (lf 1008908580172857402) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015911276699) (lf 8412697181293080428596) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832804045) (lf 1103492969447112726) (lf 14832804045) (lf 14832804045)) (node (lf 3195149) (lf 828753601639006240) (lf 3195149) (lf 3195149))) (node (node (lf 120957017735308) (lf 819738698689380376) (lf 120957017735308) (lf 120957017735308)) (node (lf 125908377182403) (lf 1116992771199991862) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273482311) (lf 1130534359494672422) (lf 57731273482311) (lf 57731273482311)) (node (lf 3178821) (lf 972888582535184458) (lf 3178821) (lf 3178821)))) (node (node (node (lf 873787397950718084) (lf 3375481) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368201) (lf 918833285130780716) (lf 1368201) (lf 1368201)) (node (lf 8117504253868195217548) (lf 1026940569324912730) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974947) (lf 747672311242735624) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 139647037456428) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 126450951569452) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973270551) (lf 1130484879725854732) (lf 5973270551) (lf 5973270551)) (node (lf 2056413) (lf 7305631311597431685142) (lf 2056413) (lf 2056413))) (node (node (lf 48930482233353) (lf 1026937272333533268) (lf 48930482233353) (lf 48930482233353)) (node (lf 11732696719070564040734) (lf 9371972909123995729972) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332690018385) (lf 1130514567479771162) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227927) (lf 828755800930730020) (lf 3227927) (lf 3227927))) (node (node (lf 12819112095) (lf 8043591147639215128600) (lf 12819112095) (lf 12819112095)) (node (lf 15503843527) (lf 9371954898024021098554) (lf 15503843527) (lf 15503843527)) (node (lf 127008828350631) (lf 138001998348358) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375437) (lf 7969903275824812474438) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11074183301) (lf 83571943604235) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 100062672109612) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 9371972933313251541088) (lf 14027448523) (lf 14027448523)) (node (lf 2056419) (lf 6051198665889813790732) (lf 2056419) (lf 2056419))) (node (node (lf 1220629) (lf 1026919677798285323) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 8486322028001467220020) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332377) (lf 1130485979774369812) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445881521099734106302) (lf 936849887629803542) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 119309428072601) (lf 1035951068658057312) (lf 119309428072601) (lf 119309428072601)) (node (lf 1515681) (lf 837769593363054646) (lf 1515681) (lf 1515681)) (node (lf 1153045214430625952) (lf 1103490771094913056) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3326241) (lf 1044936279760633894) (lf 3326241) (lf 3326241))) (node (node (lf 1843361) (lf 8264979098121896673304) (lf 1843361) (lf 1843361)) (node (lf 14564237449) (lf 9371900864724097204300) (lf 14564237449) (lf 14564237449)) (node (lf 1621357445551800420) (lf 1130517868430622782) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3408215))) (node (node (node (lf 1188963496369373188) (lf 981868290710913048) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 7449600047) (lf 1008918473160097836) (lf 7449600047) (lf 7449600047)) (node (lf 15101206735) (lf 1117019159479009382) (lf 15101206735) (lf 15101206735)) (node (lf 8523800679) (lf 828750301761896460) (lf 8523800679) (lf 8523800679))) (node (node (lf 117110136316053) (lf 918834388602028086) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622745) (lf 8043699249423435006004) (lf 12416622745) (lf 12416622745)) (node (lf 50033349713947) (lf 1130488178931875862) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293443) (lf 7969903249436533407766) (lf 3293443) (lf 3293443))) (node (node (lf 12550660251) (lf 126450951569419) (lf 12550660251) (lf 12550660251)) (node (lf 14161633475) (lf 9150566945342316298294) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 134701181026340) (lf 15504007363) (lf 15504007363)) (node (lf 3408175) (lf 891817192172601406) (lf 3408175) (lf 3408175))) (node (node (lf 15235113123) (lf 954846691403137048) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 981901274516242516) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076604459) (lf 138002266046538) (lf 61030076604459) (lf 61030076604459)) (lf 3490145)))) (node (node (node (node (lf 548899) (lf 3285391) (lf 548899) (lf 548899)) (node (lf 10847144912192639614982) (lf 1035911484293300248) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121510062301387) (lf 1144030862041235540) (lf 121510062301387) (lf 121510062301387)) (node (lf 110621361578709332299202606) (lf 7010438362724686807048) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 385055) (lf 125351036813323) (lf 385055) (lf 385055)) (node (lf 3557187621) (lf 1144034160575987756) (lf 3557187621) (lf 3557187621)) (node (lf 1531272257522515988) (lf 1130507969201946632) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 141303956185305) (lf 7305658332095684329492) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 819742003801809030) (lf 1035930175722176523) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1126004372998013082) (lf 9150566944242804670516) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 69825498701915) (lf 1103500666028621846) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162383) (lf 828755800662294560) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 981868287690637336) (lf 2214846491) (lf 2214846491)) (node (lf 14295801989) (lf 8265096210403906191418) (lf 14295801989) (lf 14295801989)) (node (lf 61029808365639) (lf 1130511270018580522) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342661) (lf 1044949475108126800) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630585349) (lf 3473785) (lf 4630585349) (lf 4630585349)) (node (lf 1351817) (lf 1026919677798285356) (lf 1351817) (lf 1351817)) (node (lf 8707854109071898083468) (lf 1035947768579670106) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811059) (lf 936849886690279432) (lf 811059) (lf 811059))) (node (node (lf 3422724115) (lf 837768495797583924) (lf 3422724115) (lf 3422724115)) (node (lf 11437512780695877238806) (lf 7517061164) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6375923735) (lf 1130491476795719692) (lf 6375923735) (lf 6375923735)) (node (lf 2007277) (lf 828752501456273430) (lf 2007277) (lf 2007277))) (node (node (lf 88520954929301) (lf 116555346771979) (lf 88520954929301) (lf 88520954929301)) (node (lf 17114325179) (lf 9371981916323250487348) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401457315920) (lf 1130531060154433562) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490073) (lf 972878685588357156) (lf 3490073) (lf 3490073))) (node (node (lf 855771900802187414) (lf 810731502924365848) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 15637995717) (lf 9150611983537613340730) (lf 15637995717) (lf 15637995717)) (node (lf 135805189808295) (lf 138002669437008) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490125) (lf 972886377472131142) (lf 3490125) (lf 3490125)))) (node (node (node (lf 73735) (lf 123154362793995) (lf 73735) (lf 73735)) (node (lf 1523883) (lf 918836583665713196) (lf 1523883) (lf 1523883)) (node (lf 16040714443) (lf 1117015860944126048) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 7010429357724455305228) (lf 1859763) (lf 1859763))) (node (node (lf 46732801122309) (lf 98965107064884) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076653868811560468630) (lf 9371765743541136310324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 1130496974890811412) (lf 15101272277) (lf 15101272277)) (node (lf 17249067233) (lf 1071957876451164182) (lf 17249067233) (lf 17249067233))) (node (node (lf 7969822190145161576596) (lf 123154362925152) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1597507) (lf 8265060179407863906358) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 1130517866417356832) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 891803991993270310) (lf 3227943) (lf 3227943))) (node (node (lf 2885984291) (lf 9371783742546483036184) (lf 2885984291) (lf 2885984291)) (node (lf 15638143113) (lf 8486529206778466173004) (lf 15638143113) (lf 15638143113)) (node (lf 136904835916005) (lf 1130534361105285182) (lf 136904835916005) (lf 136904835916005)) (lf 3277145))) (node (node (node (lf 106507) (lf 1035911484024225803) (lf 106507) (lf 106507)) (node (lf 3959857203) (lf 112157702848556) (lf 3959857203) (lf 3959857203)) (node (lf 696403) (lf 136347495825514) (lf 696403) (lf 696403)) (node (lf 7986798647) (lf 909828289194442764) (lf 7986798647) (lf 7986798647))) (node (node (lf 117110136283269) (lf 1008906381149601846) (lf 117110136283269) (lf 117110136283269)) (node (lf 136901614280857) (lf 918833287144243252) (lf 136901614280857) (lf 136901614280857)) (node (lf 1558295504352788506) (lf 1130493676490096662) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3449251) (lf 8781623039076013375510) (lf 3449251) (lf 3449251))) (node (node (lf 14698373275) (lf 1117019159478976523) (lf 14698373275) (lf 14698373275)) (node (lf 46734412128323) (lf 1008906379606097974) (lf 46734412128323) (lf 46734412128323)) (node (lf 1603338648727339076) (lf 1130534359360454692) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3408183) (lf 1044939579503476798) (lf 3408183) (lf 3408183))) (node (node (lf 55528894341157) (lf 8412697165899917639704) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416439491) (lf 8486511196778003169364) (lf 120410416439491) (lf 120410416439491)) (node (lf 1630363545428901930) (lf 1130531063778312272) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3391845)))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 83570400772120) (lf 15503515811) (lf 15503515811)) (node (lf 112713566560397) (lf 8412724223781565628506) (lf 112713566560397) (lf 112713566560397)) (node (lf 17047609550) (lf 675614717204676616) (lf 17047609550) (lf 17047609550))) (node (node (lf 1695879) (lf 9060565036) (lf 1695879) (lf 1695879)) (node (lf 99517816152213) (lf 123152819290156) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307415701) (lf 1130517864806744072) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445854497302812229816) (lf 101165002637332) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 13745439023113) (lf 1116994971229945914) (lf 13745439023113) (lf 13745439023113)) (node (lf 434221) (lf 1008905279691817012) (lf 434221) (lf 434221)) (node (lf 6510338079) (lf 1130491477735243802) (lf 6510338079) (lf 6510338079)) (node (lf 3293455) (lf 972878685319921696) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 83569997611032) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 8486484160886587736122) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214782563847118798918) (lf 1130522265135022122) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260743) (lf 1071975470918910040) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 1908921) (lf 1116991671687872556) (lf 1908921) (lf 1908921)) (node (lf 6376005711) (lf 1117012562409242714) (lf 6376005711) (lf 6376005711)) (node (lf 2056437) (lf 1071957875511640072) (lf 2056437) (lf 2056437))) (node (node (lf 10403094675) (lf 954862086109429812) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 139646433361964) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 1130507969470382092) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 7305658333195195957270) (lf 2089087) (lf 2089087))) (node (node (lf 88520954929289) (lf 1008926172358901850) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200551866551) (lf 1116991671688364084) (lf 140200551866551) (lf 140200551866551)) (node (lf 1585320401054597152) (lf 1103473178908606496) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244315) (lf 828755801064947750) (lf 3244315) (lf 3244315))) (node (node (lf 10625756950164884619280) (lf 7822239225953552613400) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14027382921) (lf 9371981919621785370682) (lf 14027382921) (lf 14027382921)) (node (lf 9076843046387410583718) (lf 16845832286) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244369) (lf 7969930299621600002122) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122439) (lf 810731499300257799) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 1026922976333217836) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 9372063005305799114848) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007269) (lf 7674512144379207122956) (lf 2007269) (lf 2007269))) (node (node (lf 99516071190675) (lf 1116991671687872519) (lf 99516071190675) (lf 99516071190675)) (node (lf 136901614297269) (lf 8264979113515059462196) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762026649) (lf 1130507970007253012) (lf 136903762026649) (lf 136903762026649)) (node (lf 2105569) (lf 8781505945485701529622) (lf 2105569) (lf 2105569))) (node (node (lf 1269787) (lf 1035953265466703883) (lf 1269787) (lf 1269787)) (node (lf 6644359235) (lf 954863183674900534) (lf 6644359235) (lf 6644359235)) (node (lf 7181492323) (lf 1103509462792863776) (lf 7181492323) (lf 7181492323)) (node (lf 3162411) (lf 1044926379995152422) (lf 3162411) (lf 3162411))) (node (node (lf 3422871587) (lf 8486421091800106762264) (lf 3422871587) (lf 3422871587)) (node (lf 1044953874094915720) (lf 9150621000632472748108) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16712016103) (lf 1130514570432561222) (lf 16712016103) (lf 16712016103)) (lf 3473755))) (node (node (node (lf 1155085) (lf 1116976279532273688) (lf 1155085) (lf 1155085)) (node (lf 3691405331) (lf 1008922871206674476) (lf 3691405331) (lf 3691405331)) (node (lf 679955) (lf 1103463281693196296) (lf 679955) (lf 679955)) (node (lf 16712130743) (lf 1044936278015803404) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677910035) (lf 100064618741814) (lf 1677910035) (lf 1677910035)) (node (lf 16711622809) (lf 8043735278220454035508) (lf 16711622809) (lf 16711622809)) (node (lf 9224362949183415074970) (lf 134702523662358) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3383707) (lf 828750302701420570) (lf 3383707) (lf 3383707))) (node (node (lf 10805797005) (lf 136348502524010) (lf 10805797005) (lf 10805797005)) (node (lf 55531042021381) (lf 9150611981338590085174) (lf 55531042021381) (lf 55531042021381)) (node (lf 130307497681061) (lf 1130507971215212582) (lf 130307497681061) (lf 130307497681061)) (node (lf 3391803) (lf 107764488323140) (lf 3391803) (lf 3391803))) (node (node (lf 15369281699) (lf 9371927857734559154200) (lf 15369281699) (lf 15369281699)) (node (lf 119860459299010) (lf 9371954912317672259668) (lf 119860459299010) (lf 119860459299010)) (node (lf 15906668748) (lf 1130534362850115672) (lf 15906668748) (lf 15906668748)) (lf 3424615))))) (node (node (node (node (node (lf 286725) (lf 3342697) (lf 286725) (lf 286725)) (node (lf 125906229436549) (lf 9150593950447406153752) (lf 125906229436549) (lf 125906229436549)) (node (lf 42336231399437) (lf 9371972926716181774420) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929839) (lf 5534689829625983565832) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 13758472325) (lf 102258474057739) (lf 13758472325) (lf 13758472325)) (node (lf 12550856883) (lf 1144030862041055276) (lf 12550856883) (lf 12550856883)) (node (lf 14698569923) (lf 1130491476527284232) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 7305586274501646270484) (lf 2039929) (lf 2039929))) (node (node (lf 84022336846697872777953286) (lf 954865381221548043) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576050203) (lf 9150539922645040398388) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305045) (lf 1130511268676403222) (lf 15101305045) (lf 15101305045)) (node (lf 3293449) (lf 101165405290522) (lf 3293449) (lf 3293449))) (node (node (lf 14832377997) (lf 139647037456496) (lf 14832377997) (lf 14832377997)) (node (lf 14295802051) (lf 100063075188790) (lf 14295802051) (lf 14295802051)) (node (lf 9003074083391570215076) (lf 1130522264866586662) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309887) (lf 1044943977549987910) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335443) (lf 3424627) (lf 1335443) (lf 1335443)) (node (lf 12416508069) (lf 9372062965723380514840) (lf 12416508069) (lf 12416508069)) (node (lf 130306155323533) (lf 9371954915616207143002) (lf 130306155323533) (lf 130306155323533)) (node (lf 202317723713640) (lf 828752500516749320) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 5435957261) (lf 136348502523948) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 125351842578476) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834291348) (lf 1103509461182251016) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056379) (lf 828747003898052630) (lf 2056379) (lf 2056379))) (node (node (lf 18143619751945) (lf 1117004866834595916) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823216672799) (lf 1026919678201331764) (lf 69823216672799) (lf 69823216672799)) (node (lf 8523603999) (lf 1130507970409906202) (lf 8523603999) (lf 8523603999)) (node (lf 3277077) (lf 8781541979780278698016) (lf 3277077) (lf 3277077))) (node (node (lf 6375858207) (lf 6862999526919656341528) (lf 6375858207) (lf 6375858207)) (node (lf 12027736546106338197510) (lf 8412724206189379584058) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805324288167) (lf 138001461477438) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244363) (lf 936856480941473860) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 981884780365135916) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 8486529217773582450784) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 5534689831825006821388) (lf 2023651) (lf 2023651))) (node (node (lf 14161207443) (lf 1008905281637974068) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 8043600170231632674868) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288921) (lf 137998105296908) (lf 6510288921) (lf 6510288921)) (node (lf 1720444884026638398) (lf 882806692101259286) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 119307817394325) (lf 1117012563415990362) (lf 119307817394325) (lf 119307817394325)) (node (lf 17248542905) (lf 8264979114614571089974) (lf 17248542905) (lf 17248542905)) (node (lf 1153045214430691536) (lf 1103486373048336416) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3211553) (lf 936849888703545382) (lf 3211553) (lf 3211553))) (node (node (lf 10805829785) (lf 9371765728147973521432) (lf 10805829785) (lf 10805829785)) (node (lf 15638077637) (lf 1144016568390123578) (lf 15638077637) (lf 15638077637)) (node (lf 66527500755045) (lf 1130511271360757822) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473749) (lf 1071984262045827166) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9739988966106397196292) (lf 837753097467133963) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449468971) (lf 1144016568389681196) (lf 7449468971) (lf 7449468971)) (node (lf 12396716473473078771728) (lf 1117018059967430756) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8121147495) (lf 828744804203675660) (lf 8121147495) (lf 8121147495))) (node (node (lf 12147957909) (lf 1144013269854748683) (lf 12147957909) (lf 12147957909)) (node (lf 16711622839) (lf 9150422829054728552500) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867454554264) (lf 1130531059751780372) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3227907) (lf 7969885235038023893014) (lf 3227907) (lf 3227907))) (node (node (lf 10404368998033136959498) (lf 1144039658738401380) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13624729795) (lf 8486484158687564480566) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 1130507971080994852) (lf 15504023779) (lf 15504023779)) (node (lf 3391789) (lf 8781541985277836836906) (lf 3391789) (lf 3391789))) (node (node (lf 15235063971) (lf 8412670144302153367576) (lf 15235063971) (lf 15235063971)) (node (lf 58829979607107) (lf 8412697198885266473044) (lf 58829979607107) (lf 58829979607107)) (node (lf 2040041) (lf 1130517869235929162) (lf 2040041) (lf 2040041)) (lf 3408225)))) (node (node (node (node (lf 548875) (lf 3457387) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 1026904285441196056) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495237412451287052) (lf 9371981933915436531796) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826438324327) (lf 666607517949919240) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647185) (lf 119852807585803) (lf 647185) (lf 647185)) (node (lf 12550824083) (lf 119853881704492) (lf 12550824083) (lf 12550824083)) (node (lf 46734814781461) (lf 134702523547656) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716307046488) (lf 7969714097152671875092) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 6715326495144419672198) (lf 1026922978682372154) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911211163) (lf 8486484157588052852788) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810645) (lf 1130514567211335702) (lf 1810645) (lf 1810645)) (node (lf 3244301) (lf 7305658338692754096160) (lf 3244301) (lf 3244301))) (node (node (lf 120956615032972) (lf 837753097467297816) (lf 120956615032972) (lf 120956615032972)) (node (lf 14295867589) (lf 1144014369366868022) (lf 14295867589) (lf 14295867589)) (node (lf 61029942616135) (lf 134702523826218) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195205) (lf 111063023206474) (lf 3195205) (lf 3195205)))) (node (node (node (lf 872488965) (lf 3408249) (lf 872488965) (lf 872488965)) (node (lf 1908903) (lf 954862082686615596) (lf 1908903) (lf 1908903)) (node (lf 8707800064226900869260) (lf 9150612001129799385178) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974931) (lf 8781397851398063046664) (lf 974931) (lf 974931))) (node (node (lf 1204243) (lf 139646432804875) (lf 1204243) (lf 1204243)) (node (lf 11437260579116744491030) (lf 126451354222636) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6376022087) (lf 1103464381473275916) (lf 6376022087) (lf 6376022087)) (node (lf 2105589) (lf 7969714098252183502870) (lf 2105589) (lf 2105589))) (node (node (lf 10330573015638421454868) (lf 1035944471588290644) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 96114251522628260181950494) (lf 1035926877456089140) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690018337) (lf 1130517866014703642) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277079) (lf 855785095276511268) (lf 3277079) (lf 3277079))) (node (node (lf 10671579287) (lf 8264952076524132401176) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177349128326) (lf 8486529196882861523002) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726941383) (lf 134703731900490) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391821) (lf 909835982688829510) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221666949) (lf 98965106622475) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 100063074762796) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448519) (lf 1035951067114553440) (lf 14027448519) (lf 14027448519)) (node (lf 2056403) (lf 6124985642184786214924) (lf 2056403) (lf 2056403))) (node (node (lf 46730922074131) (lf 1035926879402246196) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361651925142) (lf 819754095341912116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426865689) (lf 1103469879568367636) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153061709118619838) (lf 972878684648833046) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 119309428007049) (lf 1035951066443415563) (lf 119309428007049) (lf 119309428007049)) (node (lf 2105529) (lf 837769593765707830) (lf 2105529) (lf 2105529)) (node (lf 1153045214162190496) (lf 1130512368859136032) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3227941) (lf 1071957877524906022) (lf 3227941) (lf 3227941))) (node (node (lf 15100813465) (lf 8412553050711841521688) (lf 15100813465) (lf 15100813465)) (node (lf 15637979273) (lf 9150566957436944203852) (lf 15637979273) (lf 15637979273)) (node (lf 1621361843598311524) (lf 1130522266477199422) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3424599))) (node (node (node (lf 1188963496839159814) (lf 1008889888475185176) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11142328850567594852390) (lf 1026932871938015276) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15101206733) (lf 1117019159479058534) (lf 15101206733) (lf 15101206733)) (node (lf 1040503) (lf 828752500785184780) (lf 1040503) (lf 1040503))) (node (node (lf 12147925125) (lf 954863185621057590) (lf 12147925125) (lf 12147925125)) (node (lf 16711622837) (lf 8265060178308352278580) (lf 16711622837) (lf 16711622837)) (node (lf 1558297154224275530) (lf 1103469879702585366) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3318163) (lf 936831192174034966) (lf 3318163) (lf 3318163))) (node (node (lf 14698143899) (lf 126452897808486) (lf 14698143899) (lf 14698143899)) (node (lf 15235375299) (lf 9371927874227233570870) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 137999715909668) (lf 15504007331) (lf 15504007331)) (node (lf 3391797) (lf 936853188446388286) (lf 3391797) (lf 3391797))) (node (node (lf 8338730055520019054755) (lf 9150539907251877609496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113813212455107) (lf 9150566961834990714964) (lf 113813212455107) (lf 113813212455107)) (node (lf 58830516477995) (lf 1130534361910591562) (lf 58830516477995) (lf 58830516477995)) (lf 3514795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912193109417990) (lf 1035911484695953432) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 130306155323595) (lf 1117009263874408532) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773452495) (lf 7305586267904576503816) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 647215) (lf 126452897726508) (lf 647215) (lf 647215)) (node (lf 3557187605) (lf 1026943867054456876) (lf 3557187605) (lf 3557187605)) (node (lf 1531272257522401300) (lf 1103490769484300296) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 136904835801273) (lf 747678908312502292) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 819742003734659206) (lf 102263641948218) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1126002723126591642) (lf 9371927873127721943092) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332690034719) (lf 137998776385558) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211535) (lf 891813892027105312) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 1008889885857513496) (lf 2214846487) (lf 2214846487)) (node (lf 15369543813) (lf 954865383100809274) (lf 15369543813) (lf 15369543813)) (node (lf 61029808365607) (lf 1130512369530224682) (lf 61029808365607) (lf 61029808365607)) (node (lf 3162439) (lf 1071971072872398928) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 1409392645) (lf 1409392645)) (node (lf 1908901) (lf 1035926877187244076) (lf 1908901) (lf 1908901)) (node (lf 1695823) (lf 9150621008329054142554) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 972878683709308936) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 837768490630152203) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503480342) (lf 136347495776300) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12618104422856315781190) (lf 1130494775330652172) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 2007261) (lf 7305649325995941199894) (lf 2007261) (lf 2007261))) (node (node (lf 84122774184073) (lf 116557293158484) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292319) (lf 98963563561012) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457315872) (lf 1130534358689366042) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522841) (lf 101166076379172) (lf 3522841) (lf 3522841))) (node (node (lf 1318945) (lf 810731503327019032) (lf 1318945) (lf 1318945)) (node (lf 13356277897) (lf 9371972912422530613306) (lf 13356277897) (lf 13356277897)) (node (lf 9076870068535266394310) (lf 134704671424600) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539277) (lf 8781623065464292442182) (lf 3539277) (lf 3539277)))) (node (node (node (lf 188423) (lf 136348502523915) (lf 188423) (lf 188423)) (node (lf 12483649698) (lf 954865381221548076) (lf 12483649698) (lf 12483649698)) (node (lf 16040714439) (lf 1144037459111002208) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 7231790286609372577804) (lf 1728691) (lf 1728691))) (node (node (lf 10182836929063844724740) (lf 98963160465419) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416639157) (lf 7527109350565335220276) (lf 12416639157) (lf 12416639157)) (node (lf 123709622493337) (lf 134702523645972) (lf 123709622493337) (lf 123709622493337)) (node (lf 2105599) (lf 7305766419586253045782) (lf 2105599) (lf 2105599))) (node (node (lf 7969822186296669536392) (lf 1117015861950873696) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4765294659) (lf 8486421108292781178934) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 1103500666699710496) (lf 7181475939) (lf 7181475939)) (node (lf 3260711) (lf 7969903258232626429990) (lf 3260711) (lf 3260711))) (node (node (lf 3422855203) (lf 7822338305145354944536) (lf 3422855203) (lf 3422855203)) (node (lf 1044953874766020804) (lf 1026932872743518284) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 15638257893) (lf 1130512371275055172) (lf 15638257893) (lf 15638257893)) (lf 3359067))) (node (node (node (lf 221195) (lf 83571944275992) (lf 221195) (lf 221195)) (node (lf 3557187619) (lf 1117004865827602476) (lf 3557187619) (lf 3557187619)) (node (lf 6107603027) (lf 139646433362026) (lf 6107603027) (lf 6107603027)) (node (lf 974903) (lf 936849886958714892) (lf 974903) (lf 974903))) (node (node (lf 7822230218758660702340) (lf 1026920779659116598) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515673) (lf 918833287546896436) (lf 1515673) (lf 1515673)) (node (lf 1126020867820241098) (lf 1103473178237517846) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3482023) (lf 1044917583902130198) (lf 3482023) (lf 3482023))) (node (node (lf 120409073901723) (lf 1144040758250029158) (lf 120409073901723) (lf 120409073901723)) (node (lf 55531042021443) (lf 9371954895824997842998) (lf 55531042021443) (lf 55531042021443)) (node (lf 1603338648727339044) (lf 1130496976098770982) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3424567) (lf 909834889216999492) (lf 3424567) (lf 3424567))) (node (node (lf 55528894275589) (lf 981868288764755992) (lf 55528894275589) (lf 55528894275589)) (node (lf 981897982156300482) (lf 1008922871877861460) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1630361895557480490) (lf 1130534362313244752) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3424613)))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (node (lf 15503646887) (lf 1116976278525526040) (lf 15503646887) (lf 15503646887)) (node (lf 130305886871693) (lf 8486511200076538052698) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654017630414) (lf 8559964864919107715080) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1695903) (lf 7113900043) (lf 1695903) (lf 1695903)) (node (lf 1098979476296319140) (lf 1117015860944044076) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9003002018649834406084) (lf 1103500665089097736) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9187586568371679461560) (lf 1044936278552674324) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 48929945346069) (lf 1116994970222805003) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564735) (lf 1008905280094470196) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 1130494776270176282) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326223) (lf 101165807943712) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 83570400264216) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172895966150788) (lf 981886980462428218) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798886) (lf 138000118562858) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293511) (lf 127555697705054) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (node (lf 1908873) (lf 1144013269854748716) (lf 1908873) (lf 1908873)) (node (lf 7449747535) (lf 1144034160576118874) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 891787499318853640) (lf 2007267) (lf 2007267))) (node (node (lf 12013707411) (lf 954862082686615563) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 1144050653250650156) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288981) (lf 1130511268005314572) (lf 6510288981) (lf 6510288981)) (node (lf 69826438225983) (lf 7969741119849947774998) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715631349911) (lf 1035947770123173978) (lf 101715631349911) (lf 101715631349911)) (node (lf 140200551833759) (lf 1144013269855240244) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709890961617) (lf 1130494776672829472) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277083) (lf 855785095410728998) (lf 3277083) (lf 3277083))) (node (node (lf 1297089471455674384) (lf 8412535036313332006936) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15638143175) (lf 102262098444346) (lf 15638143175) (lf 15638143175)) (node (lf 9076870068535266164902) (lf 134705745166440) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342673) (lf 936859779476357194) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1237127) (lf 810731504870522904) (lf 1237127) (lf 1237127)) (node (lf 3020251149) (lf 1035930175722176556) (lf 3020251149) (lf 3020251149)) (node (lf 53331750395921) (lf 9150621013826612281444) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007253) (lf 7969660049559096819724) (lf 2007253) (lf 2007253))) (node (node (lf 12147925139) (lf 1116991672695062580) (lf 12147925139) (lf 12147925139)) (node (lf 1515703) (lf 8412553066105004310580) (lf 1515703) (lf 1515703)) (node (lf 16711950553) (lf 1130512368053829652) (lf 16711950553) (lf 16711950553)) (node (lf 3162371) (lf 7305793441184017317910) (lf 3162371) (lf 3162371))) (node (node (lf 50029859659795) (lf 125351439925259) (lf 50029859659795) (lf 50029859659795)) (node (lf 13356277955) (lf 954863184077553718) (lf 13356277955) (lf 13356277955)) (node (lf 6913024067) (lf 1130534359092019232) (lf 6913024067) (lf 6913024067)) (node (lf 3195179) (lf 1071947978162028582) (lf 3195179) (lf 3195179))) (node (node (lf 6644097059) (lf 918817894384107544) (lf 6644097059) (lf 6644097059)) (node (lf 1044953874766020744) (lf 1117004865827848268) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1908967) (lf 1130517868967493702) (lf 1908967) (lf 1908967)) (lf 3490139))) (node (node (node (lf 9887652990688889487364) (lf 1143997877296545816) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282405043) (lf 1026937269984591916) (lf 12282405043) (lf 12282405043)) (node (lf 6107586627) (lf 1103464381204840456) (lf 6107586627) (lf 6107586627)) (node (lf 17114783975) (lf 7969903243938975268876) (lf 17114783975) (lf 17114783975))) (node (node (lf 30238650343447) (lf 1116992772206690358) (lf 30238650343447) (lf 30238650343447)) (node (lf 1531963) (lf 8265096207105371308084) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 138001058545686) (lf 15101305051) (lf 15101305051)) (node (lf 3178761) (lf 828752501724708890) (lf 3178761) (lf 3178761))) (node (node (lf 10403094669) (lf 136347495776267) (lf 10403094669) (lf 10403094669)) (node (lf 11953868503918561476612) (lf 9371972910223507357750) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 130307497435301) (lf 1130511269750145062) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522875) (lf 1044942878038360132) (lf 3522875) (lf 3522875))) (node (node (lf 125906229436579) (lf 8412724187497681911832) (lf 125906229436579) (lf 125906229436579)) (node (lf 119860593516738) (lf 8486529211176512684116) (lf 119860593516738) (lf 119860593516738)) (node (lf 1957999) (lf 138004279394398) (lf 1957999) (lf 1957999)) (lf 3457383))))) (node (node (node (node (node (lf 548869) (lf 3359083) (lf 548869) (lf 548869)) (node (lf 1026919682161262724) (lf 9371954879332323426328) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535388872717) (lf 1035944469642133588) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574823) (lf 5903624711100845686792) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13691363460) (lf 112155286667271) (lf 13691363460) (lf 13691363460)) (node (lf 12282388643) (lf 1008926169741606956) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 1103473177297993736) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264484952) (lf 7969669061156398088212) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 100615582834835) (lf 981886982408585274) (lf 100615582834835) (lf 100615582834835)) (node (lf 32439015923739) (lf 9371900851529957670964) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305037) (lf 1103490770423824406) (lf 15101305037) (lf 15101305037)) (node (lf 3326217) (lf 7969903251635556663322) (lf 3326217) (lf 3326217))) (node (node (lf 87971266199692) (lf 1144050653854679160) (lf 87971266199692) (lf 87971266199692)) (node (lf 15369543875) (lf 1116992771199942710) (lf 15369543875) (lf 15369543875)) (node (lf 9003074085041038983332) (lf 137999850127398) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3350935) (lf 1071965575314260038) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3506547) (lf 1597587) (lf 1597587)) (node (lf 11208532105) (lf 819754091852234796) (lf 11208532105) (lf 11208532105)) (node (lf 130305886822541) (lf 8486529214475047567450) (lf 130305886822541) (lf 130305886822541)) (node (lf 202317723713616) (lf 828753600028393480) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 2214731785) (lf 136347495268363) (lf 2214731785) (lf 2214731785)) (node (lf 34638307680295) (lf 1117018059967332396) (lf 34638307680295) (lf 34638307680295)) (node (lf 6376071239) (lf 1130534357481406472) (lf 6376071239) (lf 6376071239)) (node (lf 2105595) (lf 8559982887014198624278) (lf 2105595) (lf 2105595))) (node (node (lf 48930482233365) (lf 981901276059746388) (lf 48930482233365) (lf 48930482233365)) (node (lf 11732412989545260630046) (lf 1026919678603984948) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 105785658228184424664121374) (lf 1130511268944838682) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162391) (lf 972865486751203360) (lf 3162391) (lf 3162391))) (node (node (lf 10805829787) (lf 7527082313574408159256) (lf 10805829787) (lf 10805829787)) (node (lf 13893165251) (lf 1008908578226700346) (lf 13893165251) (lf 13893165251)) (node (lf 131407143526599) (lf 134703329247300) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260747) (lf 972885277960503364) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11074117765) (lf 3473791) (lf 11074117765) (lf 11074117765)) (node (lf 58827831894059) (lf 1008906378532012076) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731143) (lf 1026943867859796064) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 5682263784414951669772) (lf 2023635) (lf 2023635))) (node (node (lf 12013756563) (lf 1008905279020367883) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 8264961099116549947444) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901657) (lf 1130534357749841932) (lf 8120901657) (lf 8120901657)) (node (lf 140204310388927) (lf 891813891356016662) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 119307280490633) (lf 1144034161180262490) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564833) (lf 8412553067204515938358) (lf 1564833) (lf 1564833)) (node (lf 1013430876934635680) (lf 1130507970812559392) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244321) (lf 972878685722574886) (lf 3244321) (lf 3244321))) (node (node (lf 1319065) (lf 7822257240352062128152) (lf 1319065) (lf 1319065)) (node (lf 14027366537) (lf 8043735291414593568844) (lf 14027366537) (lf 14027366537)) (node (lf 66528037642343) (lf 1130512370872401982) (lf 66528037642343) (lf 66528037642343)) (lf 3490133))) (node (node (node (lf 9739988966106397196292) (lf 954846692946640920) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228243495) (lf 954875276826345516) (lf 4228243495) (lf 4228243495)) (node (lf 14027448525) (lf 1144039658134306916) (lf 14027448525) (lf 14027448525)) (node (lf 991351) (lf 7305586270103599759372) (lf 991351) (lf 991351))) (node (node (lf 14295441557) (lf 837769595309211702) (lf 14295441557) (lf 14295441557)) (node (lf 136901614297241) (lf 9371783757939645825076) (lf 136901614297241) (lf 136901614297241)) (node (lf 1794139) (lf 1130534358286712852) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 891795195900248086) (lf 3252619) (lf 3252619))) (node (node (lf 10404369013426501148682) (lf 1144039658134208523) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 14161600707) (lf 981884781439172662) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 1130512369127571492) (lf 15369789635) (lf 15369789635)) (node (lf 3506477) (lf 7969903260431649685546) (lf 3506477) (lf 3506477))) (node (node (lf 11476983971) (lf 8486457120597125791768) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 8486484175180238897236) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076801099) (lf 1130522267282505802) (lf 61030076801099) (lf 61030076801099)) (lf 3440993)))) (node (node (node (node (lf 286739) (lf 3506539) (lf 286739) (lf 286739)) (node (lf 10846928735012479320070) (lf 9150611964845915668504) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1495239061920055308) (lf 116555749605460) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826438291535) (lf 5903633718300100444168) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 385035) (lf 123154362794028) (lf 385035) (lf 385035)) (node (lf 6863008549520194945170) (lf 119854284357676) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972254741) (lf 138001058430984) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775456473) (lf 720657310548230164) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 711652314142883974) (lf 1026922976333217803) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1126004372998078634) (lf 981883681927544884) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810637) (lf 1103496267982045206) (lf 1810637) (lf 1810637)) (node (lf 3260685) (lf 747685505382268960) (lf 3260685) (lf 3260685))) (node (node (lf 120957017686156) (lf 918817891967926296) (lf 120957017686156) (lf 120957017686156)) (node (lf 15369609413) (lf 8265060181606887161914) (lf 15369609413) (lf 15369609413)) (node (lf 61029942616103) (lf 138001058709546) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227973) (lf 972891881070067792) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 1409359877) (lf 1409359877)) (node (lf 12416508041) (lf 981883680853491756) (lf 12416508041) (lf 12416508041)) (node (lf 8707854109071898132620) (lf 9371972930014716657754) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 882806691161735176) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 819754097288069172) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 1117019159478976556) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376022039) (lf 1130485979237498892) (lf 6376022039) (lf 6376022039)) (node (lf 2105581) (lf 720658410059857942) (lf 2105581) (lf 2105581))) (node (node (lf 10330573011789929414664) (lf 1035944469373550603) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819325111) (lf 1035926877858742324) (lf 12819325111) (lf 12819325111)) (node (lf 53332689952801) (lf 137999044821018) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293463) (lf 882806693040783396) (lf 3293463) (lf 3293463))) (node (node (lf 12819095707) (lf 8412526029114077249560) (lf 12819095707) (lf 12819095707)) (node (lf 14027382981) (lf 1026922976736215098) (lf 14027382981) (lf 14027382981)) (node (lf 135805726941351) (lf 138002266783818) (lf 135805726941351) (lf 135805726941351)) (node (lf 3440973) (lf 8781560015069509140550) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13221798021) (lf 102263641554955) (lf 13221798021) (lf 13221798021)) (node (lf 12483649698) (lf 1116992771199516716) (lf 12483649698) (lf 12483649698)) (node (lf 16040730831) (lf 9150621011627589025888) (lf 16040730831) (lf 16040730831)) (node (lf 2056371) (lf 6272559594774731063308) (lf 2056371) (lf 2056371))) (node (node (lf 46732801122323) (lf 1035926877187244043) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076626847213796245654) (lf 819754095744565300) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769369) (lf 1130491477332590612) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153061709118554302) (lf 101165136855062) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 6789122479188201341064) (lf 123154362876000) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2105505) (lf 9371783759039157452854) (lf 2105505) (lf 2105505)) (node (lf 9445746396616225063072) (lf 1130514567882424352) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3162407) (lf 882796792738512934) (lf 3162407) (lf 3162407))) (node (node (lf 1335331) (lf 837753100688637976) (lf 1335331) (lf 1335331)) (node (lf 15638143185) (lf 9371927886321861476428) (lf 15638143185) (lf 15638143185)) (node (lf 1621361844068098150) (lf 138001460740158) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3490135))) (node (node (node (lf 1122437) (lf 1026904286984699928) (lf 1122437) (lf 1122437)) (node (lf 1466419) (lf 1035940071326973996) (lf 1466419) (lf 1466419)) (node (lf 123159329751244) (lf 1144040757645934694) (lf 123159329751244) (lf 123159329751244)) (node (lf 8523800631) (lf 828753600296828940) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295408773) (lf 954863182198259723) (lf 14295408773) (lf 14295408773)) (node (lf 12416622745) (lf 8412634130898297126964) (lf 12416622745) (lf 12416622745)) (node (lf 1558297154224275482) (lf 1130491477466808342) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326211) (lf 8560226081394077073430) (lf 3326211) (lf 3326211))) (node (node (lf 12550627475) (lf 126451354222603) (lf 12550627475) (lf 12550627475)) (node (lf 8338874188302428700867) (lf 8412724203990356328502) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 1103509463061299236) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 972881985465417790) (lf 3473717) (lf 3473717))) (node (node (lf 1351717) (lf 9371900836136794882072) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 9371927890719907987540) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630363545429098570) (lf 134704133816400) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3195235)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 9150620972045170425880) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 1144030862041284692) (lf 114912724082829) (lf 114912724082829)) (node (lf 17047609574) (lf 7674521149379438624776) (lf 17047609574) (lf 17047609574))) (node (node (lf 81605370723245044590002182) (lf 126450682658827) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557072917) (lf 1035951066443415596) (lf 3557072917) (lf 3557072917)) (node (lf 119311307530389) (lf 1130512367248523272) (lf 119311307530389) (lf 119311307530389)) (node (lf 9445854497302812360920) (lf 936849887495585812) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1253401) (lf 102261695397899) (lf 1253401) (lf 1253401)) (node (lf 483381) (lf 8412724202890844700724) (lf 483381) (lf 483381)) (node (lf 6510338127) (lf 1103509462121775126) (lf 6510338127) (lf 6510338127)) (node (lf 3244303) (lf 909828290536620064) (lf 3244303) (lf 3244303))) (node (node (lf 4228128799) (lf 1026904284635430936) (lf 4228128799) (lf 4228128799)) (node (lf 125908377247941) (lf 8265123232001670463546) (lf 125908377247941) (lf 125908377247941)) (node (lf 56631493189671) (lf 1130514568553513002) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211591) (lf 118759604600920) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483134469) (lf 3539321) (lf 2483134469) (lf 2483134469)) (node (lf 15637717129) (lf 98963160465452) (lf 15637717129) (lf 15637717129)) (node (lf 5436465227) (lf 9371981937213971415130) (lf 5436465227) (lf 5436465227)) (node (lf 1666396739890462770) (lf 101164197330952) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5570224147) (lf 918833285130780679) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091751) (lf 139646433312812) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104422856315781142) (lf 1130496974353940492) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 1941725) (lf 828753600967917590) (lf 1941725) (lf 1941725))) (node (node (lf 101715094462613) (lf 1117009264881107028) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114325175) (lf 1116991671688314932) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457250336) (lf 1103472079396962336) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162395) (lf 1044936279626416164) (lf 3162395) (lf 3162395))) (node (node (lf 53328528744465) (lf 9150395792063801491480) (lf 53328528744465) (lf 53328528744465)) (node (lf 14564335815) (lf 1035930175990972474) (lf 14564335815) (lf 14564335815)) (node (lf 9076870068535266394278) (lf 138003206307928) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178833) (lf 1044943972181196870) (lf 3178833) (lf 3178833)))) (node (node (node (lf 319495) (lf 83571943768088) (lf 319495) (lf 319495)) (node (lf 12483649698) (lf 981886979388424236) (lf 12483649698) (lf 12483649698)) (node (lf 1071971074416656582) (lf 1117015860944175200) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9224480056518695862450) (lf 7305577262904345001996) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182981044251920580612) (lf 98965107114036) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416639157) (lf 7822257255745224917044) (lf 12416639157) (lf 12416639157)) (node (lf 16711885013) (lf 138001058529300) (lf 16711885013) (lf 16711885013)) (node (lf 17249018081) (lf 7969849206241004863510) (lf 17249018081) (lf 17249018081))) (node (node (lf 7969822190145161576584) (lf 1144037459715145824) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 5033730115) (lf 9150503894947532996662) (lf 5033730115) (lf 5033730115)) (node (lf 6778806339) (lf 134700912590880) (lf 6778806339) (lf 6778806339)) (node (lf 3309863) (lf 936839988267057190) (lf 3309863) (lf 3309863))) (node (node (lf 6644080675) (lf 8043699234030272217112) (lf 6644080675) (lf 6644080675)) (node (lf 972891882010476680) (lf 9150611993433217990732) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15638257893) (lf 138001863393348) (lf 15638257893) (lf 15638257893)) (lf 3391835))) (node (node (node (lf 352267) (lf 83569997447179) (lf 352267) (lf 352267)) (node (lf 3959873587) (lf 1144026463994478636) (lf 3959873587) (lf 3959873587)) (node (lf 745555) (lf 1144050653250650218) (lf 745555) (lf 745555)) (node (lf 17114800375) (lf 972878683977744396) (lf 17114800375) (lf 17114800375))) (node (node (lf 1237015) (lf 1035927978913873974) (lf 1237015) (lf 1237015)) (node (lf 2039993) (lf 9150503893848021368884) (lf 2039993) (lf 2039993)) (node (lf 1126020867820241050) (lf 1130494776001740822) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3514795) (lf 1071939182069006358) (lf 3514795) (lf 3514795))) (node (node (lf 981886983952621714) (lf 1144040757645852683) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 55531042086981) (lf 8486529194683838267446) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603336999258325028) (lf 134702523793446) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506487) (lf 936856486981271620) (lf 3506487) (lf 3506487))) (node (node (lf 10773348927598900822020) (lf 981868289167409176) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 113263389532354) (lf 1008922872280514644) (lf 113263389532354) (lf 113263389532354)) (node (lf 13355938164155175485482) (lf 138003205570648) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3457381)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 1143997876692402200) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510062301381) (lf 1008926170412744794) (lf 121510062301381) (lf 121510062301381)) (node (lf 139654017630414) (lf 828750301493461000) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 13825720454) (lf 9060614188) (lf 13825720454) (lf 13825720454)) (node (lf 1098979476296319124) (lf 1144037459110920236) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002018649834406036) (lf 1130522262853320712) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445854496202495295672) (lf 891794096388620308) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 18143619768329) (lf 1144016568994218042) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576148527) (lf 9150593965840568942644) (lf 34638576148527) (lf 34638576148527)) (node (lf 6376087631) (lf 1130496975293464602) (lf 6376087631) (lf 6376087631)) (node (lf 3178773) (lf 1044936279357980704) (lf 3178773) (lf 3178773))) (node (node (lf 6375596059) (lf 1116976278525018136) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 981886980865081402) (lf 1630279) (lf 1630279)) (node (lf 131407277777123) (lf 1130531061228175402) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342663) (lf 130854232637534) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279761125512) (lf 837769590141796396) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5302214727) (lf 1117012562409291866) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 8781541966586139164680) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 981883680853491719) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841239) (lf 6863008549512073887796) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901717) (lf 1130512367516958732) (lf 8120901717) (lf 8120901717)) (node (lf 1720444884563640414) (lf 747680007824130070) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 119307817394327) (lf 1035947767908483083) (lf 119307817394327) (lf 119307817394327)) (node (lf 1144019321196298398) (lf 9372062981116543303732) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 141302345441489) (lf 1130496975696117792) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293467) (lf 882806693175001126) (lf 3293467) (lf 3293467))) (node (node (lf 10625756950164884619280) (lf 8486322012608304431128) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14564253833) (lf 1116994970223198266) (lf 14564253833) (lf 14564253833)) (node (lf 9076870067985174806694) (lf 138004280049768) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375445) (lf 1071971067906211920) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1368199) (lf 810731499300257803) (lf 1368199) (lf 1368199)) (node (lf 1351104630041640972) (lf 102261695397932) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62128917192721) (lf 125351842627684) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007221) (lf 666609716973174796) (lf 2007221) (lf 2007221))) (node (node (lf 14295408787) (lf 1116991671687872523) (lf 14295408787) (lf 14295408787)) (node (lf 12416639129) (lf 8486340042399976734772) (lf 12416639129) (lf 12416639129)) (node (lf 15101272217) (lf 1130514567077117972) (lf 15101272217) (lf 15101272217)) (node (lf 3187075) (lf 882787996645490710) (lf 3187075) (lf 3187075))) (node (node (lf 50031738740763) (lf 125353386180708) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 9150539923744552026166) (lf 13624713411) (lf 13624713411)) (node (lf 7181459523) (lf 1103473179177041956) (lf 7181459523) (lf 7181459523)) (node (lf 3260715) (lf 972878685991010346) (lf 3260715) (lf 3260715))) (node (node (lf 11208532131) (lf 9150503878454858579992) (lf 11208532131) (lf 11208532131)) (node (lf 1044953874766004360) (lf 1117004865827897420) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16712016101) (lf 134703462727750) (lf 16712016101) (lf 16712016101)) (lf 3277151))) (node (node (node (lf 9887797105876965343236) (lf 98965106622508) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550840499) (lf 116555346772012) (lf 12550840499) (lf 12550840499)) (node (lf 14698586323) (lf 1130485978969063432) (lf 14698586323) (lf 14698586323)) (node (lf 17114783927) (lf 5903633724897170210836) (lf 17114783927) (lf 17114783927))) (node (node (lf 3691192343) (lf 1144014369970962486) (lf 3691192343) (lf 3691192343)) (node (lf 4228341803) (lf 8412670159695316156468) (lf 4228341803) (lf 4228341803)) (node (lf 14832853205) (lf 1103486372377247766) (lf 14832853205) (lf 14832853205)) (node (lf 3211529) (lf 828753601236353050) (lf 3211529) (lf 3211529))) (node (node (lf 14832328853) (lf 139647037456490) (lf 14832328853) (lf 14832328853)) (node (lf 11953940561512599404548) (lf 1035927976967716918) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9003074085041039229124) (lf 1130512369261789222) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211583) (lf 936857586492899398) (lf 3211583) (lf 3211583))) (node (node (lf 12148056197) (lf 8486511163792654336024) (lf 12148056197) (lf 12148056197)) (node (lf 1679437) (lf 1026937270387376212) (lf 1679437) (lf 1679437)) (node (lf 62129856929895) (lf 138004682096734) (lf 62129856929895) (lf 62129856929895)) (lf 3178857))))))
set_option maxRecDepth 524288 in
private def p36195 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x447c891905b223206bc87482cf043a2acc30b910f1555448e5d78d3322430d04691511f8d422ada699d1211a4a447c31d864f0c96190c35086a9156e0c8452582dd15660b2c111822d043a34cc2c08aab0b862a8a890d11f0c9e190c350905b224208a41699123156e0c845255123a24208ec6e8864b0c7608c4354823b0b020bdc5598aa30b922ad2890d05b223e193c32186a1059a2adc52583211b49447e3528a5e9fe716dc2dd8d7188aa186a5d7c64f0c861a8435283191fe62ebc6b8905b223206bc87482cf043a2ef45db8617221d35c65d783191a460d1c68d86a505ea08e4880911f139d2ebe18c8bae977f088c1654baf975e1a943518b9d1fe61a9c1a881cb174e144c6dd4baf8c76192c35486a5046208ec2c08baf05ee0ba45df8ae11ae22ef288fcceb023e320288ec66d0a321b0a88dcdc90886374a88cc6a10d4a445e0d7833ea22b00cc0344d7183e617246b851138b8a3f8282dc1ad20b54446016802f197605f466d510f8c0e41e2886c11f0236333c0bd8caa8847108c043510b8d424426227861a907f210441f903a8e431c8441d86fea20f347c2f58d2a9fdf3fbc6405105889e027a881cd9d09663652875c445088243aa880c6a10d4a06c415c833ea1ff02ec83950e98d421a9487450e3a1c633ac0c98ceea133426402b87190eaa025c30782168eb720e43ad50fd823e019287dc6a31b2e2f5c6ca50f98d460fe487283ff005a01fa87bc097213a415a87ac8290ea5334e67c8cd3191643ce08d8104a1e31d1c877c8290e0143b608f81b8a1d736045eb8d7ea1d30b7419f50e7813a0cfa872c6a317ae0fe465f84171bb9438e0ca819b1a352e163508b89170a181c5bf50e18d4a1a84327864303560d0c167833ea1bf36042cc8dda8e1720ec38550dd854a415a86dc6a31a3a34ac2cc8bd71a5143667e987f0a0d315d431b90690fe1435e1818b9ca1ab01dc02b81d92172092c3a890d390761d7284ed09d0ea5434602b90b8a19f064c04b807f219b1c4c41c8708a1970124043506795621d3e3008aac8de3112c83346ed8f3e025c378871c8dbf1d3c3ab86df0dda1bf43ce9094a1931c5c04b46e7812e1c4c38b86df0dce1bf43cc9095a12a01a2863c097074a1c5c862c8290f31430e3ab87e10f39430602b80591afd42fe10890bd839e095a85dcd59068636ea85cc1d9042142de1ac83a4a0cf1a8c83350b58b320e92859c02504ad42c62f5835909d20faa857cbd71bc142b63958104a15702d484d50a980ca000c08250a78896027a852d09f012d426e84d8096a14720a439550a1896633f284fc72b213b20a438b509b8e3242668038104a12f066c0cf8d14a12b001c1d2509380ea01dc68f46e380aa1b8a848c0550062029c08f908f80ca423604b9053a0a61bf239ec8130e79422e8418742a0db41b43a7508983360412843c8390e9d421641d8738a10720e43ca5081887201640cf907f812e1c4c36f87b70a22118283ec73920f720ec38a50798682370a83bc09f086a41d60dc809720a61d0a40ec64f0c86017402f82cf10391b8e05a80970e261c5436f86e30e861ce40dd851102c941ce0d79044a0e31cb44098754a0df041403287278e4e41b641c86fca0d720ec390506990822082833c41707f141960bd8cc6a0c71bb43ab50618396152a82fc843101320f4404505d8eae025c376871aa0b71a943519054a0b31a94129505783b2083a82ac0c102ed414e41c8712a0a31a8c2228441209f378c5eb8dec903b1a943508099067d1bd637a881ca09b198c3608fd59faa1a1a825c5130a65412622c8428a08f08045ea50458d4a1a8c0bb50438cc612ec34547798cba0e34285849c8df31be43bc50418cb2135c2ec8696a07f124c81ec7c70d161bde37b88348df71bec41f503b8cc61b0a81cc82d0edb20f43b650378cbe40da37dc6fb10561a2a81bc27d053d40d633d86590db20b8434d50338cc61a2a0f2c1e5005540c63e18492a05f19bc36142f381ca0bca3b8c8410ee10bce32c827f05e60a7a816c0e7031140ae239901aa05303fc15850278cb20bdc34d4825904a18da3e1c8310f851cce37b8732a04b1efc3eac8410fa9408e3ea884110551bce37987750561408631b87d91062209280fc7bf0f9321043e4501d8d4a0c44189828b04a1406e33a84c5203303fc25b50178c9618f47f350158a1617e41cb8428a0271afc311883f1082205a808c533201f20bc41887e6a01b196c2bf86b70939402e3688698a01311cc24841e383c6078418a4ff1862a2f7e0f0825097b70ccc1884bd986ca3fc25ebc45106ca0ff25eac65f05d20a725e9cbd317aa170c2e48bda97ab2f7c2e28bd897a72f5c5ea85c717a51a7e36b869e862b1a9418a500790261cb2802c27f0539400e04d802a83cb078c0f28656a0033a8c74484ab1d3d3ffe36c869e9ffb19e434e4ffb8a0e10ca7fcc4dd0d3d3fde32c869e9feb196433b869a9fe71a843528bc09fe311441fa4fef993213a46514fed840a07f40154feb8cd23fa6267868a9fcf143c35c4fe583ce093a7f1c3e30be53f8634485751fbf20b43f9c83d0fe53f7628386b89fb7195432381ad035e0b327ecc3e309e511ae235809e9faf1b047eac82b1fa7210441f4fd18cce131c3454fcf898612fc5fb4fcd8cd21a2a7e5c481090600aa7e4c4d913693f1e288847709d9) (ReplayFast.packedGroup 6 0x29c69cc05300d91e56018806484ab368412a8d72865741ec1958d651b0d0cae195809d0d4244a48a48d611a721e526b0c07700f245723cad1290f2a0cac0d381af0322014c6b08d911a7e029c08f914b012e1c5c8528829000642b28a5d129013a1a84135861b1b41429619581a7225234fc08f80a720a5358619581a71ac2047c1148d429ac335843ca832b035e0644029914b000644440828263214935860508d60a29706bc0c8809d00a61a848a58d6120a6025c13182650c36374a829c05320a535860ad8baf034e027435080a70152354c65986f11ac2353a8a5c15b175e064402980a1226a090c8475149a2520cac0d381af0322014c6e78d591b3a029c03b82632292025c38988390e86452a8a4c09d0d461a8489d8deb17ae3784223861b1bfd1e56195907b034e06bc0c8809d00a61a8c3ca8d871b9e356489480a7023e36746dd807704c608946b6803103a6424403286fd10721b7489d8deb07fa0d4c0808014a2770274350843f088637846ff861f8b62187a87ec5eb1bd51e5683d87951acb3594875d0591ae9359683d90eb1aca0cac0d38d3d023e06bc6bd913b0322014c03b8263211d43ae016802f196a05f46684d6780a600cc0334d658d4643aa3cac09d0d421e5469cc4490c3641423cac32b034e06bc0298d670f2a20e437e8d390062359487e8d469acb34e40188d670f2a20e437e91290656069c0298d651a7e43f605390fca12b09ac6d04d659ace1e644148717034e064403b8229229135862f591589a73359c3cc88290e2e069c0d7819100a6455c1128d611aca34e403b82632129455e6b3879910521c5c89481a7035e06446c7822300ee35948a4c05304c6350c84ac0a7012d359e152832b013a026402986a3212a45246b381df044a08846d7858917ae0ff46d583530749359e3518d6917ae12cc6b34d61a252363c1128d60a2930cac0d7909522ae44a48a4915d896643ea8abc6a31b922f5c8aac4b31b8d452603b90950656069c0c886a304c642446a78bd70966353284ad1290656056c5d781a7035e064403c90950bd6364469f826b1b1e08948488d60a12b0a941959095229212cc8aa85b11ace08946d551559ae608946e15149813a026435082210c3e077c6b9509580f244a419581a7035e064404e86a12292187c03c9129096616c46e38d4d212a36528a4cdd31aba368484ac26321210cae83d815b175e069c0d7905b0322014c67b8cef1a02345489480a7228e33e403b8263012e1c4c38b883910521bf43cc832b054a452468685eb212a34628a4c09d0132014c3518bd707fa34240148353044216241d2432ba0b634548a381af1a0241ec67b912919f2098c0d38cef014e06440298077012e1c6440987830e2e20a43cc871310721bf484a8d190d7a0caa84ac09d00a61a8430f85b10b12425468450a98a5e119283dc1a7035e416c0c8805320f645546778d011a2a029c13391472292025c38b88290ea61a9482b820f217a33e2837c6a520ae083c85e8d3e8eaf014c85487e10eae083c007800520dd455683d81a70322014c352915704ce45748aa8d59023e42a43f0875720ae083c85e8d9ca153014c382872f215145768ab826720f6069c0c88053014e0284659817d20b2333c69f811b015e415c8388104a2ab455c133907b0322027402986a122aa204c38c8755041e08540058589012e187c8adc44920a145568ab907b20b606bc327864304120b4c0ad8baf034e456c8aa915d22bd427684e8214a2bf1a843528b4f20b229441228d3ea2bb069c04e86a10d7a45628adc74922ae41ec82d81af0c9e190c10482d3034e027435186a116da1af48a591598c3635728abd07b20b606bc327864304120b4c0d3819100a61a8c35091111a8e373c053811f00ca1c04381882910261d1c8aa8b6d0a3206ea8aac7490322047c8a9c5110375454638c88130f05453e69f82551a71452e0c890eca0f741ec82d8d15228e06bc6808267034e33bc053815b175e064404e80530d461a848a480970e2620e4384914b195e00b403f83ff07f241646868cf90bd6453630d8d18a297416c68a9147035e340413381a719de029c0c880532292025c38988390dfa05f4665802f024a01928a4c07720b233e28a3c6a3088211146868bd71a1141ee0d381af00a60aac8888d47014e047c03286fd10721c4c83d914584c2450e82c8d90a0f706bc0d38d47014e373c0c880530d4612cc6e38bd71b9201e422080968f3f005404b907b0dc109560f082548e7f067403a873e8f1f20a43c747858f0e1e7a39fc32702c61e143f0873ea19b433404b5141907644fe38a8096a27b0c1483ec09720fa058a89dc0a7014234f40bd8cb484ab1a9412a5139a1e206e289bc64b0c861a847f9513580a6028403e8067226743bc3865131816a0412897c477225b1444277512b8a22312a894c6a51fc9443682d864f0c86053c87f82cc8ef720f43bd50a380a6029c0ca81b9020a428c3a350458d56411405d818f00f6416c8868ccb024a33ba893c7bd0f0e1c423b0c1c703111bae3b080150fc21baa892cd150d7a3462829d05300cd448e23a84cd207d1bde37b87c6a01f403c29a511f8cc61a22887c8430faf20f43eb482f906220ba38dc71b012d43a6692905b1a01348e82d8d229a671f3c3f688488f8320f43e04baf975e193c32186a11a66)) (q (ReplayFast.packedGroup 6 0xcac380912921260644029916722d2092469a8d1f1a4e099404b4cbd8bd63722124c249197934163008b9e999702d467c4249999609240da81ab22c233ce2598d00997b332c8b4916706561c0489490930322014c6798d05197a025a682cccb04920cac38091292126064438a883b0e72059405a915d1a0133ce665916922ce0cac3809129212606440298cf31a0a025a6e2cd9104ca374a682c70122520cac65ec1b3197a41e2679c71310721d0c665832b032206cc1a08d4321da332c04e86a31a2a13a468683fd222a0d7c6824ccb849245a48b3832b0e0244a4849819100a606c46e78d911ba6099404b871510761e8c66590b11b91332e19587012252424c8b4819100a609248b38dd31b22099404b809d0d460ff488a835f1b8932f61328dd6849345a48b3832b0e0244a4849819100a6352404b871510761ce43ae8d27197a06a48ba81631bae003c05880b50492332c111818119e6096c657517583521c048949174a24b424c35186a10d4a45d45d18169016a44928bac3051bad349e8b3832b013a1a8c8b583fd222a0d7c6934cbd997a0cac3809129212645a40c8805322ce352404b871910261f7c8ba8da11b3234fc8bc8d9d0d7a14bc2935179997a0cac3809129212645a40c8805322ce352404b871310721edc04e86a31b3234fc6ce84e90a5e365c23083ff07f145de08d8066a12b0ffc2304cbd8e0244a48b386a30d421a9465e916b22ee42546d05177a2ce32f48b59175860a0cac3809129212645a40c8805322ce352404b871510761ce438988390dfa01a40018162a2e702d40b151718d461a843528ba322df13a48b6c4b31a1945ae3809129065645265d791071a69433e2f583eaa12b365c8a48d9c9baf33e42598d9c9a93098c84a4cbda2d2459c19587012252424c0c8809d00a61a8c1fc84110de20ffc65e8da11b2609ac88a8096997b45a419587012252424c0c8805304c6025c6eb91151a4e32f4016916b219e06a46a4516b8966341288ac71310721bf402991149baf0cac3809129212645a40c8805304c6025c38988390dfa44546eb5169a2ce111c2228dfea2cf02748b2c6a10c35458e1fe8d96a2c3373c0d58d58a2bf0d046dd515d868233f28acd0ef0f75455e2f59151849a003c0b1461f8d42187a8a7c263060a0044009816907ca0932373c0530dcd451e5eb8deaa147047c85150db823e44c285fc713012d42d63788dc8a15b44a46ce4701813a1a8430d8700a1030c145cb4cb597ae371a380c701036232d4828d05104d209ac6bd50519b16099c6e94cb5a28e1c040d481b10656064402986a5196a34d46ae8dd31bfe414403a80970e2620e437e90811b42095c0f08d73a15a35ca840c32b1a6a01d40c8805320a2025c38a883b0e720274351830502c6059c00184e91bda2f5c1fc8de307fe433c66386f1210237d265ad1470e0206c419586a3196a361c6e78d2f217e367418290b50886111c857d0af1bd542d685f8d9d03b20cac69780750322027402986a3012e1c5438b883b10521d743cc824d0bd637ac5eb83fd1bc20d4c85a50bf865634bc03a8191013a014c35186a504ae00a40f083fd1ada37ac018844320dd32d622491470656064404e80530d4632d45d790592126347c88380970bd62f5c1fe871721b634a41a988290f320e92837c0971afb1c4c41c86fd00d132d622491470e0206a40c8809900a61a9403a80970e261c5c41c88290dfa1d4c65a8d7d1a7a34fc8a782570f2a00948378117054a04426bec449228e06440298075012e1c5c4148799196a35f438c88130fbe1c040d886a5217e450c35e915109d2094c6cb51518322149c296852f20b236548a6cd9b076e366285fc449228e06440298075012e1c5c4148799196a35f438081b10d46192c32186a10d4a0e7c2df90bf1af636048a4c6bd09d243e61808ba2a17f11240c8805300ea025c38b88290ea61a942cc90bf21731a8c3508d911b2e1af42748c369afb027402986a30d4a0f841fe802906a6095c6ba90b521f532d622491470322014c03a80970e32204c3c1871710521d4c38988390e121c040d8809d0d4645241fc83fd07fe45341af84590de232d485c90f8996b01d46be8cb5006601fa85cc0530b3242e28a6c09d0d461c040d881a9089206440298075012e1c64409878322920ff41a98bd70e2e20a43cc914d1a7a42d46a6514d8e021a8c04e81b1089206440298075012e1c64409878322920fe41ff871310721edc8a68dcb0a5e11828a4c1910d461a948a691491b91453635e83050651438635186a521c2351a8a5c5eb1739451e38081a903620cac35186a5014e02840548d1b1a8e35646ae8cb31aa641643788d3f21c3353c18285eb09d22e72380c7010d4a43841298cf8a0bb417410850e18e020274350914d0e0233dc1308d15228e0cac67586a30d4a4384686914989d2435e2f590d6a1c343841958ceb00ea064404e80530d462f5c1fe8d0906a60d7c2cc8d0500660e943cb8799107620a43708717002a025c05880a70142332c6778181195d438635281cf03b2095c67c47018e020c7407b832b038206ca856c03100d142968a880968e03429438081c11a8d429607b870121c241ee1a08d429acb001c0344823907a208c31b47018e02047c053819103711e560298794864f0c1419347018e8e20a4380811f1ac3) (q (ReplayFast.packedGroup 6 0x13a46f280a902ba37b48ad819f00ea092402986a10d4a115c1cf879b1b2e099404b87170e3220a440987530f0632c4858833f054a32dc6c082b71b5d32de0299056996313a4657cded06530c140cf826506511e6e04d815d09d237b48ad819f00ea092402986a10d4a44a412b8d81004a073c0f082691ad2025c01887130e2e20e441486fd0ea601941078117054a043419f9161055637220aeccb122161a840ae861a8e5b10dc02990b682bf014c1d2415d82be37ac6f884551bc20d6465b8dcf02ba36743968d7d212d1cb635282490d420cfc0af8deb06b210dc0298caf054a37ac21b80a900ea014c3cc879b1052204c38b872d012e09846c383470582356486d916082bb092435086a5067e0a946f880a900ea014c89482571b0e073c0f08d6d006201a437e88390dba00540ae8d00996f057c22a8de106b210dc054807500a61a840ce832b1b3a098c04b871710521e64657c3a5139f162430b432b80a61a9489482571b0e0784133832b1ad9057e350861b02be13a422a84531bb632bc8b7415fa2160924351815f0e03114c0b0d07b07f9057e0b08263139e13a40cf815f00ea014c8b08de5016a02a421d907c82c313a40cf80750d460584380845300460ff24e7c6a1221201740af82490e02098c375807509d23794054819f00a610ec04b871510761ce438988390dfa01741248163015a000c0338117021d1c06274819f00ea05844e7870121f505866f2843b0dc5057e0b08cb702be345412486a10d4a32f46e7833f054a428c85d50b58042095a83dc023013d057e0af86a308a60ff40118de78492027a0afc15f09d232dc0b082490d421a948b08dc9067e0a948518dcd9a9e0d0c6d7415f89d21a8c352830502be0084011809b04ae458a65bccb7197a373c6bed1011b7534066f88075086e41646ce826121ed32f6352830504a6367265bc05d02be13a46578cb188a64592657cdc9220236ba0afc6a5060a057c1298d26939f1a9412b80290d46114c1fe415f860a057c12491050e031114274807504921bac371c0530d4a365c6f2912901521b8a375c453013d1b8e12b8d8103c2099c30fcd690657025c0188d7c84931a8404e832b04920284054861f196234b4378861b22d5187e12480a90142027435186a50dc606ac30f90e50dd6459438089cf1b9e37ac6ff83052295273e38086eb04920284054809d0c3e439437181ab0d461a8435289cf173a2e8c65786bd197932be35086eb0d4a1a8c4e78ba3013a092405491650dc606a468c8df5095214646fd8541172d273e38086e3035606a41828d01139e12a46e649cf8dc606ac12480a90c3e1c041828dcb076e371a380c701049202a430f86e3035244a46ca8cf91b3a3664254915c8dd7092405080a9013a187c87286e3035232bc3758deb139e12a46f349cf8c3e027412480a1015243943758de5076e376a375c61f0dc602743808249014202a48b2904f2252349c0d590b1060a06a465786a509d217ac6f086eb1bee048c0e289ce8dd7092405483b71be1187e37181ab0352092405480a10e0244a435186a10d4a459c30f8dd70dd60c145ce8ba319e617ac35e8cb720f63452679cdff09663462375ccf31b9d187e8b386e3035206ac12480a901421c0489486eb195e32cc182907b0c3e32da83dc4b3198b33143788df09997331c3788df4996f37b46f586bd22e1187e38091290492028405486e30dd606ac6598305035232bc05a916701160cac849835909d237fc2f5861f044635b2659cdcf1b9632ec27490b4995f458465786f11a211bae6ce8cb71b3213a43788d968dc70924053907b0492029c0508cb30152354c3788701225234fc8b38d5d21c2356230fc0530062074c375824c84931c04195809d0d4609243718d2917ae187c8b546e384920cac38091292126064404e80530dc645340d481ab2276445404b871510761ce40b28ccb02ca059c05a83051a0145363809129229a459c04e8249227641e413283411b1d45368b3870104924454371832b2252424c0c88053012e45341a081b120f245cc8b48d430d462f5c19587012252424c0c88053012e1c5441d87a30e2620e437e86e319fa047c8ba90cf1b5d45d6029800700cd45ce1248daaa2d31c048948d8ea29b1c5441d87a30e72424c0c886a302ce0594008914d060a371c6e98bd7219e37228a6c71910261f7c6c88d951a7e36746d086bd0a4e14bc296914ca2bb0edc6cd471d8e3a025a371c24906561c0489490930322027402986a30dc606a40d590b12276349c88a8305012e1c5441d873922ba2f5c8b991619a2a13a4686504f9bfe13a4827515d845236aa89dd13b04c609946e3861f1ba544ee8948d911b2a187c6a44dc59a923712371c24906561c0489490930322014c6939115227606cc8ae907904ca025c38988390e861b8c68a90ed1ab11b8e38091290492349c195913b0366457483c8265222a424c0c886a309d245845eb8d4f0dc634328b0c24906561c0489490930322353468486e3823e1b8a8aec701065606cc1a08249013a187c6d5513b8e02092488a91291a4e0cac849819100a606c4858830504c6025c38a883b0e72058c001832b0e0244a4849819120df014c8375115813a1a8c8b2915b1bc244ec8a343298d7a0ca2827c6a3209d42c63518dc71b9e2f5c2748dc89a4f43ec2748d9c8493) (ReplayFast.packedGroup 6 0x1a8c32586430d4237846f185bf0d7a30f43aecc370bfe31020b0c19d086a01d4352845308aa376c6bf8267012e1c5441d87390eba1e8c0b083e7229e094c6ca416187fe10042018dd5219632fa09bc15d00ea014c351864b0c861a841cf8439026e459482885bf02c2373c6bd8dd3033e33420b0c13722ca414421c80750492014c351819d012e058438b88290f321c5441d87a30c860e7c32585bf0872057403a8cf702be376486f8599219e43aa6ecc71710521e6421c815d0c860e7c32585bf19ee057c38a883b0f4601d46ff8ded1b16129c1f385911bf6100470083c91bb133de35186a106b20e846f58ded19e71af461b475788b21a9c355854b02ba1a8c3528dff1aba09542979080826f10e41cf815d00ea014c351864b0c861a8409b8dcf1af6067c3ab8dd320a216fc668c599012e30dc61887130c0220e43db851908c91d5e21c807500a61a842298dc90eae273c39647578f3220a438b9145012d04de21c80750492014c0ce8dfd20a2025c38987150e2e20e441d88290dfa1ce43cc8757026e425408b813300ce001c017815f19ce16646684137813605740ad82490d56193c3218df3022a043c165813703111d5e03a819d00a6025c38a883b0e7205740ad86a5224a33cc19582570966073c3ab8cf6a16300440b250958136193c321811306960b2a6fec19d087201d40298dfd012e098c13390ea9bfb114c21c86a10e2a1c5c41d88290e721e6419489cf02bd37ce0ce8075015a0592194c19d02ba01d4008835902d20c141944d6582b61a84352819321c6351c160833e9a7b1a8c1fe4ccba0b236623c1c7390eba1e0a036c06d198b43c40df4cb180a635923c1c30504c6067403a91568eaf014c66242558e2e20a43a9871310721bf46d091291b160c74828824900a61a9412a81d10f2a095c10781170042009415282ab021a3462371c2ab0ead0ca688586e282bb05741948783196232cc8af8dce998b166482e4cb3998a01d40ce83051965331605080a9198932ce3518bd71bfe3784223826500a6025c38988390dfa1c5c41487990ea632cc38a883b0eba1edc12490b71be2332c0af858d045a37f2665c2650d460d4c00983fb049a0ffc680860108c532ce6ff82651bc2111c12480530c96190c3528d870b7e07642cc821712220e9415282ab000e34540338117022532c61948cafa0b236723c1c15d065237fc124864b0c861a946f58783014e02a46ac8df1068e373c82c8d9d0bd60c1448a809f089a378465785b51bfa16345db4caf847636ea5ddcd871bfe192c32186a51bc216fc2cc8bb68f070ca46f587831b9e0ca48af478382ba0ca46ff844300ea014c0ce826b012e1c5441d87390eba1e0c8948d9d0bd60c148a8478382ba0ca46ff844300ea0674029826b012e1c5441d875d1b0e41646ce85eb060a0764126432982ba09241948caf1a7a1e0c659815d22b601d40cf8caf065234f43c18dd304ca014c04b871710521e6438988390f6e092485b83031996092485b86a317ae1aac35086a70d4a14845e08cb11ae617fc5dd4d738d4635ca665cdcb068236ca5ddc51108c91e0e0cf8075060a1a8c5eb8783014202a466586bd177602a4124805f013e112c3518bd71bba16341168df29777192c32186a10d4a2eec6bec22d0b691e0e13187829ae7057c1a98511212a0fea3c1c6a317ae1e0c35e8d7c8f07456c02980970e32204c3c1871310721bf402f86a317ae378c290832d054a1b9c2c4822103be35ca69ec329049242c469e8cb3814e02840548cb3215342dc1a38d529a7b05748ad8075033e32bc8588dd304ca014c04b871710521d4c38988390f6e190c351832917ae192c2df82490d561a8435386a5216e42ec290830317762f042ff8d3d1963371c1a38d4d0a9632c269ec599215235ec1a38d3ca17742ec6ee50b78d4642da85dc2650492014c35086a51b06372c0ec8599067e0a9410b50b182ba190c351832917ae192c2df8caf0d421a9418290b10d7a2eec5e085ff178942c66c586430d462f5c32585bf0d462f5c6f18521216142de2258160a1631a843528bbb212f1644700823b1b8532be82c8cae9ba741e46e94caf995e1a8c1948bd71b22440c67c91011b1d32be194815d195e41ee8948da10d7a0c04680c6a317ae35f2657c15d0d4a1e6c12986bd02ba190c351832917ae192c2df86a10d4a349c6ba859906022eea3cdc6a504a63682194c15d09d237b48ad819f00ea092402986a10d4a41646cb82650f3632bc6e4833f054a373404b87170e3220a4409872b0ea61e0c68083289b9b029c6e64caf9b2e1a8435283050d7a247c04f479b82ba13a46f690591b2e09943cd915b033e01d4029844d195e025c0538d4f068e372418286bd1afa35b265bc34b1b5d32be0ae84e91bda41646cb8265033e092402986a10d4a1c5c414872b0ea632bc6e4833f054a32dc6808d80995f1c644098783195d35f635086a51782192c3218bc5045a17fc2da8bba9adb37b432586430d421a942df90df17751e6e2748de5015205746f6915b033e01d412480530f36187c6cb8265012e1c5c38c882910261d4c3c183291ad3017c04f4d0185820d1c8b090db1a9d32f66f286ab0d421a9c352854b1a9e32c62978baa8653099412486a10d4a36041948dc9067e0a9465b461f80a61a9489482571b020784134861e8f37)))) (q (q (ReplayFast.packedGroup 6 0x166435186a1186230dc300815e9b57372c6fa8ccb1b0637c26ccd10b026e02a40ae82490d461a946e58ccb060a241c04f8d99045236ca6ccc4550d46192c32186a506562e6c2dd823b1b65364e17182ca82cf01d40b34d65860a0aac5a14d4d8bba16ea688c6bd0b3230da0afc6a30d42310461c860d186504de124813700be057c12ac435013d057e09b824902be06746b283470651057e0af81372252017c12486a10d4a09546c98347067e0a941608de700ea014c6598d0504ca025c38b88290e5634442268d4c9a23014c6a990db1a21364e12a815f026e44a402f815d0492027c38ac715196634146c48d831a8536266e5844d1b8d360e35186a10d4a0c1435e8ba29a0b1c546fa844d1bc532ce6cc844d1b291c5622784551bb9095612a8cb322ca1c52659c255026e092435086a5067e0b040af8cb30e2b41e438a84b322bd1c5612a813704921a84352833f0582057c894815d00ea014c6888cf9216e09946868097103a058438a4cb3889e187c3aec4b31a21095609b8d0502be04dc894807500a6095430f8dc5012e373c38a883b0f46057c659861f889e37c212ac15f026e44a40ae80750492014c30f8dc5012e1c5441d87a304aa36446e58dd3216e20746e4425580ea014c04b871510761ce40ae8dd502ba1a8c35086a50eba095230fc075089e372c30f8d989a871a8c3528de11b3a37fc5eb8305229637aa659c1372252057403a8dff1b3a32cc40e8dea82bf057c09b8d0580be379a0afc1372252092435086a502be0c741a3833f0682359415282c11a0a360c6a190789a9b342486d8d4c9a8701d40298d8f04ca025c38b88290e5633f4898811f1a85360e22a8daa9a0b057c09b82490d421a9419f82c1068242848af481d86b2433a3abc6a30d421a945d18519172d057e1948757026e44a40af815d0d461a9440e8d911b8e374c5eb8cb1a1ae372240ec1372252057c6e2807500a6025c0ae86a30d421a946f9881d1b3a0c145ce8d051745207635186a10d4a1d723abc1370eae067440e4757826e44a40af8dc50eae373c09b912902be371403a8053012e1c5441d87390e2620e437e875702ba42b41828169000601a23abc15f026e1d5c40ec2291b491d5e03a8053012e1c5441d873908b20e7c22b815d1baa41ec09b415f826e44a40ae807500a61154194815f1b8e365430fc30504c6025c38a883b0e72059a194c19d033e373a0afc07500a6057c04b83290c3e098c6d2461f826e44a41948d8e82bf114c35089cf02bd0ca6114813682bf1c5c41487990e2a20ec39c872d02be0ca46e44137849204dc30f8757196241e48ad84431be242dc6f5475788721d5a30fc61f026e09241a0881d013d187e09b83471b06187c09b83411b2636ac2268db28c3f04dc1a38d83026e187c83c83411af2366c22c82490d421a9419f82a5068e1aac353854b1b12457a6cdc341068e350a6c4c07500a609a40ae86a30d4214bc6128c1f0c1a36226c9c61f026e41e41a08d7904921a8409b86a5067e0a9403a805304d216646c4d09d012d187e09b83471b0611541a0861f1b55360e0cf81931ab1187e09b83410c3e35e265ac26120ad187e09b80750c3e09841a090591b1d187e12486a10d4a0cfc1528053012e1c5c41487990ea60cac0af8013042d04de0ae82490d46187c09b843522ca446c6c18cb4826f187c6e7861f02ba09240cf813722ca360c6e38d8580c2027a6c1cdd31af633de351864b0c860e7c2cc85bf127a027a09bc1370c3e372c6bd807500a6112c226844f1b92371c8288dd306b21664863461f82ba187c3518cb122b637fc2238443228e32fa658c43522c9187e0ae82490d461a8430f91651962361c6c586bd128e027a658c19d00ea014c30f916520a2025c65880611bcd32c60ae86a30c96190c35085bf197e37cc2cc8c31186e1804619461f826e057435186a10d4a187c8288cb119a211346f88df50d7a2e8c1828cca99630574351864b0c861a841cf85bf1962361c6c18d8b0d7a30dc253858d1b0a0f3c6c44cb1833a01d402980970e2e20a43a9815d0d461a843528cb10b322e6c61b830506421af46ce90bd042d32c60ce807500a6025c38a883b0e7205746ec461f833a04dc03a805308a6113c22a8de51b0637741ac8267012e1c5c4148799074a0cae35089ce82c320ec3d1413782ba01d402986a3026e05843ab861f1b9e371c0cf8bd71b9245948288dd3012e1c4c38a883910761bf43d18cb106551d5e351843b086e42ba30fc161026e05748b29051197e01d40ce8053012e1a8c5eb871510761e8c0ae80750d421a9467b861f060a2e8c3ab90cf1bf51d5e3ab8caf8696370a30fc6a317ae1c6440987df0e2a20ec3d1819d02ba01d43508255195e1af4293852b1b26187c1f3845b1881364e87d8d9b07ce0ec42008d92a10301d41338dfd80a6025c38988390dfa01a4002905c82c304dc0ae807500a61a8c21a81611b9e371c0cf8bd708aa37248288dd3012e1c5441d87390f4642c4195d0cf2285058621a813702ba01d4029819d02c2414404b832b19a137ee35e8dea8ebb1af487c432b8d462f5c38a883b0f4605743508cf71be60cac35e8c3d07561d72195c19d086a057403a832a9be71c5441d8739033a057403a8dd984aa3756182816686570cac6f590cf1b3933de38988390dfa32c2668c15d197f) (ReplayFast.packedGroup 6 0x35ea124ccc31b21091e35383510d4208ec09bd1370c2d020e389808304921a84352833f054a0d1c09b424390261c9209bc6a30d4a09240bb80ad20b604dc12190a303463562121ccef0332345209bc083026e090c37682490d421a9419f82c1054a44a435183470e2605dc5c1872b015a114c3ae826520f1090e0418249014e02a48544137810604dc5d782490d461a8435286ed22520cfc15282c104861e6c6e6879902ee02b41a3910b0eba17ac83c424381061bb412486a10d4a0cfc16082b722522e8435186a50de209240bb80ad01061a8419f82a5026e2ebc0318347208a44343ae824704862632378c6a1026e1bc430d8ceb08aa32ce69784b31a512e86376871317071a8c352824902ee02b404190ff0d420cfc16082a52252017c02983470e5641143ae843500ee41dc04b8ccf005e414a3ccc0a7010604dc1a38d1a8e27020c09b91208ddb020c09b82490c9e190c35086a5067e0d0469182ce82bb1e6468c4083826e2ebc12480530d461a940ae80831a4a43a46e981772222009c05d8cdb02361bb403b82650bd637241fe843508961e6c6e781a3211d1bb637680838492020c6b48083026e092435186a517061c4c5eb83fd1a52009c0bb471382ba020c124872b0e252e0e0ae808304921cac321864b073e16fc09b82490d4234d468e8d2f0d7a16644ba809e8e571a8c3528ba08de304dc8a44083826e2ebc12486a301061bc4894872b1a0a32cc2f58b831bb611346f2472b81360574894872b20b61a8c352824902ee0094665864b0c860e7c6be475d99f2428c69f472b826e2ebc1248d2d1a6a42dc88346f1826e020c0af815d175e092435186a520a21cac682875d20b605dc01280ad0176095c65985eb0de22e0e5eb90b71bb91bc6378879b089a376a3aecd2d089a34a2395c083026e092439590b71a5a1d746f8472b826e057c0ae9051175e0924351864f0c861a94389905b02ee0b4c01280ad0176095c37880a701421cac68085eb1a9e05ec660472b8c86192c1cf85bf1b3a33dc6794713826e2ebc69a9059220d020e04d815d04921a8c32586430d4a020c3898b8320b605dc0128ccb0e562f5c6be472b88b20eac22b4713826e020c0af815d20a202a421a824900a61a8c3528b8320b605dc01280ad0176095c37883e117ae43ec6bf8d0919ba01dc155811b21351bc621a8137175e014c3788077012e1c5c414872b19a217ac6c08d0d0e26337a668c0531a32339c3898d8a8de310d402980630de235d467c80790556025c84f8cd2970704dc5d786a30d4a34a469a8bd704a6441a041c64302ba334482d808301361a8c352824902ee0094325839f1afa332a3ccc5eb19f11c4e15590f28107416c327864305a60e7c32585bf0d4a1a8c1248177004a095c6a480bb015a009c0548459086a04dc5d7805302be115c1fd83ff17061e646eb8077012e1c4c41c87090f6e118c23085290a5e1d5c122808319c217fc680d0651ab9338635186a10a3230da5c1c13702be0e7c321864b0b7e352402986a11bfe36746c38d1519c201dc2cc81d90556046c84c8b828f33352405480530f3233dc03b907e99ef36842cc8d748f330e7c321864b0b7e3524054805319e601dc3cc4cf38d4236846ba8cf90d7a0aac5c14cd1826e2ebc69a8cd12252347c8838d2f0d7a0bfc6804cd1826e34d41cf86a30c96190c35085bf1a3a16646978cf3026e34d468e8599073e190c32585bf04d602a422c843500a61a840af84571a5e1af44bb8799812e1c4c38b883910521edc3cc8d729997193c321822104520b32661c2671ae9057609b82490d461a940ae8d2502ee007c04f813721d211548aa8dce974305dc4e7c01f013d0576350910b0f36057430d479b826e029c05080a91aa6330c0bd8d2c82bb04dc0af845508a610d43cd826300ee442c02980970e2620e437e89cf02ba2e824e7c1370492014c35186a51a52416c0bb8d0901763374017917682bb04dc0ae8d2b1bd6416c8b6479ba21609243cd91291ad204dc68f905b19f211546ce84b3139d32c684186fc8ddb04dc12486a30d4a34943768d908f374594665813708a611543cd89cf0de2057c1338cb0999702a46654cb1886a04dc0ae8ba19a5a187c3aed05b0eb9273e09b82490d461a9469486ed1b291e6e09b82490d461a9468e86ed1ae91bc609b82490d461a946958d970ddb42cc0bb415f8342069468a905b1a5d057635089cf00a601e4376872c826f057409b80a71b3505760af824902ba04dc0548d991b561a8c32586430de2017c85b879b1ba6027c6e4844d1b1217ac1168dd10b6a1634618479b8492057409b80a91b3236ac85b815f0d461a941828b9d0f36360c87e479b8492057409b80a91b3236ac37886a50d4635a4226863b0c96190c35386a9044608a411685811c0216d434c8b99173617145d046f182be057409b80a1015236646d586a30d4a1e6c65d8dd30de232c265fcd7b1ba61a8c32586430b7e371c2cc8c308f371a8c12481370d4a05740af8305120e02a46cc8dab0482027c35086a50d462e8c5ce864b0c86113438a85bf1736183484b8d8a82bf09240ae8137015236646d5864b0c861e6c8a1815f00be44a46ce90b7013e113438a822d1b3e16d42c690b882bf43ac6cc879b049205740af8cf71b0a32fa0afc15d026e02a46cc8dab0c96190c22685bf19a2)) (q (ReplayFast.packedGroup 6 0x1fb43e347b38fda1eca3e9c81f10191ef640f87fc8f63207c3d847a9903e1fda377c8410ddd1e8e42088068f0f1e1c40a479b8f0e20123ccc7870f791e4e3c387928f1b1f84401478390261f7a3c0c8130fa51d2640987488ac720ec2b146e190761b823b5c83b0f1918de41386368ddf208431b45638fde158a136c76b04d9005637780148dd31ba400a46e58dca0052370c6e100291b7636e801480cb029c02980648ebb015c65a4757816a0154844415f8326057a3a9c67920811ce632c900a8d3f196434f47378cb23ff2395c6591ffd160632d85808543197c150422180be0882367c6a10d9d1b2e35086ca86231a9418846c98d421b22366c6a10d991a5e32c8696893f197424f44f78d4613da27cc6a309f113ee35184fa89eb1a8c27a410d80ba0432089c05d0225045602e811482230174088410f80ba043a2bfc65b0afd161e32d85868b07196c2c145858cb61612252c65d0949128632e84a0893b197424e44a38cba128a14fc65f053d0a8e32f82a2853b197c14e46998cb21a6234ec6590d391a6e32c869a86271a94189430f8d4a0c3a38cc65f2009020e0418ca28e2f020c64f46ed8106325a353c08318fd18ee36986b88a631d1c0dc451f8bf21ae2217c12b037504f602e81a9027a0432032d13900c9057e03a815e80db14c403643ad833a015c15591308657148428f90a506590ca603083ac864f099c02b819d064e415c3a988290f01091e3c387a8836720e439b415d815e046408240978106025c114822b191d025e0ae905b0106193c32182d3012e1cac31d86a720b6069c0bd86a30d4a05dc1a58643056e08f434c864b04661aa42c08329003e027c09b91371b5e06cc23382471b8506ce35586a9085e091c0d94329865233f215bc083191d025e041872b02ba1a9c15b8096826f1a8409b4329855635e204bc15b175e416c0418c891932321463f8267032e0aac04b8ca70bd61d5a04bc07900ae020c352910b19361bb421b80970e2e20a43a9832b042e073c0ec8257191505760ae822b06511c560d4809e8653020c1148c8e8423015c10842658e32025a0afc0b102c50576352815d02be459c129914882bf09940af8083193208e46d741b39bea331c700840317a5057e32786430e720b4c194815f073e057435281b304a61c54182875d0f311c566d08d7519f20aac38a47398652057c39c83bb0f051e6635186a516962d0c2f5904e8f07020c6538fef1946360c3abd05919151ce60ae81a906521a9c15b86a70d56152c04186a30d42329c7f78ca31936321435e852f18491bc626f854e8653459c0ae415f82be0996041872a82bf05740af809d22ca37b46f586bd1ada0c1482c8d9682bf057c0ae809d22ca1a94378825304c9057e0ae809d22ca1a9c0d4815f056f08e41a8426584ca3672123c6a1048e2e1430685ff17190926226809e848f1a8c5b28b7f07c62d520afc6430c9616fc04186a30d4232246538c971fde3444651415da0b20572040d0cd010105760ae832902be34920aec083048e09248a482b70e56193c32182d30d421a94182815d1b0234346f682ab1bf62d3a0aec3050c9e190c16986a30d4a1ce43ab8b9d02ba17ac1558d8a8eaf1d5c39c475d8eae350c6c18cae8eaf13a48b082ab1b0d1ce618286a30d4a2d0c5a584e90bd637fa395c73919251bc6378872a856f09248a4864f0c86091c1698d911aea33e46d082ab056e0e7c38ac6a30d42367469386bd16d90ade32586430d4a36542df8cf706022d22124c24701060924640805b0e2a32cc6754249848e0adc124861f80c21c52124c64f0c860b4c12490930e56187c39cc2391b49187e8b2910b060a187c39c91610eba1d5a39cc6a30d4a2d0c39c834b039a272407f8cfc8ebb1aac35486a522c213a46c38de105562d2c1f184ab168237dc1e584288c3f430435586a70a961ce48b0861f0eaf376c2598dea8e731a8c3528b430eae361c1558d148c3f10d427491611ab2187c05a80ab20f91cae327864305a6020c35186a5191231fc6498fef1ac90ade0418c8b00b60adc38ac455013d0ade8818cf8848f091c8a482b70e27017404f46f1860a1a8435286f10bd62f0435e8bba8de3190c32585bf1bc637fc274823d0e250ade12382b70de21cac15b82470de2424c39c839f089a1c546e48deb1bda0c1435e8cbc8e2b1a9c355854b086a092438a8dcf1b0e37fc6ac8df100ae02ac8a087828e2b1a8c27487150eba351c6e9852f0bd6307a3aec6a30d4a0c146c18b970a5e357239cc45708b208f439c8dc91bd637b418286bd1ad91ce639c8dcf1bfe0c142f58bba8e73190c32585bf09d21c543898cbf0bd6374a389c6a30d4a0c146c18b9b1b16164470046f181061a8c3528c931932329c18285eb1fde2e72123c05d013e020c32586430d4211541238c81047a1ce2123c247196e1bc41a58dba8de3091c15b824921261bc441d87510e561c4a39cc5bb0c2d1cae09d805d0c9e190c089823905951c4e27484552182442c02e80830d561a8c35086a70d4a32246498305174614645cb8545027e437408946f189d2115421a910b0f461c4c3788dcb1b8e0d641f383ff080632ec392c041010d1c4e39c84e90106375464946f18e7213a46ea46ed810632140558c9a856f020c64582391b1d09966d0864b0c8636542df8cf721710926124826304c2) (q (ReplayFast.packedGroup 6 0x35ee3ef88489aeb12f488e84930f8621126b9c2f70e5525ce07289729adb03ac4b9c2eb053d25ae176829e9227180436048cf893a225e328857e90230c741a8477d88fe1de23b4c77d12e601cc03b896b112e20443b4825f06360c640f788cf12260bb438c4d6988fe12726b2cff10e3134d636c86b89a471b64686c2f90d3525de0e5854892df144c29a495b89fe11fc24f4873839a1b6c2a7477d9a1a20b43be8977223e21cc4ad85c912dd3436439895b1012343268cc7c10fe615cc3188490929b11cc49fc7c1092124be23f84a290e721cc416880912d521ce439894d0efa25dc33184c30d1521ce49f8d231aca35a44978d191a6a13344394d698722129269ac93f039234d26b2c77d208625da6aec2010545356636d85449a6b0bd403881589a47348c3ed87d312d71df44bb807900ee25ac4b74cdb872e161249fc8970636233c66d893f019603c4072892f10e6133469a4d538db6344632f86b899b7354c66d894d09fa13dc68888969aa7032c3be89770cc611c423f892f097e40fa4b5c96b1a9f18042f94d4983960d426a1c5031a85351e3f285329a8705cc27b4d3f8722403266dccdb125e03c4467831b112d13c628984f09a6b01d403c8cd108ea40c43ec4d198efa40cc4bb4d158ed61ee266dc77d12ee13243318cdb19e720b43454cdb819601e403b87c11012124c31885f512d51df636a877c924703bc25147b58ad2159c015477d8efa1f6c3e986a11a6a1ed435c896b0cb634523dac77d0fb61f4c68c8d3519b61df43ed87d30f621f644178cf3129a01e403980770bf225ac49185f5081618ac22c81cb0d921ed42a74d3599e614244a64d2f80f201dc2f94d298c721ae266dc77d0fb61f4c66d4d258386027a688c31902e6244a680c0e7093d1ed633b84bb0d1625ca3beccf3129a348c03c80771a4a24fc3be84f50c8e1b242fe896b0c3217cc227880b0a8a20bc26e84df12e63f44439477d9a02248c694892f12de25ac693807500f201dc36486cf0cc219dc18e8973097e1ed43be868b105a20242fa86331a2134b6100829c8f6b01e40398077106e1ed440886871a57102c31085f29a0325bc68084f51a5634b43644d2b9a0234ac27a4d2d8c72198433b8d2d12e534ae1f786189a03191c6804d2999e625344b7865d08fe13d469486610cee25cc6978689105a1eb46958d2d124534be2e4895b09a60e4424e4d2d99e62534350896b1a5a202c41786b9082a17e42a2895b097617243434d2d8d42341428f895a9a5701e4039840b08b2134c2a24d2988fe13d43648d2788a61862692c07500f211dc2794d2380ea01e427e8505127e33444974d1f8bfa1b22688c3091a2134760a481889a3709fc1874d1992d63456682895a99ef01e40398cf69a230ccc4894d0d9a0a25aa684c2e90e31341603c807719b933ce6798d01912e0c644898cfd86661b3267cc82f101533ce67989130632225a679c67712e6198432480750fee33cc0b9893e99ef116c2054cf3898633be8978ceb99be1f62673c5030d7133860da835099bf20bc3454cdb80f201dc2fe8cda99bb15542fa4cdb8be625aa669c6db0d71334623a84f2999f015c3ce90c520c6432400582108e8b01e422187a080fb06e43a2807c865b0c141964ccb86b2331e1d28cb100d1330e284818e998300cc1d28cb100cd32fe22786188a9b137c2a3c54d0d62151a65ec1a10556041265dccbb087611147d44cbb9f7a10e47d645a7804e02f405f83290b4e16b432b43698a1a1ae21b3c36906ce195a65bc421194532d603b8263227932ce8368210995f0aac1d69071041d329e409821099470d3c35c434d869a1ae264fc1d10f2a326e836820e993300b42038c9780ce324e899807e8e2b017438a4c8f814200b40334c8b89ce05a2644c3490d713216182819d02c53206198809e98ff1d243744bdb817204523a2c70b0e892f0601980649777101c03f4baf8dfa01a25d1c0d5063601f210bd071042d2e8680386e8973b03740fc802a9737123c06b424384861ba21aec35d06512e16836875c970700c40344b7f804a043a5a7c59116970d541d24b49889a0ca25a1c425010d2d060d880b9021927262a98fe090830094061829f040d20f61c785f9202e15fa41dc7cf0c6d20e68778d389063047c032482983260494017806486c71c9c033436186c60d8432b4827808e209621380869043067c3d0481f8da23fd240ec7df0a65205608f875685a3418c382806885930b2432482d0842b0854409d0c307492036877806880db014c036408180e60202403c05720b91b7e02c86de900b0654848480381521182400c07910391ff6039913482bb06540ae424980c209223fdc26121a91fde3528bda8feb19647fc406980a601a2035c05300d5019e029806682c701d40b1420f80ae083a125c0770495059603a816482d301d40b443a580b20e9203ec07300f90fa603c83e88427015c109421780ae085a10ac0570429041602a810487cf01e41f3407f80e601fa126c07704990fae03c83ea8fdf20c441247ed90621fea3e6c8310f991dd641887748fd720c43fa47ad907a1eb23b2c83d0ec91b9641486e48fc320a4400474d90521d32391c8290e451e8641c90be8dbb20e436e478990721e823bec7890ef91da63c487688e6b1e2439a47df8fda1faa3eec7ed0fb91f3e3f687ce8f8f) (ReplayFast.packedGroup 6 0x19942a990bb0d1145d625f84c3125145ce04d806100b6008c00b85e3073a11bc1eb5143a2861a228b8c4bd10d943862cc90e0a2df026c30c516d8dae1ae28b5c50f031d45a62fc865b0a0e18ee350863aa2cf11d4248493f88ea24fa8b2c6fb0d7d01f6051807ca2c717e47f3453f9f3e3e342f58f608a7b14fc29e86b8a2c30494017819500c9455e0ca80a722ad3d9613482611ec9457e03b81d90dc14576391873a8d4f15fc32884a284b7017402d84b30d4d020612d8080a2b7143c2515157823e331403351558aca15fa8a8c8330d19453e333868aa29b076440350d184c243428a5c83f223d45260ca81bea28f007c00b865f0cba03d2875c17321d5451618b891a8f2b33143ca41db83ba076c37751438dde20aa8a0c65f1fcd16f613386e28b7316f432285b8a27b198c35f513b914a23740f98962a26b046429a51258fbe14d280fcdb300cd331e0098005198d1ce633b87388bb30bdc2ec86d9224a179434c8679203e3dc402f913b1e91407e27188709c4700cc033879f86fe1dac37f40fd80ba016c71140f981fa03e43cf45d98bca1b6489285d908b2018402d913709ae0f641b882f7224a12ec34c86610cf23dc489a901f227716447ce501f91ee24b423980ff203d44de33d82e120fd44a60688494a24b176422c806100b617941ee42db8cf60b6c8834cc186aa33022ecc2f70bb1409e33b9026a2431dac1be4e4180c2017402d8e411c3612ac71e50278da2409a2ecc5d91f8b01740308f971f0612ac7674e8b9c6a04847084e239c463a2c704805d00b604647084e8b80ba388c02d8e1e9c47388c08f81251d05388e745811b1d51383608f8f1c8d23017402d8e1b1c46046470645d98bb24484348805d1f8a0bdc892912920b623da89ac11700be017402d801f002e38ac75f811b1e923a5417680f49f8b026c030805f0b1218747db8f5b1ea616347ae4fb79f8a3edc2c78fb89f8b16442cc8fc48d231a541e78f908bb3448404d86910bb216241e784e30c3a21e443e91338c0e3efa2ecc69109c61764438469189c61a42894c09b00c2017c33c861b0b793dc60308f828d23448425d886d10fa1a4489288610db241fc3248f71063a44a27b8c86d1ee20c84431831106a2056c0da853902e61f9443591318fae44ba894d02f103b207442451258cf641fa348c6912141448633b905d0d2a428288dc017004217e410351158a0605cc0c45111a1f6406a790c2ab1e41443e42e910d862e218a885c90311660344431501f896e407c2484f159d8e38c408f8f14a20f017c02e827d059d440e02e805b1e333b2c719811f1e314406030805f21fb15942dd50fb8f921f8a87cc05f00ba0cdc16450f788e643cc80f901aa1e703446c046df8dbe0842875c285062143a60d68141021d4396281818ea1c70744870c26904212036230880d0f75437e1af83f4a1bb19fc36550db9fce021a86bc4e902d143561a1830e826704cc08750cf809a0e7424d83dca19b062c66190c7817605da861c45306da0fda692cd25215943063e987daa17f0b741a850bd937e17144de50bb905a1fcc2b950b98d4a1ae285bc67d0d9142ce332868696930f6c5a483dea163135c3bc50af8aaa15ca856c5090a950b6616c9036a07319fc19b8fa88c5f172431787a90aea18ac31986890edf40e414c462f8ede20cc14c862f0d1142a628990a90c6218b42f7905f0d7d42a62898d9b212d42963318686a1430bdc83f509f8d6e42760c590999bc60622836c56520d9425e28984eca12b17fc2ad85eea1270e1c1ca802aa1231fac40d50898cf241fe36c8698a0fb1b6426d869aa0f70e441ed4cb3996601a283cc7bf20ef1f2425b50718a22416a836c5d50afd41a60658492a0cb138c34d505d8db219dc82b505b81fe3b3a82cc6d920af179434c505380e2055a828c5fd0d9d413e31b90458f8e1242821c7c70c6d41061f18fc6a07f1f2480d50318bfa1b2a814c4d30939405e2aa8574a017194c15050058cd2448a7ffc4cb1ffb11d42494ff98cea40a27fac4730982124a7f7c47f09f53ef635b818a9f531b54366459f8b3e195a665c43f199538063348e008de71bcc42246f98df20ac2700c2b1106f1a2c37cc6f9106d37fe28984ee9bf7071c1a84df78a2618047cf4df58fde21126f9cd670e4e04126f8c62b0c6212d20f4c1e903d6195a6f6cfc7098637ae28887d70fca14d26f3c05703a21b726f2c267034a43226f1c045010d378633586c09bbb06ac04f4ddb83c2093a41fc83f1055376623a84ee8af317242bc8dd79fbe1a222bbc5550aed375667c85f09ba718946e8c6f51065373e41687c10925373672e81231c890ad688784ee855b0ab431782b49b9700b4201807e9b9313a41f34dc7809603d26e2c5eb07d12e6e01e8b9a8e43123c39080669b8702bc05a8e468e431c8406b4db38dc21bfa6d7c04f005536ae36986c89b4b1a0432b4da1888e16341d24d9f835a030408a4d9d8be20c74120830e9b371f7442487db0fa618042f78d998c561afa6cbc35103061ae26cac32f050a0c3a6c8c4df0a91363e20085329b17360428c87bf1b133f4c35f4ae795ce0c6c5324ce1863a33826c3cd75097a14646c0831d0f820d443f281b50a6936163e287a91b07154c2ba4d8188e612f4249469f846a1a7a6bac4731ae935fe2a990689afb12f428c911d0a6a))))) (q (q (q (ReplayFast.packedGroup 6 0x497628c86bea227154c3329112a4b714041f781730f6613dc32886551fe20c442c2841b04a2062c0108ddca4b31a0416752478d02491a92bc31b166d0b961728698a4ab19dc364525394fe0c6c58047b38a061eca924c55b0c1a17ba43bd24910ee245c0b9818b031a071c07a5251863629fa927c31b14f94936142832f0621492e340888aa49300941285247843a16ea24ac7c70929491622583f6a4870cec33f86cca4830ddc804523f86ca11441fb51a3a3461b3291ec36b0192400c1fe44118a161044225849d090211fc1fe523b9f96127424f835f2297037c015504da3be4132618cc3d23fa30c263acc75229630e291ccb35166e2ce48fe8b2ca46f27dc5b492358a32416a919c52109d948c607f8e00a45f26e47f58ad2a45b0ff42258432a45718042908fd49247142c1cc8922a453198c66f522785ba0b228afc6d122bd25fe28c897ea44b261428c8952a19b072c86652238db648860e5846d2159487e3eb8d46a43b009c00e80f4a16742cc599521b8fa6337290cc2710531485e3319214a423008c908516d8cb245b290ac0d12245484e59d91f5163d1e8e3d18816a423026c1fe520f8da642da906c4590c45482e36a86c8a287156c3329142a3a7156c33591d2a4131f1c3fc51e995f647a458052078cca466c84a52058cc6132467591daa407171c8595201871e41b28ffc687092217041b8857ea3fb181c2e3904ca3f718d424950259f8e40946c051f98b9218928fbc4530c3547a68f48b06a3eb2c4c83e8b3ea35b1b548d651f3905e1a328f8c82d0d1946b619991aca3df0c740ad8310a3cb174c2b291e4a3db174c8aa51a78ba6469a8f5c66b0c0e1afa8f4cb0320fa2bf28f3c51121ed478e8f18c0ea3cb19e42da51e38c0e301a8f0c6010c1a30228efc6010c1a2cba8eec7d7212d476e23a9096a3b311d466890250921452e290914aa3af132424a518fa31e055a8eac5c91fc134d632c8d34a3a746ec2fb51d18bfe30328e7c83f0d1517de2ad860d0bed473630085c91fa9472e0f08584a393199c34351c788da13742a251c5871e16128e1c5d70b014706300904ca37f447459c51bd905e447a8ddc7ef101546e63038de0a36f069c04f51b58b223f528d9c2df059146c6416868699f333e46a751af8bba16e28bfc3cf22fd46b636786cd0cfa349a8c5c7c71b0145fe1db85b8a2bf19dc36650e9a14a3f3456950dd8992132c4db480d81522032866c5092199436e35290da973b07fc5ce4cb5833a32d2036c0a900d9210605c8840a177171485d4de580ae3792217c0a7085d362e3368d8a865b098c1964caf84ce32ba2d3c4550b4d435e333918aa153015c8af507d8c0242a2814c19f21ad2eee0528bba9933029464c4801887e20027fbc505205121662818858910713fc4414d5d886e45fa099c1a9026533de17c907c9303030487446ed8b86360a12dc2e91ab9057602a815c8107016c03086ed04b6020a4a8c6d521b90b6607282d8922f21dc043488d808e081a43bc01b04a11eae2cc86de881b10343d588a090b305cc27c47b382e613dc32a83148f5f116c29947ab881a1ecc42c86af10ee254467b87af0f5620bc7e987d5122e260444683330d9a0c6c7fb49818d6e05cc27b86550fee0c4418e911d1301223618d807500f222b4278888c922f0c5c48b51a38c920c3a4bec6cf0bfa189a43bc40d0d6e1abc4bb87b309a624cc26e84df12fa21dc37bcd2b0dee3f428cfc6671ae740f469547b390b20c6c6b987b29123179485047b38d6e1abc03c807300ee22b46a7880f0f6633dc205889120c311648304d73862e0c6c3578885066635ca7fbc6610cfa19dc3b488a70b8e1a226b9c07900ee1b3c36685fd0cc219f433b85f30ed2229c40585c7105e1a22463c1cb2159220e0b9918090b321642fc888290b3216418d889290b32164450c31b1141220e18d888890b30c6c3578889113a3414405880f105e1f0c3ee8859114e172418b8689223e221433086690cca22b4441876906660b7410e888b850a0b2a42cc8c711161794695885909c60bec7fb4d2b81a23fd2463c07500f242c4238847f09e6223245ac5e51ae51fd623685448ecf33ac7e3476385ee1ce2206c8d90d5e01e403b88d50ec61da420685f31a9e17f43b3440d8ec61da420688d50d5e202440c86250bfa18043b3d0b711c91d8e20688d500f217fc8cf9094881b2354357807900e601dc2e091ad119617e444088b90ec6097c18c81ef116a10343b490950b8e203c46f87b305ee33dc3fa88c6881b17e445c86af00f201cc03b85650b060dc420687ab0f4617cc6a785fd234623923b1c07900e601dc3b187670f461ecc69551ad8b82170c2e48769234e237a8d5c49d0c8e1a5a8d4c5db234f19e485051a58c5617d28d1c67d23430ccc36550dd866e43728cfc809233b2064312519b99f21a2a8ccccc70425465e34082cf232b194c2dd51938c523744346519184fe0c428c7c11317b6056236fccc70dbd2eb62e485c7175946361bb8576a31712fc23984b8a313141424f51878ce2199c3368c708ffb00b43fe518590fa413443d518383a2099c107518188fe13da7eac6631faa1afa8bfc35708020f9a0f3c1e704a145f60f48256a2f700fc2b8837ea2f3071c36a83509a2b10e41aa84070072029426084c506fa34542305177898213142638bf8a177) (ReplayFast.packedGroup 6 0xe440ef850d06362a6c3008c3114d618044478663101e291c13892d70b82171c54b85650b0607bc10181fb1f96127425184bb01961dbc345480fa49a36540ad82411fc6202c407882f0fba1a2c7ec84bb08e21272618c6630a1a17e480a84591862206e40d882f073130c61fd8623152e17048aa44118a4244f21fdc6070b8e188a1ccc68b0d1212ec2e088ce83bf0a440ef436d8bf248021b5c65b0bf23f9a0efc1df07c214344418bd724224b7c18d841107320fe41fd809d0896114c014801d06d60db41af91e52476128c95284db17b630c455d8a9324e229dc288845b1dd930c63b392c315151d9e289907d253a2ab2208c31b25be220c908850d07c2104455e8a9324e62944334876715260f842fc8397186215fc2e092c90d11104618d92df1106077c2088a91151e180495683f914d2112c229845b0a323efa956c3e10bf20e5c618857f0b82447c4168809249241b454544119106484428683e10a2641f455c866324e6293494e8aad0aca10443b3c3fb0052007491d84bb0ecd104613885f9072e16142bf81ef0b82447c416882f0eda4aa414c865525590e66286865b0d4a17e41cb8c310d7215fc3498411093a1294219817d07314b7e44181df07c20c6c5438a9b153e4b7623b85211b3613b296dc3d925b3089c2dc52d78c024b566e9911ea4e7365496a927307f530c63288c30a5ab0e5c2fc92d3a5263652968c47724650b9e33d8285061e0c440f3816b02de0b9a360c6010cda1b02962c4db25894b3e30085ef0c561b02944c5db2111077e8d681de922f140c0c6891707de027a812c0cb1f4b06d40c447b3850a0cec18841dfa512077c9489251204a1ecc1b5835f1a860fe4965844b06362a8c5388ab7151a116c1bb85131f4940960ef929124a21a94287831b113640940b983ef09ee19546408310a04b0c6c28783e1259e2ad469a9025083a032c068916b038e266a3d9c3fb0a0621dc3d95289a35a077c94492978a061ecc43b85f924b54a260ef83e117ae4a44968928907f20fec2258453005209446ca92cb2516494494b845b06362a3455a8a4b08ea144c8ed91e504e219bc7d88fbf0fb22aac2c987eea5134a4432d86a50bf2143c35c83e10db2304461d928918ed4b460ef929107c24b3e18d8a7f151a481455b43998ca219541b58ff107f617e42c241df91061a941cc81df259e17ec93a850d1a694b3e8d6839925224b3c8589274a59f0f8492a864708e20c6c55a8ab724c233dc28990971496266c966c7d90f9a406a8d3c0ff22670bdc76741df83be0e5c1af83fa83bf4a440ef83f90896114c8d6913324a9362633586070a323622899d2cb063629c455a8ab7234e116c289913315554b2e18d8ab283bf46b40ef925586362a320efc50b03be127418d84d71569436e3e687d883bf142c2fc921117ae19741f084710c8e194432a84810b0a15fc1fe844b08a64a4c21980471f96436c0ef81e3061e16fc0ad817d063a13cc25287dd0d2621246398c77237231aa825c6d124a90e661cc835f071a0fea317c15b24990e6694883992422197431785fb07f600a400e82511b2a0c6c5518a71151a2acc52585c908b6143491d86690d1242e425d88350daa1f7c8258ab6a37b198c3348b888c5f0f8428591bd0946127406584bb0c5e0c6c5518ab30b924b2434651bd87c2191c32a848107fa114c905831b15462a345598ab70b9246f4954462f98722a3461481f30c5d0e6694883e107320fec014836b06da0d7c1288d9518ea1adc24e84bb06362a3452586690ecd4b2641692bd8fae3f1a63ac5e30afd0e662fc865d0a1642e436a839707c20e64251849d019612ec61885850afe07bc2e0831b0d1a2a3455b882d105e1db4954826f053130c62858397094617e490886530ad20db495d83fd0176112c95e43998bf2197428590b90daa0e5c9088bd707c211c432386510caa12042c2857f07fa3fc42e0844b08a6056c9498433073205f41878fcb094a0c740ef84bb0b7e1a3463a882d18624b1e3eb84f2a58b039c25242e785a6222c173810ea587146494e52c18d0215b432b52bf83ce0c3a1ccc50b010a0e6421952bd8a16248c015835f086605f425152bb84a20c5295cc64925514ade1198f34a56b194c187500fa01e1a2a959cfdf0d0d4ac62b481fb0b014abe1b88576a55b032c25152ab89b2127a954c5130fb2211427891efa3de40ea953c31b15094a9632c86a5050a19ec32b5293a5260942951c09f04a20cc418752a18bde417c89e4dd79bae42ba94fc4c30ecd4a76924905f2509411685787f9a08a1fe294dc37723b14a6618d8996a52f0c6c5385295838e063a949c56923954a4618d8a98a51f2a3418d8b0ea51b2ce4945c31b156d4a26902927586362ad27f3c6a51fcd499e23a855b0c1a19ac92492671016210c3f792750d81499e2ad84750fae20244118cd124ce17da943c849250b183433586bea5070c6c548528184e233ce4118cf2a4ff0c6c543527d86ee3462544c31b1511492e10e924aa4f70c6c55e527986362a7a93bc31b152549d618e826f061d40961f08a8d204a2a62939c02904a1499e1209266a4e3294407f89a0a4df056c189526d84a20c3a935c4bb07b949a631c863d0b69499e0ad826f062949962598e5ea4c7090466e4495892a1fe2930c2851b2a0cbc33d82e103ce0b2a92fc4e31169)) (q (ReplayFast.packedGroup 6 0x408e28684bb094a039c9098b1f098a26da7e0d24303f922ae59b8b13167622ac57b4ded8ab617fc2f84cdba4e607f24b5c511161d07f644181fc8d27186c2da41fd83fa1a4c13f80f112d51a4e0fe850d0d2612ec24e86510bbe0894357857e8d2707f428686930b82135c112849d0d5e225a349c1df03fa1a4c447880f09ae177c7e0480f8a32144458a46938a1a17e41b5869319b642c20fec1df0a1a41340fe80e701de03c48599213111e203c32a86490ca60a1424e85e325c615fc2c186af20823f242e39023063a48e40da817925ba4bac5968b0d15e20f8c6f65023850a194c324826f0caa408c975922ca04726c49188aca9f933f245678d9b20463faa820c88f216647d48e4831d105a20d43eb87df1b3648e40da853b0a6a116c2888aea9b372bd458890411669203e82681fd01de037c6cd85e325c648ac197880f0cb61a9432b85830d0607ec01583a906de0fe48fb844b25b548ae07780df062205e491e92e89b37077c0fe80e701e2413485992131b3648ac0ad85c106220c748fa488f96122bb458d8b21111e2c72971c05b00c2026c97152eb875216d48fb836ea47b15a42b38565101e400c194805b25c548ae3288d9b0b06056c7f852138986131c4d651f5a16648ac8e4882d10561f5c7e991bf23ea470458a904115f147d688e8b3c9b3707f432a86510c8e11c40ef80f101ce41346cd91f5098648f48e485c10b06484c7e889b4a47b366c91e831d062205e42f192e98afe160c357923984620d4286acfcd159d07f6826850d09461954974815b24720a8414f81fd040a021c12890d5031d4ba695d818d258f006c043523983be143425284a30ca211c425d904d0bc6160c91c8d9b23ea191c25d92c72427480c90991011199366e5848aed16362c8458e92e707c614846cd5239905a20d43eb87df25ce48e4972845b240214ec0da818ea5cf2c245768fd916354b968978aeaa5c711bc1ec521383f6484a963cfd11f9148f64158fd3105a1f5c897911d162948e68978b10a3eb2cec59b8b1315ee0f8c8fa521384063f2a859cb3716262bdc1f19212a09b14342fc904d0bc615fc2c386530ace42ca66dc5f90a1a194432a848119b642ce7f8817d086141362fc81df0a1a129425184bb08e2194432a848109060db466d857f1fe210c42e083cf02b6021421483e1242248f47f681e1061e0c7491c92132166413441692c7162948ae5848b1b16422c7c9158b1ca5c318047ea52df810e063a859d0a52165077e1c881dea5bb48b418852cf898a267a964d22d00564b160b792baa5871ecc0b787b3252a05ac08752b9a25e2a42916c28b051a00aa0efc1df245a4a92945c33306a148b6286928b094605e40ef922d0c8a1b541998351046208ec2c1522d99fa077a218d22d0861472e32d86a5050a0cec33f830f04a2472c0f452b5a06217ba956c2030b054a96199901ca5430dbc0155295850a0cec33f92bf05a54a2e0ef92438c8e33f636a8cfca3971954328924306761abc8e5830ea4e71b541b541df9106077a937c35f07ed46ae300913ca1570f8c83e831b1571405632d86a5051615a432b4de187c641f23b7c31b1539089626b85df2355077e112876f0722077c6f09276a02714349624de18a1a378425d84a501ce0c6c26289a09bc30c6c55b8de11575077e0ef850d0d4a17e418d8d351579077e1c8928b0986077c18d8abb1526378653b88ab88b60f8c1ccc511243e3f1a0efc4c303be14342fc8431010a0c6c4558a93101e15fc2e0868d106a1f7c28883988fd301548554225872208923b3c81d0d7d1d4e2ad860d1b3a3782112c2250ede1434352875306362a3454892611a6a1b6452285f9151e19bc53485190c021afc22d884920261f7c2e08533097646aa3a9c2250ede077c289831b24de1fa43a9860120fa0f8c53a9261148219b423b82710d7e210c42288230f9a156c80d8a6f131e19e467b475394e62ae41f186d90ea61d9a3f4c50d0d4a17e480a839908b21f943f487e310121bd47e992730c021afc36286230c560c742e085f10afe090495a52739a6a2ae2937c31b156a477626b88b49fd318b418e85f109de090493743998a1a17e480a843108b214cc25d849d094a194432a817d1fe2336a112c1df0ede0e64112831b151a2a3c5348f8d8c02116c28c84c3103a44f2112c6630a260c6c93982250c0241f489e83e3108a48ec4178fe9131d089618d851314e60f8c3b391551f1a08942fe913d2542210c31891dc844b29342b2923b0baa26742c18feb044a20bc95c85b6a4e70c6c2898ab314e2116c8a58aab22aa292c91d899b099e40447f5523b8a1a039c26c84a4a403011c0435155a49a3654340816b02de079c618514b8cc6181c2e390129fcf039c94a481b8d0208742b285d70b6d0e660ef876f0a1a17e480a843108b202141cc925510363efe18d8a8e9037198c286860110360fec31185c10afe159449e880e873317e4331850d0a263efc18d839910563f4c942913d0c020db45564fbf8a2602142fc86630636226c559880f06da15fc55585c10c0e404a3b7d2790ede49fa618c32f050a0b4c44582df021d203e28686510ad2159c8a584a28edf4a443b7880f06362a6c535888f87c64b72189c60107c63f8c96785ef04820c74318831302b63f62407c36b06361b6454e4693894a128c34988968edf) (q (ReplayFast.packedGroup 6 0x367452891e71341367623a91370a2641f48ed87d90f9a293480d899c93272914549904d1325363e3ec87c322cd34760ef82910862222418987630db20dac89b831b14ce290453b8a690a2643dc4c78ceb89c60be43954b518a3247aa4eacb5118fe275266dcb5b13d231fe23b8511203525fe4bf85d897972f2c5f78c0d182e0f8c84a4a758fba4a1a189c431062619dc2f090a092fb0e542c1493f82963472189d27908621b641b5926103be2224948831b14d629ec54d8a4704e20c4c14a8a8686271b6423a83e323a62a5c33c86990d2e0be425d899501a2124c3e287bf0fa63f4c3ea83129113178421848179032205c4048fd30d7e1b143158d9c8f63198c37d91aa8ac3077c14a443183be0a5412e440b8c0219bc35f43fb8196062214ac1730a064a5c27c425d8862077c14a825d15d62bec5848b1309920fec36a833320722b147e68b111066116c37a897c87f72c3c58a8f8d16210e661fd8dd1240509762b081df052a0e645828475166e10c457b83e314762c7c36a833320821f6c59d87b10fa6116c84a840b1662097433e90311fc5158614a8399086242ca1ccc431052a077c2b083992072222449f8475099229d41f190410fb21f6c3eb882f0f861ec43f284930196435422d840b0a7601ec0da818f0d6e33f4322866123fd29d62648ac1254a19a40ad868b105a1f5c972493f86662ba4952815b1606116c90884cf25f226a2444cb0115e61324952815b166a116c66d439988620a540ef8561111224fc2648a7507c64b6c59e845b073129d6264847515f22bd433185130c024b8489e85c7108621144248af10f821f5c41787df0aca124c8ff92ef0a6a032c35b815b1f49090e13c824301a924fe0ef8ae911470f8c8f4488996022bcc59c822508ea13243318b3508b614cc8a587e50fce2cb43e087d7105e15942ea849322ce47fc97780cb06e21adc0ad8583240206322b0c1df15da2bf458d83e308ea223c82087db0fa62c7484a8b1908bb19f467e437381a23ffa14ac431052a4a0c0ef831b15062a7453a8889157a40e452784bd04e22ad453a83e308ea41043eb87e50fb21f0c45388a322ce124c1bc837301a2033c3e683e30a2219d425b83990a6a1fbc0ca845d0372158463f4889a1562ad21f2c21b0b750a560ef843107ca49fc18d8a79151a0a5452282710cd21324345882d08e61f044118493092215442ad80cb01a20dc454589930baa41b40e385830d6e221e900818e852b077c18d8a7909922a34352828520723654549824103ce198c14a84710c623694545860d233617c214ac66309921a2c18d832f105a20ac3e0849301a20a544c986ef05be156c445868115151ba611383da87cb10c42b792bd2466132418d86e920720f9444387d90fb6337c3e9862b0cc219a452583e30daa0ccc95a488788ea221c1f19040910f0c6c2648475149619a48208cdf0d161f9c41687c109221004288853287cb0c6c23a8a41110e29c444482710cd2337c34587d9105a41043e0882307ca12442498561019e034c454c6dd0f160dfa374c31b099211d417e91a525ee24fc1f1920511522944138866919be1a2c41687c110461244249855f0ac222b43ec8379019e1ba467584ed0e7a14540b1493f863613248de8ab719be1a2c3f3882d1b1e24fa675c31b08ea33ac7ec8ab6a34b0c6c2648475249a36540ad824119d62adc53b83e31fb21f643ed8cdf0fa64692933c5650b05363e26485131b1e4812919d23306360ccc81c8a470cd2485497c8994a46711d4948831b14d62a7c33192330fb212fc66f523387c648ca8e9c47524ce09048e952bd83be4bf497f9303207249441f1831b0666290c95e882d1fd64be44c85303a5fe4bf40ef925107c64a9c83e930186362a0297fc1df0636299a97ec1df24e5410682084f2a5f73f3456152f985ea45e297bc47509920c6c5208a7714e209c433492050a26337c3458845105a1afc2f38822a5eb058c979c73d0dd14046808868aa5e348c47f892bb0b0a006c35b92eca5df37fc6688af907c62ce2976c087031933ae2648ceaa5d711d47ec52e988b618043114ceb8cc633aa973d2311fe216026d2c65b0aca369296dc3e3240933ae6758dff88ea37fa969c2030b0d4a4e2b48567259137566ea8688a4e70c6c53d525b84e219a415752318ca615a495d4431886248ae2fc925b10b110c61c78430a423336c57d5015a25e2faa244c02509124052826c51921ed054e0e381891b3e054a63ac31b257110c61b586d50bf2077c1b68c75252610c46ca84e50d0648ac02d85e3169110c62fc8c750a1e10c4826836d038e4b4c341922b202a016c02e921108520bd40ab814f079e05f42bf8653257531d62b38c74a457143c2fc8431209a021480a92c8a43f4934197816b2397043c164504d8ca21954244858502de3fc20efc39103bd089659c8513161d07f62618b1283bf07f40ef86d10a1a08927e4c67719f93f0628883990a660f8c3f387cd23e9336e8978511243d077e0ef827f01e222ae10082a083bf220c66d81fd0a1a077c8118fc10946039c82688ab0a1a128c24e81fd2396077c7e4833324621704915923d8c9233f2918c6670d0e20cc37a923123ee2baa918c82d0fae410489751f788b618a28fac9b3159a25ac858c477203541365848b1f135a11dc7e8882d0fae4b9c820c15b2549) (ReplayFast.packedGroup 6 0x292c336847704e2208c2a991a915552e26897815b205a409240bd28d0a2649845c484db89b60c6c52591a71335136e28986d90cda2cd456691f513661f3c3e684c501fe21243f38ef10a6614d48df86bf0c4206d418e8ef50d2a0d42149d26305ce05fc7e486d90526144c2ec84db05f2071c1a8831d1356211c18d8816908f19b436188470dea2f3c51c8259235248c25e7c601246d26ae17c86d9038e0d4418e85130cda1b0c42187f31356405a26dd2611712136a40bd1a90c2e1d3c7cf47a39bea102a26dc51324c2136c18d82f72352185c6fb8a4d20b626722edc51324c2136c18d85db0c020bdc8d486171f3d176e526899d21ee2a0226dc51305ee46a430b91df1f3d0a4e287926305ce05fc7e485110bb20a4c40b8cf70c8e136a149d1bb0aaa498440b8cdb0bb60c6c1498297179d176e51e82590f46176c6754cdb85f23cd411a8cea979f2a145288d8108ee19d48214817a4c2205c8998b898222044c012828d013a4a8a40bd27106362b4c07f89b882ff3f2493086d90cb2077c13f82f305da359414e829f02b6367c0f780cb02fe03c40bc817d21720d4418e8b89102e17ea5c4cb890a26447442188450fae1f346ec8cda97132e248388a1e902f1b641a8831d179e144c362911d10861f5c6ec90148d8b144c83e860107c21b1440b8627108611643f992af08552f3e288912f0fb21f0c6c08b6120b627ba173cfc924c62f3c94782e71f7d264e25e924085cf361c28c926105ce21143e691dd0db24a4c18e899305f237ea173c40b05cd4a4e6c386010a321b149498845108e19243e686f513260be483f85c10c493efe7df8b10a527361c28c86010d8a205c42287cd132648de31289ab8b8233aa4c9cd870a3226ac18d899314f126ae57d8ac5205626aa6c3ca9306362c525e7cfc924c6498436c865903be09fc17982ed1aca0a7414f816b02fa367c0f780cb02fe03c40bc90b906a20c741198bcf1b0e17ec94992369b0f361c5f452938aaa180428c86c5102e210c31387f3101211642bb85ef250f0dc45f7c3e108552f3e13f82ed053e03c4065829d03de0bcc61e894716da27ec5f78675098a03fc2398ff50f8a1efc3d487c9231a405c2bb84b9179e17041b8839f22220f62931c1731a86359432a847f10ef0c5418892bb004221dc1989233813e0fbc42c5025960235f48128d74a4634814300860d23be484618d8aaca40b476c82f86c4956346ec558928ca3772cf418d8aba956315543d1831b1562294433985ff04e246ec8ed47a39666170c2ff86250f46476a6cccd990be147fe06581ef054147a626590d4a3cf4b2c59a4fe98a26155430086c51fd21afa173c66d223a1afc18e860105ce2d9a26dc0e709b6127a8edc5550be11d3e306874e90ef140c43b51d3883a062a82ec2f120b947161c6923aa34b006c01280f4a33703fc33a8477226b144489790dba1b612da888c467013d430666890c10bdd363e6c78dd89fdf14340b98feea1ab0f8c1bb916723b21f140ad87d324c60c52859c5110a6942ae23b8511259a44ba83cc37720892d4e07f8b529acb09fc1768d64a09306240c58fd7808a03d2244c0290911366e4dc8ad3101e406a2b0c473209d0d16239907883bf0d142b081de868b366c0ef827f02e63fc48c887190cb60d126cdc1df02e609fc7f892311b353f066ba8abc9f1b3f5c34543458a0605cc1a28343213e42e26cdc5f92389351e3338cee93ab05f414f44318666094468d41df83be27547e484309a5b448c5014bcb906a3faa5b8c6d50d9d228e06281109113444429947678cfa1b2a1b5d0db1f8d0c4e1f09048852b19944ba425d9fea44d425b41df83be1a145e541df852a1d9c0ef8b1b18a6315460f827f05e6280493082ed16e20a747f8852101fe367c76741df8ece077c1b586d904ba25ec18941df8ece222412e827f187631dc28981df18222f74639845b12e6287426588a31a8d22260ef829511122c3c5f48c3d04fe1b64176829f0196361a444c5df03be0a546968af316022cd422d926119d626cc2658fc08ecf0a544448767161234b4611476791121d9c1b586d904ba2514189476791122f2c0ef82950bbe34b457d8aeb162a2c44300845b24c233ac56289ab0a3219bc2658766911322246cd8f8d04ba2554189c5e306253e3636c836a9b3722245e582951a5a223a444c88906d61b645e5488991122f2e12e89d584fe411a444c29503be177c9308ceb13aa203c444847517962be456989b907c63e325e5c80f24c211d45e5907d07c62b044d3840b1a66406a5e5c9b5159e4b346cd49d5a4c21b6413f82ed0d320a7414f872b0cc219e47f880cb02f212ec0ad8351063a275489787d90fb61f0c3e98ffd1795275628986c3108621143eb88a30f9a13c41f189d49a5b09fc1788d2ca14308042c14fe39ba2429268ec44b07f10e2668e8dfe862709fc2fc92e702de0c4c949857f0b020e247f64d9d8a26198c2648cdf0fb221146ff903b1a3b056c18e9190914711d43e087d70922124c6ff83710196056c978488995d22bec4518b00862703b410282a0852b077c1488295052210c4444876303be0a442188889226e0c4c18d8d1d151a29fc5258ab70a2633ac87b899a9a3b0c6c68e81df052210c44449137062633ac6ce899114862a1453c851307c611dc7c6d2cd1f8d367689b899307c6)))) (q (q (ReplayFast.packedGroup 6 0x5ac0f7827f12e628948f48be1130e44442fa8bf985d20a7a2fac15b0a1e05f42fa87c50f7e1ea43ea8577250e33422fac0cb01ca3ffc51244f180fa2a0c2fa807d17f210c460c827f108e25cc8028bed09e22d7c809cd9505aa079c90f44f18a2630442aa8a83202613c418e8d1b048230544eac60108161b1682f85f089e3056c289827f205e210c3eb84f107c62f242878c150c02481412c86c505d22752809c51304fe30448c88315063a090490286011829401613f8b6f82e63fc45ea4a9988e2350a218c1df002a2a648098a9517e21fac0ef827f254a0ccc4b981731a3627f460d843103c21c6415082d5019640145b75013953200540ef92a502b605cc80990151cf213248108d4716c540863348cef05cd4056264833304fe346c21881e10542032c6c087c7106a1a2c3308cfca027077c00a8a7d20260c6c57f501383be0054952817317ca056c1998a9904fe346c218897303c2279438c84cf05aa2d643348cee9533005403e81df154e300c54c8fdf86362ca254cc1df00fa312413f92a5066625cc0ad81731a36283c6168431099611d40f0871905aa2a645bd4fc9a24e118276bc5c910313a6e18d8b129bb31e243844ceb88ea37640f78cea9bef1ea48a84dd9899209fc15080cb1b37373c34648198c4a20643f98809202e09648ed4ceb99d61a322fac31b1609005673c80150bea361c6cd84bf08e637646fb831b148d37de45f8555252137662fa8473254a39e400a8d871b3612fc3338d9f06661b5403e8b1b158e155497c84e5135a03fc7e88ed7105a208c8d182a703ce3af26cdc07d1b1f2a744d5c31b163d17d600a8a7b1b0e090e18d8afc802b39e44d582431b0e17d400a48bf8cd24a022fac4c9254a05cc0ad866719de4a3c23986670aaa4a04059c31b1489005673c92a502e6056c33384c919de2c3c562855508e6132419988bf11863f3441687c11012208c6c0849104de09e4059837706ea0dec18780150482091c2f885f508860f9a121c9ab1cf24a940b9815b00fa361c121847311b7236c2aa927491b70c6c95c8dd9149d090e58988df11b62cdc56884bd08e6144489785550cea2a646c788110fb20dd41bd81010f861fbc1218d80935739e4952817302b6361c4d58df71b3539e6199867f25860b7c1794df7a4a2155418d8a79148611dc8978dd989b61f626cdcafb08ee144433384c3225e20443ec80f7105e4a5497d4d87866609fc68d843103c22f524d5d2a502e6056c03e8a8306362c1413f8973258626ac5af4d658d0e33ae7ef901699b71724343882d0fe61f0480b91ff09252f3e1f1929e97133fac58cd01b15531f244154a998cea03fc89a497f8cea25fa544c7f30fae40542e48fe1202e18c48968be893572fb44f69177233525fe07f881091170e7c2da4811a1b613ba3d1d2090aed038e3fc918c80fb1e8c071807d03be2a543f580e300fa077c60d86d904fe0bb46b28fc9053e056c625817910220ad23f5c31b162d038e03e80e315321fac18d8b1a8fd7038c03e827f0db20bb46b2829f02b605cc0bc8c1f1f920d4462a831d0569176e18d8b1c85e70a1495f888a81c71e8c7e4926100fa0bcc3608555122e038c5188b1d12fe148430082590bb61faa071c31b148e038c54d497f963a14843f588430fe646a43768b18922f49fc58446c1953e0c6c59042f38f463f2436c807d04fe0bcc1768d65053a0a7c0ad81ef019603c40bc8351063a245c36082b58cda11dc29082b50d851b0636089f117c6210c3e08ff4922f31645038bfb1fea1f143d490170dda17048448c5090b30f8c9684847804a4b12071c66d08ee148407146c198421b0461247eb958e2c842058b1c8f47140c0b9865903be1b6485c8d430bf6195418892bb0662008491945dba0be476a26dc2710cea1fba149c15b0311038e13887a280fb498436c8fc903be01f4071817f0cda0a4c28c82e709b60be40e38351063a1b0c42187c10fae176c18d8aa3149211dc13888230ab646a455045db964a44bc7e3815b07c62bbc28781890196039c6c08afe89b7498440b84db063629248d3899689b72c9456489af08ee406c3e7884908162c9a173ca8916150a4e07186d91a86191c32a847f090e0a4c17c9064852705cc95d802100360c44198831501ea245c42c417f95520c6c59540e3a4c21b647e481df04fe0bcc1768d65102e0a7c0ad817302f20d4418e80e302fe146433686c32262210a0bfcb7d20e22842071cc2f16c648d44f9407da4c21b647e481df24c60b9c0bf82930fd601f407182f9038e0d4418e911d10861f043eb85db063629c4525866d08ee09c44118553155619e467b869b14fe12ec26d45db95e62e242868b01097a136e1bb916681c7144c930881709b501f693087eb0a261b642ed811705f2071c1a88331108e0c6c4d581f5052e3c7474d80e317b63b3c0ca807d010e39e2423c2f90db2071c1a8831d0a26211c4d545db8db219642fd85db0a1a42e240bcd9f0222009414692ba8fd74a342aa88170fd60c6c53b8a5108ee0f8c138867520423f1a3f5c555147a2be41f18fc70fb21f6c3f587d30bea09642bb918d06e2404c58348178a22205c18d8a51134211dc13886751076406a40bcaf908ee0f8c1b58d9a8527498c173817f1f92498436c850f052625fc946881705f2071c1a8831d223a210c3eb8b890636) (ReplayFast.packedGroup 6 0x2ad65678513153326d423b8b8894eb07a415a8a75151724cc9264a7583d20ad40f5866714ea1fdc5694a7583d60ad433381e90a2229d4544c9b9245e11dc58c4a75856a07a43fbc9bb0fed27a616e921e93ab2f3c57440f983d203e415a86fb8cc61bea4ddc15b19dd26ae33191ce8df71bec88e831d062224ce0ad860291b737dc2ba440b8c02172496a41e9856a07ac03e840b1106236c0f4893189864a3c18d8519239a2a3a0f4c2b5098601f40f582b50816220c46d927700fa07ac15a840b1106236c35283331cf20c3c3338251251e090432e85550636291445f868b08e220b40f488090cfa476c54585ff151d236e0fe88db101e2c5458788e191c246ac58848e1908a20bc8e485c91621236e58786d5066639e41878ac504823f34416880923b617f4365867d161a17fc588440b856a07ac423843101f2236c20589311b2a49340f3816b18621a0494784c3063614644708a8a92634a3c2618555063629e45228473117d102e2618847101e2c3c2058d95249a079c0b58c310d022c34470c60d0b8a3f52205cb0f0986198c56286fb08162c4246dc2b501f205cc188881189860c743f8d11d245221123eec68b0c2320b44048cdd07c213e223ed07710550ad623e84e700fa07ac42382b51cf2365492681e702b605ac61886810c22144c3f888110fba31d2408c84906362ad49428aae8fe3144c59b8b3114ea44ba15ac47d00fa07ac3f888e102b6236c28982b5063a0c3c120881091c3144c1888315063a090488e884510220c6c55a8a4f0aaa11dc6294811966e2b442aa89d48fe311f403e81eb0fe2056c408815b11b7139c23b88da90232b4459f90ab06664be44db47f18fee184693d8b3e88fb0e2403e81eb11060cee74d8a9085e70cec33f82f283d718141c480f903d6198c2648d9d06ea2dac4b9847d13ea2d9c7f5882d0f822f5417481ef053e032c2498c390c624752302c0f117f1180e2618d468ad707fc0fc84f11f960e1425144f183f207fc015447d89920dd46ce866310162dac4b985c905d20a7c0658b6913ee3fac41687c11b010fa6340821d0ad60ea42dd43758cc605cc7f882a101961a2c41687c11532124a0f5c0f907122dbc4b98b6b03d62fa4498893313d22d6c28984cf1fd620b44158835105e1f5c7e987df255240ec89e85350a660c741918325087a02ac8c8913f0e3a056c0b0878709de11f41f4845b080242ec30841eb96de0e2407c81eb09e2133c1ba44f196d625cc4f089bb0a262f540f790170fe23f4c20589ea86eb198c40541eb96d625cc33185c917aa07bc7f8815b16ba27ac7f58a89105903e61c4843109e226ac0f580f9249a05ac0ad8d9503ce0cbc264884706ea2a4c23a9227186203dc330913486eb03e4926816b02b636540f3832f0992211c18d8b1508ea489c618880f01ee198440840f9a51a13242aa8ab117a20c6c58a88e111ca2b4c87484750cd220b4419882b106a41143778d650f82202437a87710e660dd41bd827904f6096424986e10dba476c59e86ff0ea21c7c30186050bfe18a422f80690422035407c913f0262065c1564bd18aaa2ac42e4831b16792ac65498475170d07ae4d5817306220c5495d802103d610c46a1864708e2079c120833102e64934558809f0bba2f2e1d585ba970f28f445f8a50935710c4278838916de2dac4b989ab187a46f450f8abda042448a4d5cb6b099215544d58ceb13df2db433485f51fc126ae5b58973099217244d5847505d20a7c06584930f8e2e345e58a229357172462044f1871210c427892a7160d13c6609897316d627bc5b084cf0cd213c4405cd650beb07bc5ea44f18b92305a1c4c07d03be13c4553838904fe3f7a1c4c1df00fa13c46018aa7189210c463485f5185a3f7c2898c6112e62dac5078b7b07121efc7ff80cb05423fc40ad8dff0fba21242058c648beb13c403e81df154e40147ef44f180fa13c454e85f5135513c62fa807d09e210c45c38abd14762ad42aa8bd10caa0a145278d43152211d462987d9101621147f48ab897a301f455a8abd17a22a4423a8513189e056c6ff87d90fb61f743e187d310920dcc3a9899f155e314c527832f05be492a629c2710cde1fba627d24d0622293c18e82710cde37d48174bd180fa05cc2818311063a2af47e080cb1f4a35f25c3c4f10bea10c45e8828504de195403e8b87063601f459b8ad10aaa19bc6a18b1308ea1fbc3ec880b108a3fa459d4bd189e217d403e843110ee495c03e8b870aaa2f4418d924d02b636541208b131bfe1f6c3e985f10c022cea5e8c07d170e0c6c03e8ad11626144c5e8815b1bfe1f74424840b16752f462898555062a09044eac9d5167521de0b98876970f0c6c59f45f589e201f421885f51a12315c13f8ff102b601f48028c2318a6155454e895518b61804860881907c20f8c2e085c305d207e40ff8bd1189e0a7c964850f02fa15ac1d4838308560dbc23386470d2517d62fa8b6b84fe25cc42390128beb13c4802827f12e610c403e85f516d630ec5c38a1d07121efc81243898a263f4c3ea8389205d2dae03e843109e240142fa827f12e62dac2898d091fe2056c6ff87d90fba1f0c4249015204b3ffc810c0cb17f140564e1840b14412dae03e843109e240142fa827f16d62fe413f897313f2032c6c087bf0a3211cc81f45f584fe31dc6218bd51fe2)) (q (ReplayFast.packedGroup 6 0x8966148d9d02a70c6c59240f983be054c13f864904de195407c80151a8633f426182e702fe198c28c868b08ee20b441587d71012208c7e98fc70bda179c6cc4153844a077c0a9888301f2005426182e70cce1fdc2888477151605fa112c60502a703e400a81df0516054c5b5924d02b6180c1734153802a077c14580f90862130c0a9817f0a320b9c112866315fe11cc54542258cc60c6c3458a7d08e629d20a9c4310516077c00a80f9098601f44b9822509ca205c14685191de20a448178845105e054c7f58d9d13c90a4618e82ab1a36079c7ac428d8cd230146178a110a2211dc12e8fd08517077c00a80f9098610c40b98311063a2dbc3f8817e844b2d645b18d9d16f9054e5b18feb13e503e60ef801500fa2a9c7ef827f0c0a0e2200ac01504fe03e40a992911635054e0a98291044a03e418d8a9f08162a6a0a9c29102a6089603e80f9002a09fc6c7415381f2005413f8a3116422c642ed40f9802a0a34145865500fa03e4112850d0aae12ec24f849d01ce03bc0a984cf070a21d4916415392f6054a2abc01501f2155c3178611050a0a448de831b151a2adc44e88991496144c345882b106a3f4c3e487df227a40ec29a853306460c94055843d04ca1d2485881b88c5f155c07c807d24e9155e11280f9002a09fc03e8b370d8a09fc5878285159a19a4286862f01ce071c4dd8188844b03e400a827f071208942649252844b0054142838901f210c48de82fd044a1b1418d8a8d156e227444c8a7f149611d428988bf0d16155c2ac882d10561f043eb8fd322ce124c6ff903b06f6033c37d4225802a0a141c480f9086246f413f826f05fa23544688b3916021b14587822508ea2ad4874882d10561f043eb88231a323f4c2498dff0aae15641bd903b01621bee0ce92f48d8b0054308c6551a850f965228a43242a262a18acb3f160d0ad6058873e82a70e1401540f982a60054142827f0c9219546a18cfd01f20c6c15a84c30aaa0c5428991cd149a11dc45f431588ee2e1a15ac931152507f65588a8481f3005413f86551a86192467e880f056a0a140a9855504de01f40fe84c3062a47342868603159e03e454c43158a1a199c569847715121fbc07381c70fb22c320fec80f03fa238458a42b5802a19546a18153050a09fc13784310986203c4f4880f0aaa0ad418a8b190c22143c1f246118cce15544ea857988ea33ca1f2c6670c062c0c5678a9902b611d40e381890c6e032c8c543158cce2c1c2398823105a1a1c2e48b3c856b2c5458c8b10852348f400a4153871214342aa8015050a09bc32a807d1a86054c5278a910cea144423b88230fde1f2c3ec901b257203e44cf415380fa0054137827f050a15541c486551a860c6c2868ad10cea2c4c288847710461fbc3e587d9203644bc4db80f982b6039c3b0401581f2005494882b50aaa03e41488883002a211c0a98d95249a39e412081e702d630c43308681062a2a1c54f8a970a42183436286be862b0c6c00a41538aaa143418d8a87148e11dc45f84bb098e265407382f502a50ad600a80f900fa1dba148c01501f24a4415a8291071210c400a80f924f23f3c25f85c90aaa29ec5f181f30a4215d486c91aa856b0a4425d838901f2211c0b98311249a1bec1988115038e0bd48294291856a0e2400a80f9062a49cc331868b052215e448b43158862005407c9278856b10c46a18471071203e40b9924d062a09042818555002a22fc5ba8611214a17245b941e98ada0f9200ac0f9056a00543028b1a802b0ad400a80f900fa1f7444181e90d76408c1c6888e83d30ad444180f90fba07a400a8b090a42473458e47dd8c0a0ad60f480150cc603e415a8b1b17ea25cc5008b6f157a307a15ac2b50fb925ae0b983108fbb03e40f48a31002a2c6458e42b583d203e415a89730df712fc26389e2856b07a400a866301f225cc15a82e9053a0a7c0f780cb1aca17246968bf6856b07a400a82b50cc603e45ea81ef1aca1724610457988ea15ae2908a74856b198c0b98503062a09043ee4015802a07a415a856b0a1a01f4811896b242515ae28684bb01e212941b880f1054207bc28680f9108e199c2b5857912a50ad600a81e901f210c45fd8b21099a25cc503401581f2211c37d8b1b129e315400a850d05691bee2aa81e901f21bec3028b210daa2c7e199830f0482199c345882d101241442f846fb8aaa07a407c843116422f540f78c590b92236a15ac0f10ad60a820f4c0f900fa07a458f41eb9a6612da0f4c0f900fa0e2407882a10a1a2554423856a81f30ad426181e9056a1bec0f580f903d20ad418d87f7156d07ae0f482b50df607aa5adc4770cc62a2e53a868a83d7155407c81e9056a07ac18d87f708ee2a2c5c340f9856a130c07c4b3f96062c663008ed692d7071c07391c507264b7a07cc1e9056a07ac07c896a94eb20b441587d71fa647bc277496b89ce0bf44b587f7167218bc08b81c7156a429453a882d16021f5c28680e7161b0a4c8974ab58b922cd253ac477214a20b441a87c10fae34643ef8493225e0dec29a80b101aa45740af462f8cce1a2c273882d10561f5c3e4912f0c5e47d212ec82d105620d43e087c90fbe09724f4c9e914791fde33387f693d3473451c40f983d20ad407c89e90a1a071c0738933031127a60f482b503d629d428991cd108e2ad46ca81e713d1) (q (ReplayFast.packedGroup 6 0x15e62818578967f13fc6b44133817204ca3cac055213510b60538794885710b435b842a9027166440990e08eab1d543818067163f00141084b0f8da613f42a54b058c4637445824b0d89a61522582c667098e1a1a57fccbf0d9d2bde2bf92b121252bce141829e95a30ce404f4abd85120a1c34091010aca0fa484992ad108d2ad674c8e3502363b3241fc83f21492ac604e861a820f041c1674aa78ace0e2c2bf4aa3830e367c0a74a9f8ca619141664a9ba10a1bfa54cc5af0cad2a2e0e58cc295131a042dd4a7d88fe120c0bb4a75831e062c05d8dc6809b013407a4a4f8a4214646114205805605bc96e40dd840a0372522d2cf153915e60b88578948706b40874a4180722eea508c27f053d27ee0d680c10219025e0d781768053020c0c5818f005202ec87f804d012e0d7c01549ef86360c5c52c49e986320c5c51e49bb93763a34705811f1d0d275626489c69377262c70c81251d59262e08c811b1c4100a601480250d4605dc839809d1a7a025a4bfc2cf059606c408742b584c60c1415a497b890e24c6281861109ee0fdc0b89002922f05b427b46f98cc61be481940dd9fda21dc06e48e18d02211c32b40dd81ba0a7a46ac47f0c2123461678899818a195a447c0dd005521de14082830055211e1438846884701242114847851200aa417c6631f19205e331916480db04ac03647d58a321f52405c9570a22251a3fbc4bd12711fd62868fcb0056037c24f47ef81ca0a8a3eec65505951f562908be28f53146429089f08f4714444fd476f851e195a378c67b0de11d8605e80bf0cad1bee0ad90aa8de30a2416546118a0613d22f7c0bb031515e624384f68aaf165c37744ef8a12334a26dc0170046016c030839d07b510ce03e850901c612ec36d87f48863131c4f5440b897e131c4c840e381c601f4269807d07f7142436d897687cb367c0c443758b8a172459743158a120e3423684a505221abc21981810a8d0a462848544851b100440640f98aaa17ba071c5ed01f2038c1468291237a479c2e48687105a494c2ab8d1906ee29c418d8af2852348f41ba428d80fa1b6c28486a51a22488c2fd41fd8a4213ba07cc6a500fa142436d80f90c821ae4142827f0c9209bc32a85550396038c2fd8431051a0c541f281fd0522198c2bc43e587f60c6c23a83ff0aaa102c3318cf2851b155436d83330d9617f48a7882d10661bd48fc8667104611cc23b8bea81f303e443b855500fa1b6c0e580e30a12136c2f683150c222ac4148866321aa11d437888bf14820a341f246f18db64884515461190ee17b418a807d0c220fea317c31b159d184686a831b08162c649118af488171b6c9108af887f70c6c58883fb16290c562aa83151502102c0fe45ed80fa13ce36d81cb065e42fa18ac31b0629136e03e86db01c60ccc1878241229e20b4404905123b503e65b7807d0a121a9436d8d1101c603e42fd4291951e0fec54940f98c222dac03e85090522361c26d847509e623ec2f687d901f113ce3338cda89b72da45b683fb8b92179a148c61112e6197c03e86db039614243348d87052211d466d8cdf0fb2136c43c80f997aa0ba40f78ff1053e0fec0ad816b02fa0dc407c84f289b719a435291230196136c8b5429196d6155414885c90bce27ba148c07d0db6250c148461196d6155403e86db0c222a0452185c91f9a20cc37a862f150a180431186c588b2231a317c6db163d18465b58d870c222d7458c8b608c2301f436d86690c2224d4148cbd51fe205ac14846118b92202a2fac0ff1d9917b69148b8c8bcf18046e990a489df11dc80c40e381c6190403e85090d4a155c2fd8cd289b7142435c8425215910c60b991d309f50fee3d1916681c70dd42ab85e709b617b40718bdd18ee30ec23983770a4212443df87d509de056c30840e380fa1b6c0e585090aaa18bc218861102b60fec86a83771522038c58943fb979a2bdc23b85210cda13bc1fd87d916ae1f0c1978d2b06a20b7c4ef443180fa072c284897316d610c41bb847309221f143d485f5231910c65e689df16ae1484218462f988643545f045ed80fa155c0e5850902e617b226dc3750aae179c60c8c1117921554308815b02e62fb423b852107c63f643ec87db0fa633741208d9516be25fc26d89ed12e62c12308c07d039614242f6d2bb258e062a2f3c07d0a121a942fd916c81c711cc0f980e287f7136c13887d90c6e13bc3e3815b07f6124a2edc66d03d61afa2abd22300f910c6239867501fe25fc25b815b0f9606243e0906887130bb41a8416182c21ee207cc0f917dd0dd603e86d30a121a941ba8cfd0c7217ec35c437580fa1b4c952833302d60c3c1288021052303e4463428d88da1bc2112cc3503bf170c2ff881881f311a404f407d802a077c07c8a95044a01f20a9c50d093d01f60a9801503be03e454a807d18921fac4b9828b898e27f20a9c01503be03e454a8225002a077c07c8a950fd6181400a81df01f22a540a9822584fe1faa0a9c01501f2077c54a87eb002a03e40ef8bf102a6306c03e8c490862312c3318973157a27f20a9c1df002a01f407c8c490862312c5f88a9505161faa07cc01500fa077c07c8c610986077c00a80f91546054c112827f0c0908960ef807d002a03e4630843118c62ffc551822503be01f400a80f918c210c46318bff1546054c145c27f06e9) (ReplayFast.packedGroup 6 0x36046ff9097096e12d4069819b087e2dcc7158f570152423a248c47300ba016c42188490f821f5c3ef84911b0237fc84b85330a6a032c0ad8401036a24940a7850f127d2f46239806100be017402d8f591de23ecc5b9884310921f043ef84910a662f3e1b8845907ad2eee07c894916be24dc00f801710f603d427280d11d452dce33086c30d7e0aac2cc88fd0d0225c24abc68f0c8e255a5b3c26b0a6614d421e80ab032e41d24abcd432289254e030805b12a6210c42487c10fbe12445b3853292a71984030805f00ba1b0c35f831d0bfa16e48d986828d1f191c0418023002e00842ec8677116a1a3c40585030c2234d44a984191261254e030805b07b21054971480b81f21464405494b8a3221f23bad1dd12960b7447e82f510f609c43ba895312ad2dbe22d892496db018402f805d1db63ae42cc8ed492af1b543678955866645124a9c67d22dd1dd647e80ff01f21314330864700c2017c4c389490d0617742dc85fd0d7e176c42284770eea251415884ff09ee0c840b9891a929703e404d806100ba260c4a5898712923e0c76784ab1f2e136443d80ff11fa1a044b8861d0c0e3e7a4a5c6390c8e020c02e867f0daa23f44a587790a16136443d86b901fe446c2fc913b1d65252e33f88fd0cfa25c44c180f90136018402f805d124a11bc22d8f7f1e8a3b2c15585991eda1b1c7ca49498a32261a49dc0830d7123ce28c88fe918b1324807486d838e182617a81568747171c5b740f997762554030805f00b6199c07c860912960e8c46285dd0b7217f449d88f301fe21b4177823f040225244a985c923f2253e6e8868892771a0416b9106874718244a583a311e6018402f85dd15120b745d743a381f2253c1d182ab1275253e02f8609129601845dd89550bba03e407f886d179e2524333805b0cfa254c2dd894f0b9215446eb8b6d06e222fc1ed847316e50e8e02f8609129601842ee85b90bfa03e45dd895512ae20bc25484ab07463dc25e7c609129603e45dd895500c2017c02d85d70aca16e48808a890bfa19f4479895712760aac41784bb20f645d249dc0f9074624a6030805f12173d0446dc4b31e91182607c8bbb12aa242c47980ff10da24ec46d88c504e218244a489292286253a304cbbb12aa199c49d860900be016c2a98fe103de0e8c11f48db927603e448588f301fe21b43048bbb12aa018402f805b05de08fc0f782011e963e144a484ab0b2e236a49dcbbb17a22552494c47308ee24a449d8b6b89b22daa485c2dd12152ebe02f805d0ca61914167490b80be0174164831d01f22eec4aa90f912ae254c2c4809b00c2181c8fe861d095212ac7dc46098c1223cc2e08bbb12aa199c344882d0bc61fcc4a989490dda07bc58f890b11892c7e13e8bd492172c7c18b890a963f017c02e832f244d182607c80ff10da0bd407c80ff10da2eec4aa86670b822eec4aa806100be016c344882d1066178c3f986f512a6252437691f9217618a43048371007e11641eb84d912520ddc4068e270b3238c21d1c0f905ea0b7443680ff11e503e607c85c1177625545ee894b074623cc3408bae8747017c07c85c100c22f744a585b90bfa2eec1d18b1f09ca21b425d89550cce1a2c41587c9179d2f765dd895501f22f462e38952979f2f3c33e895703fa20bc190893b1106242a5e7cbd101f12c7e07c85c1179e0e8c25d8bbb12aa199c345882b0f92136449490d70b22252c58f88f300be01842dc85fd08e612dc5e886470cfa255c4178521064224ec6a1890a97a317045dd8955175f44044a485c912a52c7e030805f00ba0b8c8cb46258792128a098c0a9015604c207cc0f912962c7c5e78599177625541d184bb0cce1a1c41986f50c4a254a13dc77100ba016c02886c7175e2f441588e1304f62f225e8c2a70ddd2ebe02e805b08f612b46f38baf1c350a3677c86c71db23bd415384ad104503e65dd83a312aa12ec333868710661bd441688090fe6026c030805f00ba016c2ee85b91dd2387407c867d0c3503e65dd895512a6017c2ee80610b7217f488085bb129215444a788db0ae6188c07c803108720a3258fc06100ba3ba411d8ec687472eec4aa806100ba0e8c77284c710da0174030885385ea3b1a1d1cbd105ea2f441748bbb12aa21b4263805b00ba2f3c5e8834b118a386475680a710a6014416e88f317ba065c13381bd0e8e1d0c87790f50f4201a41d18b1e97bb09c45dd8e0112a92f465dd895500ba2f4443684c71d992f465dd895500ba2f448ba8ecc97a3017402d80e702a92f3e02f805d1d6e0bd402e805f17762554333886d098e3adc5e782e911892f3e5dd8955106e0b744794bc99b6601a241bc271106e0aca5ddc06100be017400f80170bb22eec5e48ebb094e3af427184d710da24a45e782f1118a03d40688e80979f2f2402f805d17763ada5e4c5e5226e2f244794bbb977623cc5e6c5e5226d2eee5dd8bc98bb2018425984a901fe21b417d84e31f012eee2f282f700c201747688ec70b2246a44a54b8d9b9e1a1a5c4c94d10592e1e030805f00ba1a04544865305a52df6340910696e713644944b6f8c0e4b525b6c6510136018402d84bb22ea1de4333846f1bae0dc41eb4b6b87222cfa5b3c37108b20f625b0c39120d92d7e8ba8937097a2552283c507238d0cb60ce832c96af1b5494543e98bba0fa2463c6db118d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x82a460c4b90921214e2868d008c6303e424884c3016e09ec32386310959214602f805d1eb20aac7784631892218c404088170bfa017c2488685016e1a0c03091ae8c630204248805f00ba489c18e89aa84bb071c073814e83731a1434185890cc21a2c239882d105620d412e87c11fa61f243ef9009207644f425a85330a6a0d540cb8447015606e484583a48b37017c02e91b2816f124407c827b0cfa12e40408647016e166c30883e1062e244448c92071229166e330867d0cfe1a2c41a87df1056166c18e86c70a6614d4055855d0ee209c415782b10c6218cc08f87bd832a1a3e89c8d388c67018402d8e3d0b32390a2cdc6d50cc219fc34588350fbe20ac3e48535036a0d4417a831710c6239c85889068973130c07c40b78daa19f4347408184f603e42488081097219f428880b7127a166c318c317122102de330867f09861a2c41684af0966144431880b70c661ef4427c31712051ef602e805b038e039c26c81508c67191c2cd89270417143407392aa816f1f0426186471b0202dc319820b10a20c5c6a1884e8c67191c4788d430abb0c5c473420b81a61984138811700c2016c02882f5125238c4105806b10461bf42ae86dc816f02dc05784928c6319fc31886330a2223c2319c6310c651a3e199916f0d9d18ce28880ff10d518c633f86471a860c5c43180ff11cd12e625c80f88b37191c6a14517862e247a040c0f9010212e628c880b04f6191c256c3171a86247a22fc0f900ba016c2728939051b2d9c6c040818cfe19f413d80f909221984261851b0a22145c14688f7127a09c48a78e0110561dc4159845f08e612b4040892c88bf099c3e484b903b61bbc1ad8ca6851b03e42888491098609ec330828d0d1620ac3b887c90972117c13882b30b2e22fa22fc661098619fc345882b11e2117c377855b11f1165647d845b11d5117e33f864704e6350c473428d81f2145c288851b0922130c342806100ba18c431a84ad1dca0a34040885309c90a3607c84c30cfe1984478914f1c0220cc18e87bd16e217f42cd85c712850206030805d00b6385402f8ebb0daa19f431c86470136014401184ff09ea24ec8d6861907ee42d41ff8419082a107488d8ec31eca3b747718e671d6a00cc054808084f703e4248864709861a3c33e88cd04f61444460828d08e622ec27f84f507c2235c90388d2851b03e413d868f09221b5426186610d1620b4419882b0f7a1bd43b8845f051a19fc457867d119a198415982ad0c660c7436785fd0b3a171c46b428d8f92198426184b90cfe22bc33e88cd00ba16642cb8591051a178c46491f911ad117e33084c30cfa233433f88af0d1620ac03084b301fe217422f82a905ea255436386ef0b2a3e1a22fc0ff10ba0bd4494427b8d1e19fc457849101f2130c330806100be017413d845f1ea23aec07f885d229e136441588bb0f921afe23984b488bf03e4248868f04f619fc45784c30cc21a2c415877108be18d425882b288bf198424880f909861a3c33f88af0d1620d43ef882b0f9220b43e0805d00b6406c42e845f1176360429a80cb036a1afa22fc661092203e4261868f0cfe22bc345882b0f92406c42e827b00be13647ac427b8cfe22bc33e88cd09862134330805d00b6082c49f83a10b32165c2c88687105a20ac3f98bbb1c363bc477b828d0bc60f3c1e488c911ae3bb476f857508be00cc13d4bbb89620aa4377493f8cfe24fc457495580c203fc155885d05ea3daa49fc06100ba3b9c7b880ff05ea2172347c49101f2130c030805d11c614643478ee7127e217407f8f7105ba22ba49fc05f00c23d4c02e8ee713563e0c15582df115d1a3e07c88e30a321244261868500be01743478f591d7e24fc7ad90a51faa20d422387df12aa045c02f805d1d7e016c7158929079e0f2416f8f571e9e1a0c05485891981255607c88e30a32017c02e8ebf00b638ac42e8953823e14d249fc4b111c6146426186850b8224fc42e80ff115e205c340858d119924fe471851909b2254c45d468f8cc2018402f8677119a1a04457847d09621a3c2e085b90eeb17f440b468f80ba177477a46778b3246d223ec9ab055611f48a7455780ba0aac767449181f2124446e85d90cee146447144918aae1dd434784910cfe23f45dd811716be24dc33080f900c2017c02e89551ea23aec081893f1e812eee5af893700ba007c00b887b01ea139407f80d11d0d2556239806105ea2dcc6c087bf0f9212e415589551ed52dce02e805b16cf032c0e3814e927f018402d805f1c5205240a58e931e1a034c03245578eea1a3c2ab84910cfa2d7c259893f16ce13925b7cb6f13052d9e17a895522f124fe4b8809b00be017475e85990c323bca2abc7750d1e124433f88fd0cfa25c449b847316be198407c805f127e1f2c25b84b50aae3d6415585991f461b1c7e145578eea1a3c5af80f9092219fc47e893708e6198433e8971127e1f2c25a87e521ee21ec1388535036a2dcc3df8b670aae1b54330805f1d2a052437783510b261b1c7ae4b67836a21ec02e805b16cd2dce0da90f710f6017402d8d8116cf032c35f49579ace38aa49fd0f710f6017402d87c11b02032c0e386bf85ea053a248c7750d1e24dc23980f916be2154330805f00b601444c3894912ae25145dd811717a2254c1e784910d861afc1358b670fca1f9c3e087d70f9a) (ReplayFast.packedGroup 6 0x1f247e9866700c2017c02e8519223a205c18e85fd04d6183c169826f081e16647db86331dce12d41e781a108f63ec4054895310961e5222fc77500be017402d8519102e124475f8f0f1c56117c74a449180c201742cc86331e463b9c74f845f814e0574017836285f70204082814304f609c417d82f5036d103e030805f00ba3d4c75f859309621bba0dbc1050976050c07c8519102e17f48a7882b1fa6018402e805b036e0eb443891eb10f10eb6030805f235d06de8a7882b1fa644741918519102e20d43ef87330ee2199c07f82b31c363b9c33b84470dbe04c40db853885f70204082814304f60bec17a887c85f712ec07c914f10561f243338685022e03fc27282fb095a202c858894685f711c423f880b096d09ee25d80f9229e20ac7e9882d0f821a1402e82fb04f6117c26c887d01fe18dc76742fb897603e404c805f003e0bec47f8c310a2d0bee8a7882b1fa6018402f805d0a32447440b8f831e920c742fe8677059246bc47b427b80be14642ab911c82a3007c00b84d709c603d20a1c0f90286237447185190bb1050e17d8143020a020407c806100be01740a8867504e203fc13d85d90a32135c49c847301a243cc7418e851d021efc34a86ef0aa2165c2dd897484f7050c0a880ff05f603e402e8949081e0d2c767415185f6050c04080f9075a252447e840f00be01740a8834304f60b4a207c05d0d22103c747811f1d11103e08d81251d5d0eb607c85d911e603e42ec851905c20eb217dc143022e041407c801f002e03d417d84d712910bee082801f002e050c08b80f5093612ec04080f90bb2261c46e82fb11fa451404c805f003e30c217dc66d11ba018402f805d04e203fc75f8ee71dbe0d5410b83211236220c4a2847703fa176c3e584471026077441142178cda1bcc88e415180ba054482d88fc82a3237402f805d05f5050e082808101f2017c02e814302a2052420785d911ba085c47e82fb859e09ee1429144842f052406584bb04f6261c10b8d7505f60aac494440f8286041407c84e312910eb602f805d059e0a1428b415182860bd40a842fb88e619b4030805f00ba016c25b85db1c363afc77387cb088e166405387c1198240220a8c143020a12ec07c805d00b6053c0da81511292085c13dc4d9126d085e29a87e50f822dcc6c0415189c604120a1c27b01f1041607c805d00b6050c082815502a2085c13dc87b04e7252c2ec4217898a2ad20a8c05d00b605542618ab512963e5a082c14301f2018402f805d04e60544331827b206620ac7e98519223a39047d98f591de240044288267096219dc05781a1023604140ed821684f712e40a8c0f904e6050c02e805b04f6146426284bd0bb2390443d893711ba05440da82fb247614dc3f287ad06e20e34492840f06361ff217dc4bd126e018402d845907ae0e345b7427b84e6050c07c806100be017402d80510a3219b42ec8e411f663d64778900110aa00bc258811b015e21ec0a881b504f624dc4ad89450a6a1f943f187d71fa6076c7e3912f223a0d645d083ac84f712c433685190a6a1f943f187c11fa6076c804911d06aa2e8465e42738286017402d88e304e605440da827b05f6261a13dc0f900c2016c261914f105a20d43e087df0a6a202c4ad827b127109ce07c805d00b621f426289bb036a0bdc4c3914f105a20d43e087df21e624e44ad880b0a69050e13988e30b1612440a180e710fa18c44c385d90c6f202c44185168c6303e402e8317229e247c41a88830fbe202c72089531de1050e07c806100ba130c262898710fa17640a184a9094e14b475544918b1609cc04080f90922130c262898719ee21f2248c4911f89162e13980cb010203e400f80170fee24e407a8d810f8e20d48a78d23130d09ce06580f900be017400f801704e603d408b85191c8217645af8f591de23e5c0a18f27014e06542de8519135635d449b45578aae3d22139c58b101609cc2ec80f900ba3f14073887b098a3bc407f82dd11f9166e18b816284e719b407c84c300be3d6402e8ef100c23ecc258847d1c82039c2cd811f014e065443584c30cda26ac13382728b3703e4261866d201d162e07c847f09fe13dc2cd85d91c82162c46e84c300ba3bc442981790c6e21722c5ce410bb211fc27f84f701f20174318858b10a605e4778887b0c6f047c79346319c82130c23f84ff09ee214c02e8ef11a8605e4793811f2219166e28c80f88b1712ec07c8b5f098a214c43d449180c201747c084b31d9909ee8048bcf0a7509ce34588350fbe20ac3e4882d0fae11dc3018fc70a6612dc03a84370fd106e6057847b096d03ee7678e0d1c6d02de22381d11025020607c849104f6020405b8631037203ec4a3887d08ee3f44301882b02b61f2480d88ff249a145a07dc1b9118218c405b808104f603e4248806100be09cc40b85fd235e26ac40b826b0d0a198434182a501f624f4306894081f73f4441587c908ee180c25b80fb062e1cfa139c64910d609cc3408871102e183443a427390c226ac301831d0642056c18888628373230405b808104f603e4248866111ce23ac13981b90d1620b43e082f50d0a017c02e8ecf1e920aac4d5845e84e7239c330868105be166c18e832f13561a1449c8975123e11cc22f82730f7e1f1c31b87c9106a37c42c58686837323fc0dc88ec91d70bd47cb48e78c8e)) (q (ReplayFast.packedGroup 6 0x1dac3c6800b1cc6073c1308e4f02ea32fa0e7ccdd0c26393402b8191211e01d472381ad035e073a005c269001505d62c483af1caa0edc72e923f17ae0ffc209817503c22e242e684bf070105d6273819104ae0bf40ba8e4709ee05a432a80b5062206c4722400f811a397c2228e57001e1bf469c85a1876e33720e7c5a11ca5003e84381b3012a184c7268d090b1243441088e4f039e003c6458e451cbe12a41db8e5c9917064404e81ad1c8e397c2208e5906ca095c1fe82fd1915342672f8d0188821e5472c4cf7836233ce9328e448eaf06a40d38e450eae391a40ac1ab036206bc72488151c8933be054843b20dd33ae66e8cdf9862380a66ece5d1b9a04ac0d48e4899b700c4224906e902b205472346138452394228ec269086a113422886131cbe396c72c80a90dc614742324cd3815241ba667c4550651330e0d88114996316448cc4ca7845e394264bc3bf1cad31d611d8e5098c70efc72e489981862262629ce510682394a086c117023e04347224c4f80b6027a61ec43b1cbd0d861b08dae98770e942c88e6098730d2c7284c35815201a2618c2391ca10aee15d8e508f4b0d6440087a5218a3682614c0772299308e00990e08f5709a43d54bef8892397a005c58f00162fba60cc19f1cbd002e000800b19651b8e03c84371bf916867228dcd0dc504f62d08e49027a0304723819d0686394a2d0c1931c8e0bd44fd459f8b42167a605cf1b1c3e048c7544c05824604a40958e7e8b2f029c87644cb8b2e132a5ffd0bd1385245e28189168853143c2144bf586aa368233bc4010ced2fbe1348dfc97db066c39e874922a605925f0d12708c52f767588f211e2114ee22d853a892711cc25f849297a3134c8c445b58c92194c2da4bcf8b2238fa5ddc6530b052e8632491948f371e6c3ac4b899c9615c472a42e58bca0b925b9c5f90afd2dc695990ae96cf114c30e4b0d8b8a2852476c3751646171c59348af8cba197c476886101a222ba54ec0a91981084e0e88212953705cc92645498a9215140e1846a950732c40354a43a4e62bf24ffc0a91acd272632d86590cba252a4c8c5c71419255e5f984cf13cd25564db81f3141d254e26484cd13fd253e26484cd1405252e6018c150b86302a4a4c2f5038e05624a3c1c90a91250e32d865d1286171c2e48bfc9287196c32e89419802171460447a38f521e8c503493f9e963b441558f728ab7156c2ff85c71ba9162e2ff858b212924f618b89ac86d319741b4493b8ec200aa49bcd19236124a62fe8950924f177411f492581e20c6c4d6491f8a160e5c24e42e58cf60b920f5c4730cda447428c84bd03d51576286855c923317e42c349158a1a128a483c6b50311240e28b8a248fbb191c3ee48f98b221dda3d5c4470f551e7e0198357080a1e7c479c0a100d123ae366861691831b5456886cc9027111c0e88355102522ce4a7862890ff3a2c095811f1d9906f60c981bc9063065441848758a0a2c32435c44b24dd215651c8851862e2982426c1931d49212e1e383cb0a9d1e4e3c987108fef26b428c89b88fe315942e985808fd306a40c447e38182290a3e3c04301e91e56228836506511dde66783a5001a004c40347758aca470a39fc05500ae0aca390c0b902211bce0d881128da31f0469546918cca272233bc43708c518de18b8a52809f013c10342f185e2080414e86490ca61a6435785808c6b130c3f840db90ee00ac06d829e8c6703ac26c84a08c6303c481b460f81e2256a2cbc597132a13244c844cb95062a74265899e8b2f133c2668a7a8a6f181c29b45938c4642442b9458b8802188a2aecfcb0939155e29182648a73080458f45378dda1fcc8ce4517a372436437644b985aa40da256c4bf171240ca248c4e91dfd11f62cc858f1f09117e01780b1014e059454d8066881f101464b42fb8a5a066421742e3805e1c82169c48f06f909be27f918084bb017402d825c836f0d1c3664151871a432a0a5c5e50ec5050e082814b204e03e41378143020a02040a880ff036d09ee7a382ab1edd09be26184c510f50546082805d02963b3436a808106821b320a5c143020a052c0a8826f11660c6443f426f810233f20a8c26f01fe1b4404085d90d9a0c7407c85110cea09c415887730eee1f0439990f30976054426b892704f604b418b81b5222a240a13dc081062e33f4885414b82960414137c081036f33f4887414b828619d4082808101fe052c46e8fd110561dc436a86cd19fa0c7445982770561052e0828081029606da135c83d25c506de18b8cfd1235052e0a18271020a1b5407f84bb0102380418e86cc828704140408cfd207215744574105810203e4030805f00ba041425d8143229e20ac7e9814b11c6146488e8817063a17f40db88af05a6194c2df88cd250a234a0dbc14b01f204140a188e304d6217428c84bb229e20ac3e481b70c6a406a135c4bb229e20ac7e9911d0a32205c135884d106a1f7c3e4882d0f82199c02f805b00a2045c26c88bb08e6360480488c50a6612dc25a81b9032a02ac21c90c90f2a43bc23e89568297050c08284bb010203e413d82fb081e09bc08b814902960b8c479845f11fd09be0828143010209ec17d840f097603e48a7882b1fa6124428c91eb04de23ea248c2dd11fd103e25d80f905ba23cc47f88f7102e17f41d6426f8976453c41a87df1056) (q (ReplayFast.packedGroup 6 0x3c1a08c311c06017c726805d041a39142e080570002394c5c381a10b7a04340df400f82d205d47318001013e09a46188e03000210d40e786df1cae09242288e5b1cbe396431086e3001e067c0d281d91c8e394c727830d1bb6074472541cf9862083a0bacc311c0600048828e5b013e073c21a845508a6395c72c8e5f0e5a01e43ce90c50f0a418c3838ccb0062392c1118e4d1862380c02b80011bca32c469c8e53054a04340ba425588722d2a126cc751cc1083e701820d814e06fe61c8e48811f1d1c877800a80af023c72b805719e502561558c52811f015c7228055011e025421a8451089a115472f8e591cb6398c0d18079039e1c743cc84a91cba0ec41de8e551cc2188433b41698c26393209ec2ab041d015e00f800100ae027a048c16909ce0ff202bc0911c9a083409e8e4f086a093472980570182391c03a808f04aa395c22884551cbe3964731819f09d21d142f5871d0dfa091c0df425581223934106813d1c9e10d402b80c11c8e01d404780ad04aa398c2298e5f1cb2067c132873d060640a212ac4350182391c0478599183230a2106c24d1ca630c470180a702e904f61268e53041a394415c813c841b10d40488e4d00ae03047238075011e099438d90c90e7a418c86282551cc608342288e570b32308c21a83a4841b03047238075011e10d40488e4d00ae099439e80ad004a08320dfc43507d60d641ab8e571caa0ed41d88e03037e34e212ac0ad004a114c106ce5f041a3962126c0c11c8e030c0568025063a093412a873d05fa114c12b8e5e85fb030472380270186031412a873d063a02b40128e5f0576095e72c9029060a095a15dc3fd07ee140427b4255849a0aec0608e47033a0244726805700ea023c00f800104aa099215dc01f0002073c04f844f1cb509360608e47033a0c7406180ad003e00940008e63049a073c04f8e5b089a112c72b8e5f1cb213a415d87a71002095e12b8e4e8577073c72d8e5f08963964274873d02c9093673182bb0182391c03a808f033a0244726805717de1c741238e5f049a16642c78e571cc21e541dc8e590766396c2748d5d1ca90aee7318589049b0304723819d063a024472680570186023c01282571c9e076418282bb049a17ac72c8c29004e007c0008435087a0fdc8888e5a857701d404780ad0ebe434c39e913f02d2111c22184e71cae2f5c72c42578622095a048c2bb018a030c0128cab195208840488e5703c316ac2d98656812332a465580c50186009411080911cc616240608e47011e025417e8c1903c10bf622380ad004a073c72d844b045a396472f8e6106b213a41d287a50f2e393c842820da0520bf412b41e1995232ac0488ca71c06398c223858900ea1b9a047c613011d025600f8001013d02462d48a98811f00044e78e4d04c2393c012825704d2398c2298e5908aa395c1ac8e5f003e098472782671ca60254048808f015a009c00c82fd245a0c3472390290e7643147f88e4b03a21b940188e03047a30ea0dfce5d025605d672883431c91003e2c7826904221d643cc87870a39000e08f819500060192005c0a70256019a004c759210e1e1437e83a5000e01aa000c00f1cb630f40048e530362391472f800109523972000c0011c0605d464b4009801e396c0e780011c0600240f08e4902ea395c3098e4d00ae064413382650e92397c29781bf077e33aa004c1751cae01d472381ad1c8a397c2548c6280030784724800f1cb6073c3098e4d001601d400080091c8e06b40d78e451ca6047c1b18cbc80170784724800f1cb6073c00586131c9a06446fe8e5f04ce394c0d881af082639147238dc31a722fb438141e1801e396c0e7800b0c2639340c88c31034e06ac7018e472102394a0e7c0a919bd002e66f800b0c263934133820d1ca6104c2e68814801716240058e5d19ba078400081ce801705d472b86131c9a06441de83b11cc2395400580331cc641bc03c8d271cb105d63098e4d24ca39140d88e5304ce003c72d81a91c9202ac0ba8e0308721b7c2cc8e63001e396c9328e45035239240558439035a391c03a81910c26393402b81b11ca6099c3d087b71cbe14bc0ba8e0308c20ffc1328783013a162430e86bb0a4e139c2748e5920de437c0198e5482eb003c72d843924ca39140d68e4700ea06443098e4d00ae06a472480ab0362394c13390c9218a397c0ba84a71cb905d61e983cb1cc22d3c72a400f99be003c73081751ca606c47228e5f077212cc72b41758b4205d472281a91c92029c72f800f1cc2064422281bf0a5a0f3c72e44458b4205d472281a91c92029c0d68e4700ea397c3098e4d04ce015c0c887430e921e843aa84450b12340472b45a1801e16847304175801e39840ba85a1879e33720bac6131c9a0aac133800f1cc216843ab8e49014e327c0ba45a18e5e418c3098e4d0556003c730918302eb08d4725400f8c26393400780a71c9206a40d381ab1c8a391c72982ab02ea1d5c6579007000a1c0c0354175801e029c72481a91c8a397c25985a11cad003e00786131c9a06440ba8e570b221ddc1338cf71ca517363938d38882706ac0d88e49023e39120f0c6131c9a078472f417582ea396403c86131c9a397c00783b71cba33740f0cd3921de379472981b1095239120bac6131c9a003c0c883b7075e337472a8d3900661bf437f87050366) (ReplayFast.packedGroup 6 0x15de077849b254115ae2398d9a88bf049422f43898db20e222b1c67d0c2a1b22293c38f123105a622181688a3b1b6c85c44ed85be37ea257c67d0d990bee03a81d325e63212047c08f05f50b8e05882e2888b099c6694413888237221fec09d08dd0fae0c58045031106360258047031909161228dec87cf293c62d43e585de1fba1bdc66d24ba176c6c58849023244921bcc7b50b050d8e22d862286b72bdc95887b521264b4a1a1d0470bc62eea184d00b0b050c0e1bb857285fb15942ea897c85a30cbc0a642af843a46ba153c68d025a1ccc41a42a184fa2c7c16a8bbe84af017c375424d92a6255a125c46d1ff509267658e97023638ca109cba9062e2c72107cbc5062e2cf2106c5191839078661085191881073e0e78a05097a27b20edcab503b63a0c0948e1083b7048c08e8e08839f130c25f89e2829b1b6c6a441498b86154c2c94103965a171c59a40d384c230a2066c87f181500563238649039e005406680d30206350c324831b0c0a2c22081c1030a1a12ec2638853124a127a069c647019a350c00a81cf150e034c25d84c710a62652081c52116b5034e8198649019f11dc2b540cd802a08340e786610c8e162406680cf139603fc2638fd1105a20d43b687330206034c5d34103922a032c078812d025e2b6c0538271106e0a6437c826703a200c465940d3819a198400a837107222e946eb85c91751033e4738014819b005410681cf0cfa191c1908247019a033c42984bb1356148412483171611033e190850d0f4626ac25d849f01e224f2066c20d039e0c8400a8647019a033c4d540cd802a191c06680cf8976214c30783172425033600a826f02b6073c106832104ee19842c490331c0220bc416882b095e1dec411877106320c2415785e90ff50056323824b1a8600545c9831914f500563238649039e083400a824b1a86084c28181030cc2191425f8473206620ac7e987c9019a40bc25b832101fe272c0e384bf206620b43e0836d095a124c1b880cb110e160a066c1cf097e40cc41587c90ee220b440487c108e6191c3248681041a00541258d430426140c33c86610b12148c2bc84f5122e0f8408a820f06421af40f085ad0b5e034c15582a703b6435c411835b06da033c1d28b8f15b61e5c4b98563095a124c4e585f306f2033485440cf86b612fc819882d10121f042c4836d074a2e3c3cb8563095a124c2f98379019e42a2069c24d12e6071c56d8271056612cc7a08f0d1ea205240a68e9301a638a2126c4e5139603fc75e41e1839e083c35e820d0642092c2bc86810c8e245c08a850309ea12fc819882b0ee2192400a8d430426040c33c86610c72190c12b820903c2093427289cb01fe3bca126c973038e2b6c13882b309663c947c38fb5029205347508e3f01a7034c418420f8496140c32384f702b613d40e784bf206620ac3b88649041a00546a18213020620bc2fe824d04ae082492d82ad15b603fc10742578b720ea41d5836d07ed093625f882f206620b43bd84730cc2192413b8247062e208c18485e9140225cc58d4213974a091c109424b8c92092c25f84c713c625cc521424b839e40cc41587c91fa620b43eb8103041a198412584770a4207f489e903b096a17f4190839f0b7201f44e58fe505ea13b47b085eb174d092e543831900fa2e5a081c015041a073c126824b0206175c60d41038c8e350c081424d897e17545f8424b8b82447c4158fd30a4240ec89e84770f92190c31c86490c8e167c2d286610b1207f412584b5096e45fc1e9844705560f247a78e2b153a3d5a125c4770a4226ac25b82ab1eb1040e0e78015041a192408182470baa084e4fe8973062e2c5a081c0150baa2e9200ac661002a20b434586890b923f3a00ac20d039e19843bd87c1042629ec00a8277064212fc239824720661be44d5882f104620ac08181010a4215542ac8771055e09a418b8493095a0dec06a871f0eb606cc125816506110056109801514b109263248972848f0c8413b80ff098e1be2109c20d039e191c18d821315fa091c6a183191725091e3248be30492131c12342498cc21924819882b0f9207f4123c97313c5084e18d8213063201f456d42138f8219248108492841f25cc4e5420d8d0201f452383191689082e18c8ada83b30f940a741cf8cfa073c590820d0c8e076433086490d1620b43e088ab019603c42498bfa839f191c33e820b039d083633e868116ea312c1068bfb041e2c84239864703b231542aa88be841f19f432381d90d022dd47e6867d189608345fd86470cc2192441687f318b21724107901718a9083e2e4847303b207bc15080cb1719083633e8647041e20b43f9820c841f07648a7420d8cfa191c32481cf04162c8407882a103de24541b8857718a9082e18b8d431755073e33e86c10c8e19f40ec81cf105a1f04105864917f1082e61280cb01e23ff45fd41d9897e131c5fd820b140d073e33e868116ea191c0e78fcd097612fc4298bfa839f3f4450341bf8ca6191416541758876029420184e902ca1d0439e82470e1e0f9c003807e82d30d5c6e2410d8836432a04ac1950b2d015e0198c34801f04fc0874001849a05a400780010b1e1644731861f1cad003e007805d00be39147268057021a025447b410d801e30c4701805f1c9a0834152810d1c9608c4728410d842600c416840579ca2)))) (q (q (ReplayFast.packedGroup 6 0x3c425c82a3053e063c545823517420d1c07c846f0b7e09242ca8b6f0d4f08d402f805d0ff624fa2dfc10510f60a3435388608a2f017c02e9227063a041403088410d0216fc54485fd0b82461226dc98312c6261c28b8970851b041443c82e900be016c2e085c9047e0804437425d86aa0df2082c28d09b608ec40a87a7038e097408288bb16ae213a146c4db0476205407c88530b82017402d84c9239220b43e0828c90a7229443684db04761e9a26dc853114a0bd402f805b047e136c100886d8636237226dc2f500be016c11f801700421e9c103441f8106018402d83dd07b6136c20f8cb690a7214c02e805b10d9214e4438852912b1fcc3e08d8111291fee10088ab113e1fec455c5c50b9225b244fc20112bd0a563318294836f1b540db4853913e018402d83d909be136408283710cce214c41687c105ea03e402e805b038e053c5ab80cb23ae213c45d489f8136017c02d80170042137c08286d505ea08fc237883d040d226e0438a8a912b24ac49a86ed1259221e17587a690fb19a433285dd11ed203e18b880e8d2323ec47a869111ed1c6e18d889f112a1c6c44d479d89b21e72429c06100b61a2434585c124d5210643d887910fa47f443848379e123cd42978f309043047c08c8c7a902b017402d81cd09be18223d3c05d00b6071c3d344e189c2017402d81cd02ad0b5616a90f8861f131c25f886684ff09fc18744ff89fe24ba407c90d22262442139c27301f120062e3871a8ff7171c4ac47ef8ca2191c030805f1a991d9e36987668f4f03940a747a5833206ea3cec4d3028509ee13d8ecc8f2709fc4b5478d81e2245432a829e8f0f138c26e81428f07116445946918b8e1a423bfc6690be91dee18e86a780be017449f46338bfe188a075c687105a1fcc6b28d8312d1036e07582eb01b616a602d805d02a9036e6b6865505d61a9c06d40e99b3e16a206dc0e901b60e1431946a7850235b2285c5f9072e142c353475f871e2dca064c0c925d91a5e2ef839109ae1a5c35786b1119d129628684a48eb7191432384d71a7d1d5e26184bf14f51d56013801f09722e7458f47459f3a3e142598ed08e0b203c3828b088e870c5c52a47418a06061c03e81768e77482c19f47298e521dac1bf472f87c64a6a396c4d30a0a1292196cfcb0945073e8bb81ce833b067419683050efe42140b347278d461c9a319cfcb0c651c9e32b8487890e1214015471d9d523a947648e651d9e064c0ba471b8cca17fc2fa455b8cca156a218c4bf08610fde22983f68e1f01d441047058a422c8237cc52118950c3e199830e8dd7016c021893a88fb3e8423e8f4a8837106c0c345e9830e063c28180968b9b00bc053812500cd106e872841a800f3e6c7998f8f1f02001c7a344958bd21732181c377092a0c0a2dbc6490ca616da373c219047d1b9602f805d11fe26144c389650b922f72371c1211c090bee1aa82fa8dbf099c1318f3a8daf430c27a40c38186330a363c4770a4212d2362c32122391b065278c42868708041a1445f8326117a047c033011d04f6133813c8d7b19b492e41fd804a07f2014c6a5005110ce2b7843281c715bc071431589a60c52074c4d901d10ab636c82ac801f06a4007467792862722330c02d11e5158e34291868a0f1b5c283451b8da6158a20dc1ad20a90bc62f082f086b30a2446841fd803225ea0f2c66d03f9047600c8840816f04744c54089850e4b0201bc04b03c9003622084010a5e35740b08802800f074487090870dfa1d643c28599088e09547bc800d1cee0e940038359186a3e2c71a841b0e49003600681d121c2421c37e90f50b3209a42238037014a30d44038e35011208f47cc400d801a02da044c0890f761884232851b1f2d085613482148b571b642d545eb86ee132449b45498bfa206a298c5531326170c904830289431b5468f836289271524343421781fe085a13bc6a319cd06e6239866709921a2c462882d105620d43e087c90fbe124c80484b7037214cc01e81950232035405587230a61085e1908277042d040e08185ea81d303a41c984a083db087c0f6461389ba22d2302c2771ff10d6e2f1835a8beb374c344429381960a4a293c2dd0299040e36d81028733178c293410382062ce459a8605166e1b142fa84bb073242942a4c8330dea18a21ccc10316722cd43028b370d8a17d425d8399165a15242e085c909a62c941b68509118e072c1e192670c1f480453a460589ba17d628489768a9314240e68d90855b19e468641c9839242b2081c5090a92040c26e8b368207418408190391599040e2a484bb09be26cc7e6882b0f9203fc08190d709a62c02081c5490c0a17f426f89b301fe2cd425d8fcd10561dc441986f5073e17d4311831d0d8e17042e48103055a2c9410490fc8c0b2cd42a484bb0d9e42dc596920310561dc430284df1365181618e8ff904ee0ccc570454991a614242a445f5966a457c36784af166e17f40818b048be7131c2fa45eb946e0c6403e8ae08bd317a4636860d18e517a6300860718d517366388c790bfe31da10ac4470b3208520a4c607029116f6285849c8b67178489b45af9e163adc08f8e268b570bb414e86490d3516a6392814e85430cdc15045a585be0cdc8bc45a1862e298a2cfc43908c5165e01c837d0f2601fa0dfc1bf0b6d164e7948f2d05563aca2bcc3171785) (ReplayFast.packedGroup 6 0x36e1bb85eb0c5618b43fc8572813749f48d84061899a018204cc5fd1031023633f82a0810715541f1847506ee1cbc920904f0f8a0c1c90d4081802e1b4c907851b0bfa48346924061a4fa47c202fc459118d017601980a7203d016e35790b680a3005c076888e804302e4087401f9132043a00bc0170042007c02884dd0b550086010801680a3005c36c805100ba005c028801f0db20a743249056803f005c17b801e8047170c29b401f802e22d400f84d7002d007e00b801f00431e1c45a401f80b6005c04c82db003e03e42ec85190042017c1c4808100c203fc011807d067d008e07e80cb002e007c2ec80f92512008c0f78739079e177c44a91030e6214bc0964081802e4a2404d82730c32412a02fc0f9002e176428c805b00c2017c82e827280c3005c16d905d11fd017e00b80f90bb2146407f905d002e1764944809b12ea179417892250c3a25941a385c30ef62db200fc01709ba007a02dc0170db2138402d805d81021e1c34d405b802e138c00b84e10bb203e40f7881f0e560ab42d480db0b82032c02d8519127225d44b28d851b01016e2ef801680a3005c17682f90285008e25d8021916a005a00fc69f002f018402e805b0046007c00b81050492023401080f505d201441ce828d046a09ac02f84bb019a0f74433846d22e1017e16a83ad04d60a340f7801704920144082801f004203d4174805f00ba020c9139239029a1b54155830f0f26085414a87fb01d50c3e00b81050492007c01080f505d20a3411a805f00ba489c2df826b011a016c06683c32206053407c92390daa0b541d6805101f614bc3728513128a1a9c4784083811a005c124802300a20e742878083020a00848a38c890842231c02d8061051a08d404680170492008c028839d0a1e020c0828021228e322421084e507b90b56135828d011a005c124802300a20e7428781050042451c0418099003e0b541878c8900fa209c20c8fbd22de05dc3f78610861f09ac146809b24721b5430d42d5811a005c124802300a2488c1ce42ab80ba005c0828249003e008407a82e904d6016c028886f09ca0332135c28d046a092402881050042451c0e5826a851b023400b8249020a007c01080f505d2018402f805b047e16542ee83c507921a448b7800680a3005c0828249003e008407a82e900be016c10085e3047d008604c801f002e0144010808715161d040c74021851a0144010808d0106143c8b5842706990a3602880fd0dda0144010808d0492020c011801705d212e412d82a301fa0e7411a850f22d616fc2138c8880a3008412481050696072c028825b054608d4135c4e5083d085647e891b09b60c844c34051839604140a14021820a197c01081cb0285008600b865f0042196c103808d0492008c1ce810500be016c028834101fa08fc43d885710de21742ee843303e6203a028c08d0d6a063c086865f020a017c02e805b244e014410a826b104218a2135cccd1a8a0aac4574215802e197c010865b040e017c02d828c811b0924082808300c2017c02d801f002e0234174823b06960d0416e823101ea0f641ed845909760854971850f123245ac2498b43082e0d34028826b05560a3669d8c871abe00c4418426b811a0d2c1a08017020a092400f82e901ea016c030823b07b20854971916b082e143c0418b43069a01446a28cd922c23242028c06100be017402d80511a1633b46648d0718fa33fc03c843f014e00bc0928197211e099c67a421580b60184046823b07b2005c0828249003e0ba407a846d11350236030805f00ba016c010826b069e0a341878235042a3b1c75b8e111da23b141aa85910066094476090d10eb2421c3c286fd074a0234034421580c2016c135834f051a0c3c11a83db09760f6422c83430136017c28b8e2f1c62389c1aa80ff0926085416a8b7d0c3a38ea28bc06100b609ac1a7828d061e08d41ed84bb07b211641a1811f0a2e03fc2494517846a017c02e922705aa2df418e834709b61fec78f449391fa23d447d85c923250c3e02f805d00b6008415187191d663ca4712824f023e3cac784834702f23cb42c983271df90a36135810500c2016c43d8879051a16541878669046a0f641ed84590976124a187c249020a21ec43082d5175e0c3c28b434f84920d3c08284e500be016c0f7823f069e0f3c463434f84d607bc5ea86550c921654348805f00b608fc2ee82a30cbe0924041806100ba0f5c0668347069e072c0c181791b2e45cc8b784150d9613ec4058f711eb23e9c4098fc28d23092402e805b097603340e58b5e8b2b1c6408288570632218a135c6ed0b2a09ac2f185dd046a170425d8017020a092400f80f500be017407e834703960b240408691227621f434388330dea1c6c46b88c9119a47e430381b711c51a4602e805f002e0414124801f01ea03f41a382c90b261a4447e426b802e0414124801f01ea017c02d8021047e081c37680fd069e072c13546ed820a18a642b831b10b9165600b81050492007c07a806100ba016c1eb83db03b611642e085dd0bc621e442b886f10ba21c431481f321221bb2124c10504921e743c685948f3b0924030805b05d208ec3ce83da8493041412482e90b2b1e741fd814284930e341c8850d020a017c02d8017004209243ce8207047e0f146ac81428493005c043850d0136018402f805d00b6)) (q (ReplayFast.packedGroup 6 0x108231dc5090cb618ec0e5883d113603d405d909e8687021c53a425b8ca60a041418249214103b612d9047068603b442e486d918e0f0c1fd448382221c84241918890cf044c37981a906a1218e5868a0c90c3463c0d8860890bb0e1c14a485789be21ca429c20305f9214660086f714190a5e0658297255e13fa397c5f90e5d213e0708b790b8a2e02423c4c713691cee227873a82b3056405c8156908303845ae85c916b120be28c86ec904f0eec96c47eb8fd62a52106c52104192086174878c9033273418c8996902f30342648c508f1b03c43c6829f07260e1414a481593d22b9a374c6e906320c5c5134811901e07fc0fc880a901f0a7415180ed0529202e0288295053d165629c859486eb0e5c1ba439b8c8a0e6a3fdc317063629723fcc7b30f6903a617a80e88c5f18bc52647f58f3a0c6c428451b8a364a940b5809e81d3143407381c7031e03a40c4479d8f3a28e23e2c511185d1e16526831916991d4e558833e8dd32afc18d8a3e8daf0344266868b09c220b42b887c1225114e618b831b14b5142e0e5807c8737194436b8daa81c340e4070438b8dd243f2023c0470096063a109c38b073506e61cb8b7281c306e4109850b072203843c285390b8e1f12306c3910a0a134c24045398372084c1c880e10a16149a070c20101c1142e10981b90a16171c1c887850a1a120426987b28903170418484810939142e29c84c70a16199c345882d105620247e9831b062e2aec559875314c1142e3fa921086eb14342e085f90a16246406f83748a731fd410981b90b820e4429c8a23143628543068517140615362698ff70612120624084830c6114e61c8807109b22d242b384812019084e0dc85390a9a171c10987f50f8b1ed451a831905ba0b4456f454d837214e4109852794720c642f68ae28427153408b82130b8e1fd42b1871b0d1620ac7e987c5180e303430089130a2e0c742938bf28f8b045c38d85631ae51536109831b0b8e06e43c289990c521eca109c667037217042a687f50ff2133418d8317242a1f1410947f98fea153460b8c0f23c2145c2638bf7105e0c7429347f583721e162e08681043a206c6b890fc8a9b0c6c3c2854d13391fbe25d83fa8ea70a143a947c58cca1a2c4158fd3105a20243e080d1225213841b881ef0b06194c55d8ab30ea629823daca35063201f456f47b386360c5c03e8a5c8f4f1e1451c807d0f3b0c645714793929e2fdc26789ea8f0f2bd408183e316211e1618d831700fa29823bdcb2f181231bc6199217142918c610181fb00551386345882d0f821db48fd82988613160c2c3865109c103862e085830612159c2b480e0873715941cd863086eb1704553865b0afe1944325864506e9042616f833502120b223acc7a31f2d1d561da822721f91d0671a8e99024a3c6a397c397112e247a393c51118a10cf633f833d0d991c6e25f84c713cd0a861c282a08e27006404346ed8df2306a372c1c10a0605b484e46a783820d4234fc0f3059d1a6e02687c707bd042e34082cd02161c4a318c65d01fa0be230dc94d108516e627a86b50cad0ae63e0899281e709f415c810f01720a7a070c0f301c103e614280f90621138e331851320210dd601b84a285af12fc26389a884d70eac2dc421398662a6c5dc41bf870a00aa0dcc61b09c617142e481bf189a40e416e8c6f0a32084c1ba863103723022109c4e30b8a17240df9210841f1e541ec41bf89c6083c2e482dd0d0208741f4826b22aa17040df8212841f138c2e482d72072455410746918986131c50146358a42199c7e987c9227a163436340e181c200aa2a6c2dd039a137c0388157021204142a6462d8bfa16da315c4c7097e2792083c289020d138e30d84e28c53137c1fd461b85ba180e0a685eb866a13c608288c689c7138c62385c7188a0b5c58b9155062e2e92271c4f109c612e40788c012072319c2df8bb1065e36743c98c2a8b7f0c6455242d78d020b6413e875505ae08744bf44e389e22c9c27885bf09c5176603880e709b225222dfc2850b561ecc188881118cd16ae0ad81730c0630aa2d4c615013d13c627885c709722c7c0a183e915420c642bbc07d175913c62bb85c709e215dc26185a90b2906fe3408635037e145a2d4c21d0d0240e416e85c1062e2ed428c8817135606fe2fe831d037d165656e83191465164e33185130b2515de19785c722aa15da2c9c8170c4240422bbc28521d60c444998c2684d709f425c826b01720b3a2aec3ab0c3514de1ac897e8a2f1464261881684d709ac58f44f196460c5c5d644e3862e2ec2270c6b70939136e47586ca892702a46654487890e124c20184011ce1124e7ba84071ce5121e73a8f89080a3dda235c11f032a2f02210c09702ee107e04e84198c321b3a1d6cc4f047d0cb628684d5128d005e00b832c873b005c8db4379802e1c9a1b0c017090d00de00b803686b7005c2bb434f802e0de21a6c0171a490c8600b90a6861f005c1b04307802e441217cc01711c10bc600b87b485db005c46042db802e157216ac01715a10ab600b835a840b005c10240dd802e0372155c01719010a8600b87f4852b005c43b428d802e211a139c017222109ae00b84f08493005c8494215802e37720a1c0171739027e00b809e820b005c235402b802e00aa07ec0171f9503e63f182cc81d7005c33e851b1181) (q (ReplayFast.packedGroup 6 0x271a1e2c35f06420f5a003c64920b2073c272862b0442194c32a8617082a0dbc1e28006882b193c1af83d70c5a1164190850f07e210540e08c89019a09ec3d189c5138627048a589be8c5b194c32a83d706de0ff61fe83208c57192482c85dd075216d427283db07ba0e0c313c44f08dd0c0e5558a7f060629c2306c33f071117ce14e823f050208822f7c5ef133d17c6065818106a2033418e89ed140a35d451240e588aa482a061c1c701ca030a16ac2d515fd17be4cd899d238226822ebd24d065e16fe3f182c88b570fcc04f427d843a09f22c9c7a31f3915de11e822b174115a67a381231d6d159e2b3858f0b223e1a2b3cf410b1a3d322a7ceef1dc2101c73442eb8a9e38a42c68e2c81870bac06183508a9f163c5e740239436008c509454d90c20d4213ec27d0d020b2c19a827d0d021a7a061c29f0186053a000c02f005a000228dc4b31f0d078628d8c590a42078228dc51103c1145e87d8c7e8047282c0118a1e873712541cd44898b860c0e2a983028903178c1c8854c88f71994331881688f32b0c56380db1581111625f84c315f910c64d484c9135910861f884fa87d70fac6db441181de037c178440f95fa026c57643eb856e0f4c6df439b8c2e3e6a1c5c5ff06c50de60898d9f0e421fa21a1c0a10685096e2f1825a81b7132406d42918db60a4219ec5df0eb507f601381fc80531aac01442bf8da60cf2061c2bf01850d6e24b835a869f00c4222434d80a62f221a1c039081d0b8e09482e282eb067c0ba430b8bba2af206ec0dd101d0a3e3908af3022107762eb926681db073c7cc40cf80e20762063c4bb0a9e073a05ecd1d07a9007618c831b15c5005600a8629002a0bd400e80ed038e01c4070807d0f4e171c3fc836d10a6217406c82ad0d5e0d4484f81af0dc20cfa00ac0150d0a170400e80ed019e038430686db07361a0c0e58509017a0ab4824886d051e170400e80ed019e183400a80e10db60e6c05e8509039621b40638431107a1dec0ee85830aa2194c2b483430f0a07d440a8473206622fc4158635162107760e5850903b9033e063801d01da1e9a063c0150d0a170400e80ed018e038430686db07361a0c0e58509017a0ab4824886d019e0a3e0b9834d03f60a3c185434d8db620f42c186510ace231c92286108617196c0fd82030af60de2067c5c1003a03b4063860d002a038436d839b0d0a1a0c05e850903964124436883d019e12241a18653061648e42c14343844207741a7806f047e0d0493641dd84060d0a067c01d01da031c284860d0396170400a80bd20921b6c1cd85c70e36199c0fa881502ee02741a684590d1620cc37a86270c02284c37b8102817b1b6c41e80190179031e2e38015003a03b43fc4015803a03b406780c7002a1e9a063c85306da03b405e80f5113502f604381cb0a1217bc5454015819e007442980ed0b821a141f5926720da07ec00a802b075213941c583db07aa19f48848826802b1adc00e836d002a031c05e92ec802b009c00e836d03fa01f42b2865b03ba032400a867d102a1464208831b062e164c52b44118f62040a064c6b70d52195c3b080c887d7007407680cf03ba0dc403e81f501c21ba4334903d201107d60fa8a2d04230c6456b41f586361d0a0eec685039d033e00e88530aca03b432d80e10b820e44306850d16c2120493387a700fa1aa425d81ef03f61ba407e80170cd2032c06f868b051e20b432b876d002a19f490c88150206180428b401d83ba18a4067801d03ba0844431842105fe250200ec1dd0c520774067801d0cce0bfc21883eb03ea0384420863b13810fae4288b26819f08442e385c9019e23b418d8aa0819f077431480ce87cb041485640cf8b9207742e083e505fe18ac10881cb0a12146c333817f0d1620ac7e987c907d60b9c06784110d8e192432985fd11150fae0b991152092009405e92ba87cb1724108859485ff134c1fd4211803a07760ee821101c201f43c2421183ba03842e4807d168e0c6452441dd81c2077410887a705df01c407282ef07ca07fc14bc1d90a1e2172108c21103ba0a5c40887a6852f21cc40881dd83ba21dc14b85c505fe01f45dc42ff8b8a0c64556429790ee16fc03e8bb0842315dc2e385c906322a820fac1f50d1507762f988770cd221bc34581dd03eb20b440483eb01c619a4345882b0ee220b4404876d0fe616241088271062e1cfc4e88bbd0dae15545ca88bf08f611dc5cf8297243207d423c4211820626d457182470c0a2cf418e82ff0cfa1b5481891da84133ff44b7815f1bfd07762f988770b1219a42e08c5f188e28342e58b271fd61ffc1388317105a20ac8438bb110121dc407f85ab1ff20acc18e820904ce0844868831103ba18b42f848778be621ce2e4887180fa16522f9c68510420ba4272807d10e217242f9899d06322742438c2e90be62062437c6910b920a2a370c67d24163ea430a82d48517130c145455f8c021af20ecc2f5038e076223cc77101fe3fe415981d104ce08443a886e10abe11e4377401d8db6488400e485d838e021c551481187ca17044b982ef10220ea41118ba08be7038440885f3004e044231dc43101c2467c56744218dee23b21f5c9791a0a258200ec50905d2072c0a68811004e00742fd80871aa641cc0c5439b8c7614240e5883d0032080c1ca83eb0b0619141cd84db0666) (ReplayFast.packedGroup 6 0xc24003810307ba00543348687039600a436d882d0fae1f0428483f30912032c249848504223ff45744493a54a2d5c199816f05ea08ec02692670b06191426d44898a12072c08183f307e212141f3821185260842242c31915b1076628481d887e728b45158293145d0fc60e5850903121b6c199816b013e0f1446343dd8052072c3728105161d00a618481cb002a19a4343882d0fae1f04284800700520fc41ee831b039614241f292d7152629dc1498a8487cb2a3453f92150c52266a1eec10307ca0f7496b829315f10fc61f9831b16222bd45818293020500a60148015000e0fc43fa842188420c5c18d88150bce297a210c10325ae205220cc293082b0c5c52b43f98c6e27bc3d9867d09410fce5598a7315020a4c54743f180fa072c284817321323ef21f6c31714bd0f9e515831915a90f9658192d7160d0a4e97582931ff90f7658892d7162900a60e5865b09de192c2c290cb0051082e1058a308613178c1c884d306110f6e2668a1e87af0c0c52243c5889e1b3a135c61504d50e0e21583ef013d0c3e33a830e86df0c64555433f899e2752194c6f523ed0c4e26689ca8623199c4ee89eb01362832187c83b18fd0c0e26184c713290bbe36a82ee853f1bcc14f42ef813a0ce420c42e989ae40d216cc36107e21842155c3910bc60c22151cc031b02312214fc41f02250a6e27f83c912b50a5619483da851f16fc188428185061e8a076c4e501d909fe1e6849c84fb18cc189920684f7154c2ce425b96f2171c5bb42518cd2026a11bc9fb0311006e00d80cc844b0d8427b41f983f247848f1420d8062124a100d10907b107fe34388350e6604ba0fccc1723a2304a0c1c20d044905b64a08c14819b088411f408d9442285c4818a0e8047170c51040078046023401182e9000e030e0a6833909e102f62e18aae800f008c36a800700e2030a003c2e9000e07e40ff880b05d208dc324829f00461b54003820120ba1a8432f878d09ca02f4066833905450336011905d046e0ba43c684e5039e0a3c324829f0cfa1b5400382010d42197c2fd86b9030608cc11a80cd1f3200540b6423785d2001c0fc81ff1016008c1748fa90672001c0fc825104fe4174350865f004e1e3427282ed074e1cec11b8383061e432c14d83470bd105b650289ed141e285c4ef8531144102f61a88233046a02f2011c02305b205b2113c4951f3d05b61778022828744ac617405184b60782011c2e90046197c02884b9053e2844113405185d2008c36d8051029a072c19a83e480a309ec10081f905d2008c32f814d0a12014411a823302da050c15583030a3905b615b816c8347068c782427b80460ba432f8bd5163e1c64113c64f02db1b6c0a681cb0a1213bc19f81af0316427c212854a80470ba4011829f0c92416400384b903fe0a54508828f044e439c3c684e5039e05b2113c2e9004612e4147829f0c92416400381ff052a08043c684e5039e089c13d83a702db08cc04f81db02da1d6213dc4e5044609ea113c6530c920ea42ee85b501e21a4c227822707b909ee11a823307b6076c1c281cf04f62ffc7cc40f18ca619246a6402381e2008c5e684e5039e0a0407082e904fa2f341cd4281800e008c0788bcd09ca073c14042a3870609cc11b83a7013d0a0617482351f3108de1ea823707ad008e03e8022828705ac1404023800e050c4108223046a08cc10082e90cbe0a3c01188b5039e1c5c7cc80bd019a1d640b6833f04f6270c4e085c9137905b6242850302da108437240bd8382060c6518303013d008e0038143104208d417484e520fe191c0118503122e183404f817907e613ea011c2e9000e08d441084e520fe190c1008ddb0db20a3c0a182330196197c15183c505d2001c41084e504024a2411981ef013a070430e8389063a06bc05e825b01f6008c1b783650a7d0dbe174823520fe191432186470db20f9c28783832282062c20e836e87cf0fe429f42a385d2001c11a882109ca41fc32186d9051e050c11982010cbe0a8c1e2c33f013e365c181c3a7053b0a742fd42a385d207041418592853b0e0c13983d8850738e478f811f1da10a06198919084b7096c10685c30a321f12106c20d0a2230da12dc2250b861bb2112c20d18a102f60f080fb144627ac6ba8a0281070f9c28886c0800f197c17482a3053a193c324865305022c7c00386eb20b2096c141865501961c6411e822b049e0c0c41083c51f520bb45a084e5039e3e6404183f30c21020e00a83a7086a025c05e836f07060f1c8658bd307da089460a8b8b18ca2f0c61f8c6d18e619cc0414225882a0f8c5488225185910566088c6b091231821f6cf551ece3c1c73e8fab1dd63eec130819b014a23e205ec35f07da02f21e2c82105d20a74003865f0546193c324865305021bac181823d20b213940e78f99002a0e6a05ec79501790c0e1d48576800f0ba414e864920b22c7c32a82a30e322084407862b0be6170414784e5039e001c3ca83b307720e9c176809f03820334181850f085210ac35785f102fa0d4427d831d0f4620fc2f7831913a50c0e0e080cd0dca1d62003c82105d20a743249059039e139458f828f05461c64140880f0c5617cc2e0825b0ca61954065865f000e3ea419c81b7019a0f141b7837107060c0c50e8a0f13be27b423990788607199c3438819105a34645b883030632))))) (q (q (q (ReplayFast.packedGroup 6 0x71c074815700fa0d2c0b441a387de1c0436741a188aa1b3a0b4c6d50d0a3ea433e809f04a60a7c27282df086a0f147b78ecd1ebe3e647c781a100ee08b411e82351e8e38d41a78f3282af0d1c04240cf819e068c75240cf8336067c76740858626021419983390daa03a400e850f07fe15bc1a0809f067e0b540ab8427083a033c0c48bdb02d201c42a64169822e12ec0a3868d105a20cc3d386f5232647e40b48f1f1c723b442358f7c82d31fcc129822d077a17740b485550aa60dbc5db41698aea15cc01f829500ae1bf43c481691062213403241699e2e05a478942959c4e204c71840cf82fa033a0abc3330672143c8b5818b01b205dc14a83ef0c22330c323920b00e211540ab83c90e890b5619f8339013e0d04287868506220d8c213838b2092009416a84e505be3e647bc8f031e363ccc11e819310fe00fc0328e3487171a140be84e505be3a647cc8f791e363b3401e823d106238d21b1c3330672143c8b5818b0176013414a8176867f0ce404f843506820ccc36a86a10a1e1ae46de8d4104a608b411e82351b1a35dc6468d6300ee0984018880519f60c4408b8065033236e2188cb41046d0916404831b020626944da824513610a561f7842b0c22191c39d4085862603a400e86d506a2143c342823b05ea08e403e8295010a0c442138b4309ca0f7a188c3110d990a5636a835104720bd411d850f22d6062c90e80bb009a0cfc04e84e5095e0a5219fc6d5013e05dc1e283ef08550ca6147881525ae1e9a189c0e9049a0d8a188c6431a510b564468a7484d710c426684cf15f909363ab831b0889079605c904883b31b6c46380eb08d20b52074d2230039036e19f83131725007606d801d09760fec342831b03b203a41eb41d989760fec3ab40e38bfa093206dc01d09760fec0f284bb07f6036c18c807d07f1007600e81d9063615bc071826b06360c5c03e8a5284d70c441358a668623072c18b8a5316ae0bd437b898e81c715bc00e81d901c609ae2fd81fc81c71a34416927d06360c5c0718a5483b300740ec81fd0ade17ea0ecc68d10661bd413580db08f2076418c8669081e47dc03e8ad484d700741358ae914560c6456a83f1019615aa135c1cb003a1a34416927d145a2c0c561831915ae2d5c17a823b232609ac1f889a901fe11640b789fb02fa01342a741e58bb2484a030c32910650076030801d019301f440a401d80c201f400e409b86360c5c4c6401da23e20cc37a820b003a0c6c18b8a5323ee298200ed11f10563f4c37483e7019220cc37a91f700390186030826b02d613c2030c1cb0a121b6c1c588c71b220fec22c84bb232621d425d856f00c218bc04d81e506210e2e37284f0811309ac1c5817680c3022403043f995b6132456b43f38dfe01aa181c30307db0c6c909425b81c2096a1f2c989136a2c6408143db843a01c4493435b839a0bd436d807109be153219ec60515c501864dc8b0700c22be2044c31b01110c262c5810285bf102c18d82d6841727bc10542258a060892079c1b101e507f635081fc83db15b40f64297867a1a5a144c2f5052d042e144810a80bb014c02e42c181be0d6a156c0070a4d0aae1e6875481e703cc37942598d4616e2128d2431a85093603e86e90efe1e9a109c4e51b6907660ec8af481b728c451580db145907961238b908137447c41587c90cc612ec04d831116ba07945f541d9963a036c5814159899e116c27140c98d8a28a2044c9a114a229dc54284cd04a1016e32d86a308fe2cfc0448212805300a402d856503ba0bf43ba868102b201f412981ed070e196c14680c90491056643681dc80b705641c88029000e005418482ab0bc612ec2c385830d5e016c0ec41f98ca2104448a41598bc605640148007002a1a14156832f066e0cd4129861709e207641268793099607e47b482591e710ab601483db00520b740a6800702b200540ec847b049a1e4c0fc85f482b300a400380150c520b7c2d281c700e20d8c25d82c102b213b435782ac87b719fc36a84da83f307e430385ff07b50b061a383410bc601c430482c1047d0f762868fe687171c4c866436380fa10843d3428f87e6040a0ecc07d03b109ae0e585092139076640a8fe303b1079e142832f1b2a079c147421b83520b220f6c28703d9084641986f503b301f413587a680b7191419b84da805300a400381d90612016a0fec6d506d1016e014805b000e076603e86e880b700a4003805b0dd2072c36d849307e1016e0148007002a18bc02d831b02064b5c569405b94964b5c5284029805201f40ec8669000e005434488330dea016c3d38317063627bc13583ed14ae294c2c48de107f2205202dc07d000e005410583e70f3a09ac10883630eea20542fe805a83b300a403e8669000e00540ec81dd0f4e1a2441986f504d5076600a80070cd200a403e86e503fa178c12487a70d1220cc37a821b03b209ae1358317063627bc8fb8a5284d7040c10583e707161ed210dc07d102a084418b831b13de297c97486368423040c10592e907cd076610d826b013d00a63f78309000e00543348687105a00a41ee81cb04220f9436d87d70f8207640658493062e0c6c52b8ffd14a907660e5850915160624392815b03b20fc418d841908ee3f64533898f01a23ff220cca69083229e21f2c2110cd20f7418d830907c90fce18d83ec8423) (ReplayFast.packedGroup 6 0x403340f980b201e421f90c881ef170c1bf40f180fa094a077c0e1003902de041801d016d03b6239866b0a3212f435e81a30bb6210c42288490f821f343ef8d81096a14d401e815d07421ca2074c4bd0a3211cc1bd40e38db6196c04240df802a1a22067c4370802200a05bc82f028502364dd8c05011a02dc0938e0e811b30143718e06810b17e47ee406f889e1872032c2dd002e01bc2eb85e3010a1b6c03280e1011a08cc05ec3990051023616e8f4b0cb60a9411f8e391bb63d8c3ae90870dfa198473d91632401019616e813709020192042d039010a0b742d985e301da038427281cf026e0e6a042c5e305ba175c2b782a509160e4412980bd01c202147a58f7d1ec61d743a890870ed61bf41198e39006619841c08e7b07fe4802037c0170b660b742f180cf00de0b7416a85b3065240e4272808c819f178c05e8223010902f62d982dd0625023616e821d0b660e6a042c029072e2462037c0e10c0603b2032c2dd05aa16cc16e81cf09ca40e41cd4017800617ac16e814d00070b745e6801709ca073c001822b047a175c7cc80e103d1005e81c800300de0b7403283e9043a0a340b4850d002d019632e8003179a0b7428680170456175c147806505920cd464480df01de027c32e8c89068e0a8404b877904e6062c1df8617083a115a032c2330196018c07b87e302660084122818b013a1c9430e838d0ef212ec1df806501061e8c028856303fd01967a48f351f3e3e0c4098f7a80570f4c13f40178cba01bc00b8219051e0aba00bc0fd002e0f2c24f4003a0720b740018681043a1774074823f040e00644bf80f10aba16da001cbcd05ba0a940158085039e139471a8065011a0cd41a380211e36000c766408d85920c0c3f1813301721ac48244065839e139471a85d71d3200bc04683471e361d041a78064811b3d1c15282c91ede1f8c781832710523d7c78d824f03522dfa042c2dd0056175c32e828f017a021419a83490042037c286836901c607bc11a80ef068e0cd418e8bcd05ba05dc150808d019e0e3414040e380560b7432e828f0bae02f40428349066a0da428680df004208fc07180ef841e17ea071c34906d2143404f834702ee0a840c5877904e610741de8156810b032c16e85d7179a0b2407b87e302660084122809d0c3a03bc286829503161abc043838d0ef212ec07c808508b20edc071822703c201448c940f9897617041de80e301061e8c0c1870503c2158c1538317232617d429786071755038e71b8f1d1e923e7c7c180a70f5502f616e850d02a20dbc1a381c1023900ae5e682dd045a088c07c80cb0056073c2728f991e66038415180bd03e60802015c02b05ba079a015c65d01f2088c11682191fca03bc06f850d0056038c19a82bd058632241b3829c81c703bc06f802b179a0b74071809d0322070430e817105b21b920b8c22701c23dcc78f8e391ec63cdc7ce8fa104c6029c03b8cda81c703bc071849b01be00ac16e809f00420e9c54f82c106420f6207cc223045a2f3416e82a501f2073c2728db51f323ccc74c80e102de1d040ed834703821f8c163810f1ede3c0c06282b5249a45f47af416f92aa267a07cc21905ba05c4926832f01f2191c0b78915053e06fa0b8c2dd02e20d1c0a841719fca088c1168bcd05ba05440e0809f02e210d40d241518a1a06240c782db02a2128a0b8c26f02e206820d2c1e901c23dcc71c8f9d1ec63cdc74e81a50f46078403b82630076334c094919284230844344428f8c8e0a3a140c0e105020cfa046c08301f60232113c6170106089a1b7c625093d0d8e0128019040d0476164823f023a043a1a7c19503263b343f18f02867f38dc7bd8f1d01f62f0219ec5d30d310ca625d83fb039d0a8e6248c5d18d20a8c6328d890f7d000e00190a286171e5446a41378bc6196c09b42d5979a0b5209bc681061608742b2881b026e14da189c1e703d10c4628c85331af647aa10dc6d904360d420b4c68102d10c0e164813306a10b7e6f5912e85b73f6c53e429ba1f612da10dc21b05350b5616881e8817b02f455c42af893e0f2c25142a18a1a19741a382a114fa025c05d829f25bd0a861a3909f19110a7e077839312290a6e37891ca841f0e3423f820f04320b2419a827309ee05f41c14295866a1a9a147c6510caa14da122c7e304dd083e27f847f1246037c16c802a84032cec2e18b3083d307a451d831915c907a618d85a083b301c40038681043a0f6c2ee81d90212027c1d581e9055e013c10041d9843a04242d489508347186c35e41a192b613fc14d8393070a0f2c373802a8097012c1034169a4b202e44bf41578c2e115a074c025050e08644bf40e385420b6a042c20f085100760038015010a007418a801d08660ca400e81d9010a007436a80e301d23ea432381c1071a027c1e281a3085606048ad40e9868e038e36a80e902ae19f407186ca82af021400e86d5086603a420f86d506a207f404f823b04720f140d08157084e0f62074c01d010a07f4219833901d20c0c0b4867d003a021421981fd067203a418181690672027c30a920a82d3021400e868d03fa10cc19c80e9063a05a4147880110561dc441688550636091419e8ace82d320ac3b887fb13622b2c3028ade82af143c8b5818b01be29f40bb83ef0c2103a628780e707ba06242138a7d22b5021618980850382)) (q (ReplayFast.packedGroup 6 0x283a011c5c5004500de0068d771af202a401989ff0dfe1c1c3b5879904ba0df41c08f4106a60d5c1de8f431e961e540b885711e9a3ca42d385ad006d042e24d8f3f00263d14245800d030a3d041aa81b103a6389c019810b13fd074e00684d709b2277c24c8497005600547a541b189363cfc20381959bc639ba0c2c4d709b2126c79f83bd1e96061420384011cde3d0c5ec817d04dd0616006801513bd042e89086fe8027039c08581851e86065459f8f471e7e004c0068111103e06c4737840513b2130c4ef41b18026378a0cac185002613641e784d71e963d0c006801513be28741f188d513f1061600983fc822300343d18f4882170ebc7a0849b0091004e07383ff00263c2c085838d1aee35e42de80bf051e0444094ceb71e8e12a47a4410b89160f4424d8e271e7e029c019800d076e019c7a086ff0ed60972009c1331d6e004c01dc3b71215004e233800d0ef21df43238f4905da1e8a006c00d1e16042c71380130ad23d1c09481331d21004e0068f0b00263d142a0803b1cde042c713802d01420f0c79f83cf076e19847a58f410dfa1bfc1aa90830e16368403f8f4d07fe189a085c0131e8a0f440854161877605362538f408217004c7a283bb01e73d04024c2631e8d00ee0098f45007610940068f0b030a35dc6bc8ca28077003478581811d221c9471381291e8e004c7a283cf004f480411f40138026003478581171aee35e40c081851d2200ec713811b02523adc7a381a9004e01240798113051e086c25184e481e706a408b811301e60192034c19f1e9101266bb8d790092328a013c013001a3c2c0c08e910076389c0948f47030a35dc6bc85430d72009c79f804980922092013c013001a3c2c0bd8eff03023a4401d8e271e92067c294811b1d6e06a40178027016201d47a08355015210e4034906f101a0d343838401198e1e6404f8f4308ca114c3058f4c8077004c020800d1e160604748817b1dfe02c40c280271e8201646bb8d7919460d1c11980871e7a3ca480e84270076094c79f82fb1e75009e009800d1e16045c01383bf078206047a383b5094a072c39581ce804f004c0068f0b004e060474840558dbe33ba013ce2700aa3cfc054800d1e16045c08d81291d6e3d1c00787e3004e3bfc1de8f4b02161e546678f491e863d3427484011aba05840b8410b822e00347858e2702363adc0d481291e8e044c00783ab042a042a02ac013001a3c2c0c08e91025209fa009c1951d6e004c79f80551e8e15a471383b509563d0202ac00d1e160d1c0a6800d1e16065475b80131e7e0f2c713811b1d220d1c79e80551cde02940bc8eff016a3d2421d8cb501e23cea0cac117001a3c2c0d48d7902cf044c003806482c7114c38a40578172013201fc0a517c201fa009ce6f0026389c02b803f0dfd03d60078eb6802739bc00983d307823d1c68a8f40802739bc2038039014a3d2c1198f290ae2004c7a6862102e21eec862878f0fc22fd41c085d11e8213341df8f4680273d2c08b8e6f04663ca42b88007080e00e422c8d771af203d43a6878f22f60e040098355091607dc7a080d1077e3a442d3869a81eb1c34520403f8e162902006c00d1c4e059c75b81211e8e0f2c1e88f3f1e8a03d47378407007d03d60b38eb702323a440068e270086069401fc1671d6e045c08c8e91001a389c02181211e8e0f2c79f83d11e8a0efc7a08355000e02ac07a8eff016a01d41e98f4b0872065402a82331e5200fc8bd878b210606cc3d086dd17ea09540ea81d703a619c4258882302c60c0413641a587fe021a07ac0bb01ea05f42458e6f02d3101c2cb4167822e1f8c0068e27022e059c74881271e8e043e0878019077e3d0402c83d11e8a10e405580c5004e009477f8e91016206d40b48f3d0de60b141e583d3122a062435885090d3213920b4c31d196a3cec102824e82cf02e408b810f800e35e40328110801b06d408b8063024a04ac2d78e911e8e02e47a48167034a044408787e302d2027477f835d0f2a3cfc7a183b709d200347a241a582ce018c0da812b1e8e049474885af022e0a1414380070362027477f8f490172029c0da804d1e7e00cc08887dd0596245c33d82af243a3f5c2728e6f1f7a092c0d283f51e850abe0da84990316122c7a08033014e0abc37f8068855f1dac12e83ff1bc50a1e03181b5024a3a442d780b9022e043a142c063036a16bc08b87e2833b001c07a416780c606d40928e910b5e029c0298117055e1c840d68eff03623cf47a48199054a0a14143824f1e761b7c182807506560c1403a8167033a1cf42ab42af8ca619242d781171aee35e400f42a7880e3f2452042a3877e3d02150c45f1dfd0a7e6b08e26853b172c07785ce82e310f40b8429587ee3d32140ccc5191d09fe1d88f4684e70ecc7a5414182823ada131c4a71e91091609c8020841f06647a4420799ca338c35c42018db2177c41e41ff955e0c6c0038b3083cf131416f41e19f3e146c76941c18a32207435e41bf800e040a0d2c357080a104c6ec807e809b126c0264149935e26e40a489b4834326bc4d885c31369060e26084bd135900261008b28800b111c2cc800921c2004c0028a83074905de053868e82e31884231415d860e152a0abc65b0d421b548b141518daa072c91c41438cf20cf209bc01525ad047628286d3167e151443588d48003) (q (ReplayFast.packedGroup 6 0x3d3430581a50b3d01fe0098e91015a02bc07a4041806a3cfc00883bf07a63d047a58355087201040d883a50ace058c073404180f639bc02081a480f7004c00880351d2201ec00083d11c4e3cfc01e800d01720ffc06e407b8022015c75b8f4909663d04228839c806b043473780350001015e060800e806b0f0c008c01101e600d41da8f3e806b03cc02b8eff1e92067c0098e9101623d1c0068b9b0e3e06cc0b284e717ad009e0a68f4680233d2401a8e6f1e8e0f840088f45004e053202bcf491e8e12a475b81ad07c2015c04f40119c4e02a4008403587c201ec01a8f4880f703cc1dd8000806b389c0508010804f105c1dc83bb004d00467a38f4300263a44713802f001a00d47a2852b0876019c383879908c20ffc00840579e8611440a640399c4e3d1c7a280131d220034017806709523adc01f87070f3214ac21d814d007209ca01fc0131d2206a40d682a11e1500d6713803500223d1a01ac0131d2200bc00683ff082e02e47374011894e48fc7a040018022004c748800101623bfc0578eb700e21f8a008ce2700263a4400080af1d6e02c477f81ad015a3d140528035001a027c03386ff0e16372c7a184511e823d2404784a71e16003c7a3400180263a4401a800d0002389c02b8c8e800300441da8f45000200fc008835f00f60ffc1e6807f1e960354310829481ab3d147a08439014a004c7488035001a11943dd87b90e461c2c5d1407f82163d1a03dcf451e8210e40008f47014a004c748803500fe1c443cc80598216118201fc0011e8a02940098e91006a00347a1840300fe1c3439180d700263a4401a8f451e8e3d0c20180a500fe1c443cc8437097a1182000c03f1c4e3d1405280131d2200d403d800d0002015e02b87fc807f0f2c008cf451e7e29043868723001a326471380131d2200d407b8f470022123408880d505462904386878f218a1c24203807300b200fc1aa825506fe1b7433881f10b8609d46bf411180263a4405780b11d6e260477f401194821c3439180a5006a05a400880d681ef29043868723014a123c5cd801102d100fe21c8407007d023e297808e81bb004c7488eff1c4e02840068f3f19320b8c7a28f470896033e2a0846e80af1bfc835831b01a9011602283d11c4d011605380450e061d24225846f001a14a410781ba808b004c2e68e90808712cc01d87e31d6d00ee25384b302823d1a01cc4650c42187c7a6403793fe456406740338066002a009c0130a5200340218e6f008a06040be8f0b1dfe064c02b8f3f01ba3d1405581bb0e8e43bc4ff8e2700723d1c1df803b1e823adc21c803681bb004c23680430329015e0218e6f0846015a051c3c71c4d015e0218e6f03023c2c0be8eff0326004c294800d1e8a02ac0dd874721de0a7c0218e6f0302004c1e585468087004c29480431c4e015c785808f8142003464787031e921d243d2406387863d1a02bc1cb0025010e0218f3f07963d1c02b8f0b076a3d04099806280af015c00980431e7e0f2c0da854680af010c1e38f3e8087004c02180a501463d1478581c30209010e009852900723d1c02b8eb700860f441df8f451e8210e415340438a5200347138c991e8a150478580432291015e01c8f47002614a40068f490076389c64c8f450a823c2c0cc828080871d1c8778c8e8077134c02140398fde004a015c0e71e81004e015800d011e0ffc01d84171cde015c79f80390172389c1dd8f4107a23d1c009804300c502e664780a11925023e01583fd0077015c79f80130076010c71380331e8600340478e6f191e02842028c92811f00ec0478f47017204e400980071fad023e06e808f1cdd0376009803b0086015c7138f3f1e8600341a1408f80ae3cfc009803b0086389c0c08f0b011e3d2201dceb7025200ec015406389563ada02bc02b075e3d041e1804880573d240158f471e8a004c02b8eb70086389c06e80631e15037602b81331d6d018e0cc806c80af00ac2548f46808702e40218135033900ae7a2802b028a051c09c8f0b1c4e3adc02b8f4107623cfc7a4800d13fe1c0c3a480ab0a5e452202bc02b0272039a016ce27001a20e2015cf45002600b40158e27077e3d0400387c70172039a01bc0ab001a4524153874b1cde1e640d284608057003401b8f3f00c63c2c64c8e6f02fa3bfc0c9802a806f3c2c01b8eb7000e015a01bc3cb1c4e02ac00687bc805b3d1401b8f3f07960ec41e48f451c4e02a47a0800d030239bc0168c8f0dfe1c2c03f8dcb07fe3d0c1af90cf01ba015c073c8db1d6d00de01b8e27077e0f4c7a08f4b06aa10e40c08e6f0072101c520803f03621c3412a878f01ed00de0068181193239ba015c00d1782389a009c02b1e8e004c7a2803701ce3cfc59f8185001a0f0471389ff0e0e1e6408580cf1e861e545ec85a307fe3d3421e880281cf00dc0158f470766061201bc0e71e9600ac7a380131e8a003401b816f0722074c088810b13fa28142e486908223207c39b830b0221074e01580f2830b098c7a0416f9e8e3d140068f3f167e0f545ec8f4308022764085c52b1e9100de7a5802b1e8e004c0068779071a1cbc3238f3f07be1a7400381850ae20a2c0b7402b80263d14245800d0936125c24c8f3f09b2135c08583ff006e389c1df802b1e823d2c1ba81b1004609520d8c3550f2e1dac8bd818584663ca2011c0231322) (ReplayFast.packedGroup 6 0x3844a540578c02070202ac0070675014e28b90b2809301f40f440438086134c03e404389ae010a022c0070d420192016c5e30059010e00381e8807f0dac63f403d933e0c6c00380188077006418d898c8033004c00c89ae802700ec00940198026055c0098019135e00ee022814b136d00664da8019136e00ec3b18012807700642f089b68033005400c803b002600f43349039134500f6009868910661bd4040403b820620044d84019803209ac4d389ad002a01843464013802626d401e89b7008a26bc01d8018807b4774009c9b9007e269c00989af008a26dc30980488027004c25d83fb097626a44d688b521b9004e0098613007a26e2009c9b7002a26e44db8663007e269c4da868710661bd400980610c46017c4d6403f936a0ffc01f89b90a0e00f201fc9b7008a00fc4d7403d80a626bc4da803d0086177c1ff803f136d00f64da80431352060c35d87f7135a00f4029c04500a626da01ec3ff08e619b442f885b135e0db43af89b10aa2181c5a88103034603b42ed8843253a04043e0882306ae360413c803d1151010e4d48183135a269c22d80430381014e2b789a9135a1aec4da87f70cda060c23991a9179a26c40d089a30aa6181c5a885db1086211441187ed055209ea024c9b5135a116c2b786bb13520ddc0a491a9136101164da8989003a00540818685008a26e404c8950808b0f944db4019802a120433389a7135a484c03086868027269c00991f71359004e2fe8043137212044d389a905ae004c4d8876706660062021c6010205010696b8102807f269c01dc03b06da26c4332803f0d0e20cc37a838f0bf2040c287827c807f484c24082d68077171c2e489b106da26ba01cc039088211247d740399f5a110c7dc400d854a38e473d8f63001a000201ac56708f900ce1a28d2a805b06e41cb81f880571e7408187a70a120054016802b0cb61a9436d80850f0e00cc59e866315ea009c5818b1103961a2441687c10fae1fbc1494033804e2c0c0168b1108ea41043ec84bf23e500b63ce802d163a13f4019802b005205cc0f1818d044900ce015922b0f3900be81c801c805b14a43d340278f4e009c3148846804f00b4588802f004e00cc351805b09aa0192019c033167a40cc4168809005a2c4459788d507c249240814033a072009e013802d162200cc59e84d3023900ce0168b11004e00bc014847f0a0a1974019851d0afa3fda019c02d162200bc5678ae3048e2dac4da402f964e00740168b110db61a8c1968016805b00b459e9033105a1f5c0138af510b2040a016c1cb03fa11dc0138af502060054346882d0fae3f640ad909e80572c9c156801c804f0c543d3401993120c644d24013a406171c41688330f82202437a8309201100264768008802329ec0038242801f13940e78df8801b2e14330400b8cca005410840019e92003c79f8011075e3d140008f43001a100c737800b1e1605ec77f80191c4e02a401384e90071003600680191c4e004c748802f0022003c79f83af1e8a02a403387070f3200047a18437004e01647a3400f80263a4400c8e27005e00341f980131d22009c7a3848f001a006471380011e860d5c017800b1e161dac835837d080a39bc0bd800f1735009e0098e910032389c017801100163c2c0008f4300f200341db83bd07623d147a58f3f015227fc01b840106ae388c37e87070ae21e243cc8f291aba05c47a68bdf08aa08547a48f3d0a2a015200cc011076a009c7a380191e8a00440008f4300263a440068f3f007a0d5c200848f06fa1e443c083c11e96005408584d0804f0efc0084019877600467a0804900163c2c01581a91af204fc0b3400b9e9200447a2852f015600047a1844100263a4400680191e82002c79f803d06ae100401b84611c4e1eec1df878f05a63d1a005c0191e8200447a48f450a5e06640098e9107620ed47a3800b1c4d00667a480271e7e006401a402780023d0c7a480111e8a14bc00680370076389a00cc0111e923d1429780ab033200341e5802d0e8e06ea008cf49033200047a180131d22003400c8f3f007a009c00883d1076e389c7a080a700ce43bc07c40119e8e00047a1807900323cfc7a484410332009c00881611c4d009e7a48033004e389a01dcf490026129c02184b3007601047a3402787760f440134035894e3d1a019c08b00323cfc0008f431e92110400680351e82330425384b31e8e3adc1e780331e960c1c2b34035876e11347a384a91d6e027c019c0011e8606b4248803e8033018c7a4819900263a4429680a3001700bc00590f1085d004602980a7211a00ca007c0b11dfd000600c8e6f001e3c2c0098e91000200d479f803d0022003402283ff07a202e471340198032105c7a2800f00ae3c2a00cc00f1e1600647a28057815600347a481990a5e06ec01a8f3f002200343a390ef13fe389c151800d006a3cfc3a390ef13fe389c7a4800f1e1600440098043007612cc020c10f1d6d00660078f0b008a0042007c01100f639bc007844b082e033a007c0351e7e00440068f450082389c02980a913fe1bf40d9807f001e3d0422883650e2a3adc04f839d032206ac7a48eff1be63cf421d870f063e0242007c00d006a3cfc0208e2713fe1c1c3cc86fd210643bc054805300f639bc008825511b63adc00780570352006477f807500d210e4864809f08a6)))) (q (q (ReplayFast.packedGroup 6 0x1660608339066e016403a8029040602140238079038e0bd49008233015e1adc05082f101b202340a740a1846a08cc0fd82030cb61a842bf82490ec20a2202cc04700ea00a404281fb0406030419b80a103de0162050c65b000e1a840fe850d01fa15f42bd84a30ec21dba02cc015000e02e4346882d10661bd402c80a1005501663b6805904e21ba2060c0471f5102e6135831701b5021667e8047818601d40608029017219f403c8509010a011c1778087015d030e0e580b8818301d48b480b98cfa001c3fc807502ae002a03ac075207200740038870815f062c863818e80eb40e400e800700ea01a42ca4075a072007400380750666165203ac1cb0a121b5403a40a5803a165203cc25100f240e400e807b800e165203cc0790052080c0fd836100f61adc37289310b5613d203dc65b00f501e632d86d50d4201e2051cbe90c022faa050c05f09420f9a006c2dd00190106020802a80bb038400f868c807f00fc02e4099807e0992048c03f0f41020601f8806801b159432d86810baa0204006857f0d5208741ac90fd075218c2006c5d50aca491c340808105560adc1c3800d072a0a346d280e10baa159432d83b10e6e02643184081801a03842ea85650cb61a0404081dd0eea0bf41c386a905f202441d883b50132092410f81ed04a60bcc7f9400d8baa159492385d51b7e1a042b2865b103616c41ac83a906da02841da823f24022f7c00640a18baa18c49334099818a1d840ed8155007902462b285d5248d023e5a1853c811b071c20d408182861abc3f8402f805e0202042c33302a102060038fbe805f01fc017814b00fe0204042928306661b5405e850b2471021618d8414810301fc00382e720720074941402f8296001c5898081005e2c2a040d039000e2c4c0ab8015000e2b14334868910661bd405e8aeb046247dc061805e80ff49dc0038b1480f3140428f40779f3a16447c1407582ba1b3a039c011178e116c5f54069866205ac80e406188b6015a01fc03f00c2037c01f86690cc601a4039800720722392039c007116101a601f86650ed2198c334831700d2240422e88e880d30c5c01f86650ed2455401f866320722482030c061000e228446c406180c200fc00e882d101201e403b80691a9e37b469787690bfa01cc449896706321b5433e91a1121d01ce40480771bda1da41b6803f005207bc00388091a5e17f403b8ded0ed201e46a78073115a220436a867d062e1b2c199888480e71d94039807704bd01a603a889c80c320b440480611a0a01a403ac31b037d01a6416880900c2341444e4061800e20b4030806902060c6c44e4069901200fc03b855b1a5e15243b44061901225740308d2f1252259a030c03f00f201dc67c8060807f00fc3098085010100fe034808b00fe001c45a925f011a01d401f84d710d100fe03a808f062e22d403c84d7120a498401f88ee811f22d426b88bc80eb103445a84bb00ea01e403b8cd123b21f6c1b887d3011e006404888b90a1e34d408186a11a0a239446585f723da1da2048c8b5097601e403a929b119616cc01f88b0811f01e403a8cd10fb21f0c1b9831700fa2192046c8c3062e01f4484408b800e017a034c07f0db21964034407f800e237c03e807e810b0c6c4534081800e237a03fc317123901a6003806880f71b5413b4069881a09da031c0071029016618b829903ea034401d405399aa335c35c4045842a1b32011c0070055007e3f7801f000e093200fc5d90fde1a141eb800707d9005e00380628007032c01180070012034402c801f002a000c00b850d0312056c0228c5703ce30fc88a8578808b14340c487e30089005e02c850d03fe008c2e1818902b61f8c00b8c49008b1cb42698291078e023200bc1ff0b86001c01181e7185a1a8c27f801700f62dea001c0cb0046001c00480d1002a07fc00f804500a6170c07f800316f5014e01180cb000e0024068801f002a011407f8068808b016401181ff000e0024022805318ca154c0e5827118ae01fc61f88830af101fe855803f09d60c3a029c1ff00b2008c2e181cb1892131403d84ff00a630b203dc4c503fe170c003800906e20e345e9853b08b61f943f387ad062e1f342048bb318fe0f847f78c2c808b016403d8b7b008a072c624404583fe14343388023098a011425184ff08e230b4288829b2165011601184c518ca07fc1c68bd308b60c440228c6880f707fc2e180699716000e16e80072072072c00186a3044d010e02185c901fe213a021c0ff04b5007e01180070012034402c8677019606d40938119024a007c02180e10a1a01ec4ad8069010101ee0da80e100f6199c0038009004601fc27f80850b8a171c12d8c4718561a2c5548c7e810b13fc2868081804603bc12d8c45184e1bec0c4407f87620f0c1e58e151c2e10e405580ef04b61a2c138882b1c021dc40cb82b30b22099c3bb407b8a1a08da034c153094a228c03d404383fe01a402184a500f73864766822f00f501a628681b50fc6062200fcbd10e5a0e4c26986470c9a194407e806901c208640ff807b003e027415f854706ba18741e382ea80f7386475e83b50b223b92034c4d30a0a120c70c86db1095016602c816d129600742e38bfc8047008c50a8a090b9207fa033c4c5111100ee003803a80c700ac59d406181c2447a02fc07d0415016e003820a80b3) (q (ReplayFast.packedGroup 6 0x1c08186010bfe2ccc8aa881480470c6c011401786361a1400b801d00ba20cc37a91f8805f32ec21f80388007000c047402d80061ae2012d1dd062a0094003802d00fa02940244025871a48ec01280e1003e001c16e83eb00c900961c6923b05d20c5400382dd2072019435180831b7500865558ab307462ada009ca6f06362bc2008c9db01fe2d52004c02f0042002414b85b3040222d492f84dd004222d425d80110026022c07480730381004e0098c210c02307a009c66d004222d425d851900261f2c3e787cd0f8221243f386c30a6a14cc18e81b500e60e246958b110f5e2baa009c519002600943038b6920562faa012cb6520562f9a009c5fd0cda00848f2839f0d7e028a008c9f113ee275c22d805713e900260108613000e009401786bb004200c445a925f0976135c004805f0e0a004c57d866d158a085c07f847315b212dc21987cb05722baa004c0310166008445a84d724be00c4012802f0cde09c401088b5097600243d485250a461f5407f8d2b01a211cc36887bf0e621dcc377812d025e3fe415985590aa6029c1918080801319bc01088b50976002400889f101fe00ca004c021116a12ec004904d0136413433782710866275c1bb85610aaa27d2004c0210db2278407f800880632f340104025805e008445a925f09ba135c4f98c1b17ca001c585904d062e2d8c9308b988043001c7df800700aa0054023807f00824b5c92a400f8db61e0c0e4400985ee219c7674005800e2caa001c003045a003c004811700061ab401f823b004200942a6808d07920ef41e78c8d1a8200046d38da91b6200146e084531b7236b42978036804b0024007803f000608ec11a803d021200941e483bd006100fe0388008807b17740014031822e1ad431e86390c821ab4359863f054a364c16781071a8200046468d631b4e36a412280a703a201d41aa881300a6098401f8dc11b1a02c46938d2104b20c3404b4025a31e0a946a08001191a358c6da80a700ea024c1348dc1060e01b46d840218d6a1ab46c8400f8012073431c81b7068e0d2c08b80030d6a190431f8da3001e323411682351b2600046b181d1006201ac37e9087027a33ec6cf84f7011236e2007c13b07820f4c67d8da9095636d2004c0090cb219741a5804e8013000c11d823d046a32346b18031191a350435a86ad0d66003c02980210011003e6a086b5019606243f18009906233ea001c0250006002411c800f007a08a435a86ad0cb219740228c83009a1f8c021404d801208e411480450006320c012800f007a1ad435686590cba241c010804398fa048464e84e50a96321c32d863d0c7219641db8043192901160128003001208e4007803d046208a432d863d0c7219640228d371a7601340108ced0246355402880a91aa20edc6a580438b76164402181fe80a307445c186fd210e04f41a08d44809b1ad4666818902361f8c6764045804a000c004800f0d6a047c092804503121f8c6644045804a000c004800f0256047c0538239007a08c432c865d0d66197c90e80211a2633c42728b830a521bfc381870b0e92011405d817d009a32b41258d030ae229043cf8d0f248a342a022c0a7037a33a2010c6b50cba197c010403d8d6a1ab432e86b30cbe356c6528085024a345c10380218fc60792007c239007a01646ad8ca5001e14a40189157085a345c0c987e31a61002600180251a8200240c88021191a029c3478c8d1a821ad4356865d0d66197c03c8125035a079402940218cb236f432d863d0c72197411582330002358c0108da90b2216ec0ff8045008e28244f38a190ae212b2022c6b50cb6196432e81ff0e3603846da8379079633ec6d380ff0ae22dda010c6b50d5a196432e83bb077e031c6da40098cb200946de800300420114004822b000202540ff8051013d025600a8dbc808b009401ec659002a00f2010c0030cb200946a08dbd0042323400480a7007a34e4070870302261d2404a8cfa804318f431c822b1796313a004cd410d6a1ab43598c8d00f204940108052800718f431c834b008a027c0018589075636a42dd9269044608ac22784531ac632346d8820d1b59000e1a580250cb201146de8015013e07fc02880010456323435a865b0d5a1964359865f0012000c029818102f204cc65c8d2119f6066c05a86610dfa06cc2cd40518b22163c6d484551b81011635a86390c821ab431f809d035606a40d38045059a36e427b81c30111003e32c865d001d013e0e583290425009603886ad05ea009404f81c506a20cd41ad808c804b1ad404e8025020a215a012c2f51b7a01c432d8659004a40e40ec80e100a207fc6d4858d0c2e3702012c09d1b7a1ad432d86390d5a18fc0508051004a0c1c19086c9009d014635a865b0c7218fc3ca80e5009f13d40288db8804b02746d483d9009e009408a8cfb096636e2027c65b0cbe013c06640a1813a1ad431e86390c7e16241d585bb24d2088c18385a904ae13d40448ca11bbe35ac6f7820d1bd1023617a81170d6a18e4356863f013e0bb40c881c506a206bc27b80891aae05dc65040898cb6196405b407980f233ea042c11f0472329203ccc8d023e350203ac1d119362e0a02ccd6f046236f2023c07502ae016403c8085008e0274044404780ea0214023833900b200a403c8203010e4332023c059008e1b5436580eb0c31) (ReplayFast.packedGroup 5 0x1e9c00180070206184c02f88b50976018406440298c2601f2013c003000e184c03e879d0006007c003925f0032184c02f8103005228b40138a350bfe03a40a58a3c8053000c0038613040201f42ca8003000e184c03e810303be0c648d48ade804f46a400140258296000a011c007003e4692010c58f21c61e6c14e401fa3ba000a00ec0030cea03fc13888b509761b6406886d10e621dcc0968ce10561005e2908511140d004e005802c8007000c00940158a421c9a001c00300f9003e0078f888007184c0038003118e01a40824013800e000a007cf9109d23c02004c4f9001100360b980088017140c00440058d460022001c1e90006002c002848100f9001600182ff0006002c2f685d9008e220c00180250026001c004800d001e2b24013800515de0064334851308b6133c808400f800600940068009000e004c0bf831b154a265c0ac8a6c801b004c00387ea8017004c03d800f002a003400180070ff200940054015802a000a007c003001e00562408028801f011c0148003017a080c0fd80fd0cce000c00a801f0d0e20ac7e9882d0eda02f40f78391000e032448a820b0dd21e9c06592190abe040a001c015002e0c5c0018007003a0084007805f0992179c3d34021808e000c00380c8801f00c4001c00f0046008400b83170636005400184f314c24b5c52f40038db6198c05e81ef040614240e5923907f612ec46384e101962a2c0c491190005003e00b80470056003c18d85ed14a1003e0238021002a008c00b8669017a1a240f7882d0eda0c6c90c8abb01a2003c4d0402b808e018a011c017008e4a9c00a86db0cc6005c0e590ad08b222cc9804021802e004c92780170042008c1ad80130dee4a62014c00700261652011c0170042004c27985388043005c009807d0a71005e0198509000e00ac02380230042005400b881515a61a9428580e30cd200a4007860e8067001c0238021019100c6003807d03e9008e0238013000a0086003802300550076081831b00fa297a00bc5ed1029004e00b801d000e004c010915510a900860038013003a01744168021002e011c55d88090e9e476c1208d9510a9008600b8ab30027005c00e80470026008401b915514bd004e0238017003a038402e88330dea00e40098623006218048339155006500e602380170b122004010401380620c5c0094037862e00c2009c01d05ba005c023801305a2299409b8a5e8027005c00e801300b6455454b4013800e005c00e845b006e0094009915514a500de00380e1008e1fe4064915514be295426485e680670c5c5324031800e011c00b8a3d004704dc0814017803a011c18d80170046))) (q (ReplayFast.packedGroup 4 0x11641e582331cda20dc7978eb3080e2d4a00cd2b701f5003e0018739001e006401a801501f60f447c84019877e0edc78c400f80de2d9c007401180061b64172928924be00240c380230442000430985e50e72001484e800b213e22443228867001a001c00f88b503de03342c083bf07a20f2c3e380ad00223e447bf8f930b220052008c00300021ce40088b67006a00540f08f9d0c420082008c0030e72121c38e801100ee006429786f903e629aa00cce6b1df605d478b4009800600a40044013802e38dc78e8ecf014e1ef2004c0030db200241a8400580061b641a8861300fa0014004c0030bca0b9439c9116800b000c00f80070a1e497c36c83510c2603c403e8201251222d40c581892092487401180bf06c6179417282210e72033487383ad0ea60efc1e88005057606440178001006a005478e8f6101a602ac00740058006143c36c800500261074004400d8006001c00f80270c26497c02f801900562ba40128af901d200349448af10c0e2bd2006c003000e00ac013925f0032184c02f801f15d2009457c80e90a3211cc45b88b509761a541708ac101fe085c033901b03d62b5421e87cb0fa21f3419183250f821f5c39a87e70262024404c87b70e7a118c104800b1fea14d40af8621001a0de4753402b8006052c00180070c26) (q (ReplayFast.packedGroup 2 0x1c01d801d0dd1000600180050db24a242f282e500021c94900801b010d00060018009030e184c2f28739000a1b6484e800b213e497c1728867002200040098017256d000600186d905ca4a2492f80230442000430985e50e7222443228007116a003c00c801500420334141804b0b2215fc1d88f148043) (ReplayFast.packedGroup 0 0xc17b80050a160002002c003179a007c00381f5001a0c5c00081c7001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36195 : (runProg 6 (evenMask 217) (s36195,get4 s36195 0) p36195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h64 h69 h78 h84 h88 h96 h100 h111 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u86 := (R u96 (R u88 (R u84 Z1219 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u107 := (R u43 Z2189 43)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s36195 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3795,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z905 84),(R Z4885 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1925,(R Z5776 u120 120),Z1925,Z1925⟩,⟨Z2827,Z6712,Z2827,Z2827⟩⟩,⟨⟨Z270,(R Z4191 u86 86),Z270,Z270⟩,⟨(R u121 Z1270 121),(R (R Z5274 u86 86) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2117 121),Z5968,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),Z7040,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u43 Z509 43),Z4367,(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R u30 Z1450 30),(R Z5378 u117 117),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 Z2382 126),Z6200,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3353,(R Z7357 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z689 78),(R Z4719 u117 117),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1738 u36 36),(R Z5500 u120 120),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2608,Z6428,Z2608,Z2608⟩,⟨Z3609,(R Z7750 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3833,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z969 u87 87),(R Z4901 u120 120),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1962,(R Z5820 u120 120),Z1962,Z1962⟩,⟨Z2884,Z6789,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4243 u86 86) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1339 u94 94),(R Z5298 u86 86),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2186,(R Z6018 u111 111),Z2186,Z2186⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7157,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z553,Z4419,Z553,Z553⟩,⟨Z1566,Z5402,Z1566,Z1566⟩,⟨(R u43 Z2413 43),(R Z6254 u28 28),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3413,Z7459,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z722 7),(R Z4783 u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u43 Z1779 43),Z5564,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2644,Z6492,Z2644,Z2644⟩,⟨Z3661,(R Z7768 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R Z5211 u86 86),Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R Z5836 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),(R Z6878 u111 111),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4282,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,Z5316,Z1384,Z1384⟩,⟨(R u43 Z2246 43),Z6080,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7228 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z581,(R Z4634 u117 117),Z581,Z581⟩,⟨(R u96 (R u88 Z1637 88) 96),Z5420,(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨Z2498,(R Z6310 u28 28),Z2498,Z2498⟩,⟨Z3449,(R Z7590 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u96 (R u78 Z787 78) 96),(R Z4810 u120 120),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u100 Z1854 100),(R Z5583 u117 117),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2666,(R Z6566 u28 28),Z2666,Z2666⟩,⟨Z3708,(R Z7849 u111 111),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3990,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5232 u86 86) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2052 u36 36),(R Z5858 u117 117),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3018,Z6899,Z3018,Z3018⟩⟩,⟨⟨Z476,Z4309,Z476,Z476⟩,⟨(R u96 Z1427 96),(R Z5336 u117 117),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2287,(R Z6160 u111 111),Z2287,Z2287⟩,⟨Z3319,Z7270,Z3319,Z3319⟩⟩,⟨⟨Z618,(R Z4683 u120 120),Z618,Z618⟩,⟨(R u65 Z1694 65),Z5472,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2525 57),Z6356,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3524,(R (R Z7649 u28 28) u111 111),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z843 65),Z4860,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z5752,Z1871,Z1871⟩,⟨(R u84 Z2707 84),(R Z6644 u111 111),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3803,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,Z4889,Z917,Z917⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5780 u120 120),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2831,(R Z6738 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z304 7),(R Z4211 u86 86),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1277 121),(R Z5286 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2131 u107 107),Z5980,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7050 u111 111),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z525,Z4391,Z525,Z525⟩,⟨(R Z1473 u61 61),Z5390,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6208,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3372,(R Z7401 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4768 u86 86),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1744,(R Z5505 u117 117),Z1744,Z1744⟩,⟨Z2613,Z6444,Z2613,Z2613⟩,⟨Z3620,(R Z7754 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5194 u86 86),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1971,(R Z5824 u117 117),Z1971,Z1971⟩,⟨(R (R (R Z2904 u24 24) u54 54) u64 64),Z6811,(R (R (R Z2904 u24 24) u54 54) u64 64),(R (R (R Z2904 u24 24) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4249 u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1355,(R Z5302 u86 86),Z1355,Z1355⟩,⟨(R u43 Z2196 43),Z6030,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u126 Z3197 126),(R Z7192 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z561,Z4562,Z561,Z561⟩,⟨(R Z1577 u32 32),Z5406,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2454,Z6268,Z2454,Z2454⟩,⟨Z3424,(R Z7491 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z736 71),Z4789,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1794 100),(R Z5569 u120 120),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2652,(R Z6542 u28 28),Z2652,Z2652⟩,⟨Z3670,Z7818,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,(R Z5216 u86 86),Z1044,Z1044⟩,⟨(R u7 Z1997 7),Z5841,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),Z6886,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4290,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1388,Z5321,Z1388,Z1388⟩,⟨Z2254,Z6102,Z2254,Z2254⟩,⟨(R Z3258 u111 111),(R Z7251 u28 28),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z588,Z4650,Z588,Z588⟩,⟨(R u96 (R u88 Z1641 88) 96),Z5426,(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨(R Z2503 u111 111),Z6320,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3472,(R (R Z7594 u28 28) u111 111),Z3472,Z3472⟩⟩,⟨⟨(R u78 Z797 78),Z4818,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u100 Z1858 100),Z5715,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2677,Z6580,Z2677,Z2677⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4011,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u7 Z1148 7),(R Z5260 u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2058,Z5862,Z2058,Z2058⟩,⟨(R u57 Z3022 57),Z6915,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z481,Z4315,Z481,Z481⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5363,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2310,Z6170,Z2310,Z2310⟩,⟨Z3323,Z7276,Z3323,Z3323⟩⟩,⟨⟨Z625,(R Z4694 u117 117),Z625,Z625⟩,⟨(R u65 Z1701 65),(R Z5485 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),Z6380,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3534,Z7687,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z854 65),(R Z4864 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1894,(R Z5764 u117 117),Z1894,Z1894⟩,⟨Z2732,(R Z6662 u111 111),Z2732,Z2732⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3809,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z940 u20 20),Z4893,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1951,(R Z5784 u117 117),Z1951,Z1951⟩,⟨Z2848,(R Z6754 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z312 7),(R Z4227 u86 86),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1288,(R Z5290 u86 86),Z1288,Z1288⟩,⟨(R (R Z2157 u46 46) u58 58),Z5994,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3107,(R Z7097 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R Z543 u107 107),Z4402,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1496 u94 94),(R Z5394 u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u43 Z2402 43),Z6216,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3380,Z7421,Z3380,Z3380⟩⟩,⟨⟨Z705,(R Z4774 u86 86),Z705,Z705⟩,⟨(R u100 Z1752 100),(R Z5539 u120 120),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2623,Z6460,Z2623,Z2623⟩,⟨Z3637,(R (R Z7760 u28 28) u111 111),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z5201 u86 86),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1975,(R Z5828 u117 117),Z1975,Z1975⟩,⟨(R u57 Z2945 57),(R Z6841 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4255,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),(R Z5306 u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u43 Z2204 43),Z6040,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R u126 Z3202 126),Z7200,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4573 u117 117),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u96 Z1582 96),Z5410,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2472,Z6286,Z2472,Z2472⟩,⟨Z3433,(R Z7526 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z748 71),Z4794,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1846 100),(R Z5574 u120 120),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2658,(R Z6550 u28 28),Z2658,Z2658⟩,⟨Z3675,(R Z7824 u111 111),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z88,Z3943,Z88,Z88⟩,⟨(R (R (R (R Z1072 u69 69) u86 86) u87 87) u117 117),(R Z5221 u86 86),(R (R (R (R Z1072 u69 69) u86 86) u87 87) u117 117),(R (R (R (R Z1072 u69 69) u86 86) u87 87) u117 117)⟩,⟨(R u71 Z2016 71),Z5846,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2961 121),(R Z6891 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z456,(R Z4297 u117 117),Z456,Z456⟩,⟨Z1392,Z5325,Z1392,Z1392⟩,⟨(R Z2268 u36 36),Z6120,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u126 Z3291 126),(R Z7255 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z594,(R Z4659 u117 117),Z594,Z594⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5454,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2507,Z6330,Z2507,Z2507⟩,⟨Z3500,Z7614,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z814 1),(R Z4823 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1862 100),Z5736,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R Z2692 u20 20) u36 36),Z6596,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z3724⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4030,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u57 Z1239 57),(R (R Z5264 u86 86) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z5868,Z2083,Z2083⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z6993 u28 28),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u78 Z485 78),Z4338,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u84 Z1435 84),Z5368,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6178,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3328,(R Z7287 u111 111),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z632 78),Z4702,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1712,(R Z5490 u117 117),Z1712,Z1712⟩,⟨Z2576,Z6396,Z2576,Z2576⟩,⟨Z3572,(R (R Z7738 u28 28) u111 111),Z3572,Z3572⟩⟩,⟨⟨Z873,Z4876,Z873,Z873⟩,⟨Z1902,Z5768,Z1902,Z1902⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6680 u111 111),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z945 84),Z4897,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1956,Z5788,Z1956,Z1956⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6760,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4237 u86 86) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5294 u86 86) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2175,Z6008,Z2175,Z2175⟩,⟨Z3119,(R Z7133 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z547,(R Z4410 u120 120),Z547,Z547⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5398,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u43 Z2407 43),Z6232,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3386,(R Z7448 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z714 7),(R Z4779 u86 86),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1756,Z5560,Z1756,Z1756⟩,⟨Z2632,Z6476,Z2632,Z2632⟩,⟨Z3645,(R Z7764 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z5205 u86 86) u120 120),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u7 Z1984 7),(R (R Z5832 u117 117) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),(R Z6846 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4271,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1373,(R (R Z5310 u86 86) u120 120),Z1373,Z1373⟩,⟨(R u43 Z2213 43),(R Z6062 u28 28),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7218,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z576,Z4586,Z576,Z576⟩,⟨(R u96 Z1589 96),(R Z5414 u117 117),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R Z2479 u64 64),Z6296,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3443,Z7566,Z3443,Z3443⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z4798,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u100 Z1850 100),(R Z5578 u120 120),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2662,(R (R Z6558 u28 28) u111 111),Z2662,Z2662⟩,⟨Z3690,(R Z7831 u111 111),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3983 u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u30 Z1081 30),(R Z5228 u86 86),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2030,(R Z5851 u120 120),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6895,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4303 u120 120),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1423,Z5332,Z1423,Z1423⟩,⟨(R u100 Z2283 100),Z6134,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7263,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z598,Z4674,Z598,Z598⟩,⟨(R u1 Z1672 1),Z5467,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2516 57),(R Z6340 u111 111),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3506,(R Z7627 u111 111),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z823 1),Z4852,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1867 100),(R Z5744 u120 120),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u100 Z2700 100),Z6628,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4038 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1250 57),(R Z5269 u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z5872 u120 120),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u121 Z3046 121),(R (R Z6998 u28 28) u111 111),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z496,(R Z4354 u117 117),Z496,Z496⟩,⟨(R u96 Z1439 96),Z5372,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2345 u111 111),Z6188,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3339,Z7292,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4711 u117 117) u120 120),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1730,(R Z5496 u120 120),Z1730,Z1730⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6412 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3579,(R Z7744 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u84 Z892 84),Z4881,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1921 u69 69) u117 117),Z5772,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u126 Z2815 126),Z6694,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z906 84),(R Z4886 u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1928,Z5777,Z1928,Z1928⟩,⟨Z2828,Z6713,Z2828,Z2828⟩⟩,⟨⟨(R Z271 u14 14),(R Z4195 u86 86),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u121 Z1271 121),(R Z5275 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2119 121),Z5970,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3069 u107 107),(R Z7043 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u43 Z512 43),Z4382,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R u30 Z1455 30),(R Z5379 u120 120),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6202,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3355,(R Z7358 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z691 78),(R Z4722 u120 120),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u100 Z1739 100),Z5502,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2610,Z6432,Z2610,Z2610⟩,⟨Z3610,(R (R Z7751 u28 28) u111 111),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3835,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4902 u120 120),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1963,Z5821,Z1963,Z1963⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6790 u111 111),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4245 u86 86),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1340 u94 94),(R (R Z5299 u86 86) u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2187,(R Z6020 u111 111),Z2187,Z2187⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7167 u111 111),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z555,Z4535,Z555,Z555⟩,⟨Z1571,Z5403,Z1571,Z1571⟩,⟨(R u43 Z2418 43),(R Z6256 u28 28),(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3415,(R Z7471 u111 111),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z723 7),Z4784,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u43 Z1782 43),Z5565,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2645,(R Z6534 u28 28),Z2645,Z2645⟩,⟨Z3663,(R Z7791 u111 111),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1027,(R Z5212 u86 86),Z1027,Z1027⟩,⟨(R u7 Z1993 7),Z5837,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2954 121),(R Z6882 u111 111),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4283,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1385,Z5317,Z1385,Z1385⟩,⟨(R u43 Z2248 43),Z6084,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7231,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z584,(R Z4638 u120 120),Z584,Z584⟩,⟨(R u96 Z1638 96),Z5423,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2499,(R Z6312 u28 28),Z2499,Z2499⟩,⟨Z3469,(R Z7591 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u78 Z788 78),Z4811,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u100 Z1855 100),(R Z5584 u120 120),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2667,(R Z6568 u28 28),Z2667,Z2667⟩,⟨Z3710,(R Z7850 u111 111),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,Z3994,Z141,Z141⟩,⟨(R u7 Z1143 7),(R Z5233 u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2053 u36 36),(R Z5859 u117 117),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z3019 57),Z6900,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z477 78),Z4310,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u84 Z1428 84),(R Z5337 u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u100 Z2288 100),Z6162,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3320,Z7273,Z3320,Z3320⟩⟩,⟨⟨(R Z620 u14 14),Z4686,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1695 65),Z5482,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2530,(R Z6362 u28 28),Z2530,Z2530⟩,⟨Z3527,(R Z7650 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z845 65),Z4861,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,Z5761,Z1879,Z1879⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6652,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3805,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z932,(R Z4890 u117 117),Z932,Z932⟩,⟨(R (R Z1948 u46 46) u54 54),Z5781,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2832,Z6744,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z305 7),(R Z4215 u86 86),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1279 121),(R Z5287 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,Z5984,Z2136,Z2136⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7072 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z531,Z4394,Z531,Z531⟩,⟨Z1485,Z5391,Z1485,Z1485⟩,⟨(R u126 Z2391 126),Z6210,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3373,(R Z7413 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4769 u86 86),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1746,(R Z5506 u120 120),Z1746,Z1746⟩,⟨Z2616,Z6448,Z2616,Z2616⟩,⟨Z3632,(R Z7755 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3858,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5197 u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1972,(R Z5825 u120 120),Z1972,Z1972⟩,⟨(R u57 Z2939 57),(R Z6815 u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4250 u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1358,(R (R Z5303 u86 86) u117 117),Z1358,Z1358⟩,⟨(R u43 Z2198 43),Z6032,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u126 Z3198 126),Z7195,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z564,Z4566,Z564,Z564⟩,⟨(R Z1578 u32 32),Z5407,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2459,Z6272,Z2459,Z2459⟩,⟨Z3425,(R Z7502 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z739 71),Z4791,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1797 100),Z5571,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2655,(R Z6544 u28 28),Z2655,Z2655⟩,⟨Z3671,Z7819,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3895,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1046,(R (R Z5218 u86 86) u117 117),Z1046,Z1046⟩,⟨(R u71 Z2007 71),Z5842,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2958 121),Z6887,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z440,Z4291,Z440,Z440⟩,⟨Z1389,Z5322,Z1389,Z1389⟩,⟨Z2255,Z6104,Z2255,Z2255⟩,⟨Z3259,(R Z7252 u28 28),Z3259,Z3259⟩⟩,⟨⟨Z591,Z4654,Z591,Z591⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5427 u117 117),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R Z2504 u111 111),Z6322,(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3475,(R Z7595 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4819,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u100 Z1859 100),Z5716,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6584,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3718⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4018,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u7 Z1149 7),(R Z5261 u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2061 100),(R Z5864 u117 117),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z3029 57),(R Z6936 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z482,Z4326,Z482,Z482⟩,⟨(R u96 Z1432 96),Z5365,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2313,Z6172,Z2313,Z2313⟩,⟨Z3325,Z7279,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z628 78),(R Z4695 u117 117),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u65 Z1703 65),Z5486,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),(R Z6390 u111 111),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3538,(R Z7734 u28 28),Z3538,Z3538⟩⟩,⟨⟨(R u65 Z856 65),(R Z4865 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,(R Z5765 u120 120),Z1897,Z1897⟩,⟨Z2735,(R Z6664 u111 111),Z2735,Z2735⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z941 u20 20),(R Z4894 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1952,(R Z5785 u117 117),Z1952,Z1952⟩,⟨Z2850,Z6755,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z314 7),(R Z4231 u86 86),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u30 Z1293 30),(R Z5291 u86 86),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5996,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3114,Z7100,Z3114,Z3114⟩⟩,⟨⟨(R Z544 u107 107),Z4403,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1497 u94 94),Z5395,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2404,Z6218,Z2404,Z2404⟩,⟨Z3382,(R Z7424 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),(R Z4776 u86 86),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1753 100),Z5544,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2625,Z6464,Z2625,Z2625⟩,⟨Z3641,(R Z7761 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z5202 u86 86),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z1976,(R Z5829 u120 120),Z1976,Z1976⟩,⟨(R u57 Z2946 57),(R Z6843 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4258,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1365 u28 28),(R (R (R Z5307 u86 86) u117 117) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u43 Z2207 43),Z6044,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u126 Z3204 126),(R Z7205 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z573,(R Z4575 u117 117),Z573,Z573⟩,⟨(R u96 Z1583 96),Z5411,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6288,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3437,(R Z7527 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R Z754 u111 111),(R Z4795 u117 117),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u100 Z1847 100),Z5575,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2659,(R Z6552 u28 28),Z2659,Z2659⟩,⟨Z3677,(R Z7827 u111 111),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3947,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R (R Z1073 u69 69) u86 86) u87 87) u117 117),(R Z5224 u86 86),(R (R (R (R Z1073 u69 69) u86 86) u87 87) u117 117),(R (R (R (R Z1073 u69 69) u86 86) u87 87) u117 117)⟩,⟨(R u71 Z2019 71),(R Z5848 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z6892,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z460,(R Z4298 u117 117),Z460,Z460⟩,⟨Z1393,Z5326,Z1393,Z1393⟩,⟨(R u100 Z2279 100),Z6124,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 Z3293 126),(R Z7256 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z595,(R Z4662 u120 120),Z595,Z595⟩,⟨Z1659,Z5457,Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z6332,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,(R Z7615 u111 111),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z817 1),Z4825,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1864 100),Z5738,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2694,Z6600,Z2694,Z2694⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4031,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1242 57),(R (R Z5265 u86 86) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R (R Z5869 u117 117) u120 120),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u57 Z3033 57),(R Z6995 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z486,Z4342,Z486,Z486⟩,⟨Z1436,(R Z5369 u117 117),Z1436,Z1436⟩,⟨(R (R Z2320 u46 46) u61 61),Z6180,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3333,Z7289,Z3333,Z3333⟩⟩,⟨⟨(R u78 Z635 78),Z4703,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1717,(R Z5491 u120 120),Z1717,Z1717⟩,⟨(R (R Z2581 u54 54) u58 58),Z6400,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3574,(R Z7739 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z882,Z4877,Z882,Z882⟩,⟨Z1908,Z5769,Z1908,Z1908⟩,⟨(R (R Z2743 u54 54) u61 61),Z6684,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z947 84),(R (R Z4898 u117 117) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1957,Z5817,Z1957,Z1957⟩,⟨(R (R (R Z2875 u87 87) u117 117) u120 120),(R Z6761 u111 111),(R (R (R Z2875 u87 87) u117 117) u120 120),(R (R (R Z2875 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4238 u86 86) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1322,(R (R Z5295 u86 86) u120 120),Z1322,Z1322⟩,⟨Z2177,Z6012,Z2177,Z2177⟩,⟨Z3120,(R (R Z7134 u28 28) u111 111),Z3120,Z3120⟩⟩,⟨⟨Z548,Z4414,Z548,Z548⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5399 u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u43 Z2408 43),Z6236,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3388,(R Z7449 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4780 u86 86) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,Z5561,Z1758,Z1758⟩,⟨Z2634,Z6480,Z2634,Z2634⟩,⟨Z3647,(R Z7765 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5206 u86 86),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u7 Z1986 7),(R Z5833 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2950 121),(R Z6847 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4274,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,(R (R Z5311 u86 86) u120 120),Z1375,Z1375⟩,⟨Z2242,Z6068,Z2242,Z2242⟩,⟨Z3211,Z7220,Z3211,Z3211⟩⟩,⟨⟨Z577,Z4622,Z577,Z577⟩,⟨Z1592,(R Z5415 u120 120),Z1592,Z1592⟩,⟨(R (R Z2480 u46 46) u64 64),Z6298,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3445,(R Z7568 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z780 u14 14),Z4803,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u100 Z1851 100),Z5580,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2663,(R (R Z6560 u28 28) u111 111),Z2663,Z2663⟩,⟨Z3691,Z7833,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3985,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R Z5229 u86 86),Z1082,Z1082⟩,⟨Z2044,Z5852,Z2044,Z2044⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6896,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z469,Z4305,Z469,Z469⟩,⟨Z1424,Z5333,Z1424,Z1424⟩,⟨Z2284,Z6136,Z2284,Z2284⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7264,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z599,Z4675,Z599,Z599⟩,⟨(R u1 Z1675 1),(R Z5469 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2518 57),Z6342,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3517,(R Z7630 u111 111),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z825 1),Z4854,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1868 100),Z5745,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u84 Z2701 84),Z6632,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3738⟩⟩,⟨⟨⟨Z247,Z4042,Z247,Z247⟩,⟨(R u57 Z1251 57),(R Z5270 u86 86),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 (R u43 Z2099 43) 57),Z5958,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u121 Z3048 121),(R Z6999 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u43 Z497 43),(R Z4358 u120 120),(R u43 Z497 43),(R u43 Z497 43)⟩,⟨(R u84 Z1440 84),Z5374,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2346,(R Z6194 u28 28),Z2346,Z2346⟩,⟨Z3341,(R Z7297 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z680 78),(R Z4714 u117 117),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1732,Z5497,Z1732,Z1732⟩,⟨Z2593,Z6416,Z2593,Z2593⟩,⟨Z3591,(R (R Z7745 u28 28) u111 111),Z3591,Z3591⟩⟩,⟨⟨(R u84 Z894 84),Z4882,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5773,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R (R Z2821 u86 86) u117 117) u120 120),Z6700,(R (R (R Z2821 u86 86) u117 117) u120 120),(R (R (R Z2821 u86 86) u117 117) u120 120)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3800,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z910,Z4887,Z910,Z910⟩,⟨Z1931,Z5778,Z1931,Z1931⟩,⟨Z2829,Z6731,Z2829,Z2829⟩⟩,⟨⟨(R u78 Z291 78),(R Z4199 u86 86),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u121 Z1274 121),(R Z5276 u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2126 121),Z5972,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,Z7046,Z3071,Z3071⟩⟩,⟨⟨Z514,Z4383,Z514,Z514⟩,⟨Z1461,Z5380,Z1461,Z1461⟩,⟨(R u126 Z2386 126),Z6204,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3357,(R (R Z7359 u28 28) u111 111),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z693 78),(R Z4726 u120 120),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u100 Z1740 100),(R (R Z5503 u117 117) u120 120),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2611,Z6436,Z2611,Z2611⟩,⟨Z3611,(R Z7752 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z998 84),Z4903,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1966,Z5822,Z1966,Z1966⟩,⟨(R (R (R Z2900 u24 24) u54 54) u64 64),(R Z6796 u28 28),(R (R (R Z2900 u24 24) u54 54) u64 64),(R (R (R Z2900 u24 24) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4246 u86 86),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,(R (R Z5300 u86 86) u120 120),Z1341,Z1341⟩,⟨Z2188,Z6022,Z2188,Z2188⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7178 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z557,Z4546,Z557,Z557⟩,⟨Z1572,(R Z5404 u117 117),Z1572,Z1572⟩,⟨(R u43 Z2420 43),Z6260,(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3417,Z7473,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z725 7),Z4785,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1788 u36 36),Z5566,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2648,(R Z6536 u28 28),Z2648,Z2648⟩,⟨Z3665,(R Z7809 u111 111),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,(R Z5214 u86 86),Z1032,Z1032⟩,⟨(R u7 Z1995 7),Z5838,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),Z6884,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4286,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1386,Z5319,Z1386,Z1386⟩,⟨(R u43 Z2249 43),(R Z6092 u111 111),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7249 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z585,Z4642,Z585,Z585⟩,⟨(R u96 Z1639 96),Z5424,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R Z2501 u111 111),Z6314,(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3470,(R Z7592 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u96 Z790 96),Z4812,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u100 Z1856 100),(R Z5585 u120 120),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2668,Z6572,Z2668,Z2668⟩,⟨Z3712,(R Z7852 u111 111),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3995,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1145 7),(R Z5234 u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2055 u36 36),(R Z5860 u120 120),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z3020 57),(R Z6907 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4311,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u84 Z1429 84),Z5338,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2291 u107 107),Z6164,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3321,Z7274,Z3321,Z3321⟩⟩,⟨⟨(R Z621 u14 14),Z4690,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1698 65),Z5483,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),Z6368,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3528,Z7672,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z847 65),Z4862,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1888,Z5762,Z1888,Z1888⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6656,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3806,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,(R Z4891 u120 120),Z935,Z935⟩,⟨(R (R Z1949 u46 46) u54 54),Z5782,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2836,(R Z6745 u111 111),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z306 7),(R Z4223 u86 86),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1280 121),(R (R Z5288 u86 86) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2145,(R Z5990 u28 28),Z2145,Z2145⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7078,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z540,Z4398,Z540,Z540⟩,⟨Z1487,Z5392,Z1487,Z1487⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6212,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3375,Z7416,Z3375,Z3375⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4770 u86 86),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u100 Z1749 100),(R Z5507 u120 120),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2619,(R Z6454 u28 28),Z2619,Z2619⟩,⟨Z3633,(R (R Z7756 u28 28) u111 111),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5198 u86 86),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1973,Z5826,Z1973,Z1973⟩,⟨(R u57 Z2940 57),Z6817,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z387,(R Z4251 u86 86),Z387,Z387⟩,⟨(R Z1362 u28 28),(R (R Z5304 u86 86) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u43 Z2200 43),Z6034,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R u126 Z3200 126),Z7198,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z569 u28 28),Z4570,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1579,(R Z5408 u117 117),Z1579,Z1579⟩,⟨Z2461,Z6276,Z2461,Z2461⟩,⟨Z3427,(R Z7522 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z742 71),Z4792,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1817 u107 107),Z5572,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2656,(R Z6546 u28 28),Z2656,Z2656⟩,⟨Z3672,(R Z7820 u111 111),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3911,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1049,(R (R Z5219 u86 86) u120 120),Z1049,Z1049⟩,⟨(R u71 Z2010 71),(R Z5844 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2959 121),Z6888,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z444,Z4294,Z444,Z444⟩,⟨Z1390,(R Z5323 u117 117),Z1390,Z1390⟩,⟨Z2258,Z6110,Z2258,Z2258⟩,⟨(R Z3260 u111 111),(R Z7253 u28 28),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z592,Z4655,Z592,Z592⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5428 u120 120),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R Z2505 u111 111),Z6324,(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3491,(R Z7596 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u96 Z803 96),Z4820,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1860 100),Z5730,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6588,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4022,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1151 u24 24),(R Z5262 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u100 Z2067 100),(R Z5866 u120 120),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z6949 u28 28),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u78 Z483 78),Z4330,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u96 Z1433 96),Z5366,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6174,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3326,(R Z7284 u111 111),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z629 78),(R Z4698 u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u65 Z1704 65),Z5487,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),(R Z6392 u111 111),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3564,(R Z7736 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z859,Z4866,Z859,Z859⟩,⟨Z1898,Z5766,Z1898,Z1898⟩,⟨Z2738,Z6672,Z2738,Z2738⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z942 u20 20),(R Z4895 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1953,(R Z5786 u120 120),Z1953,Z1953⟩,⟨Z2868,Z6757,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z316 7),(R Z4234 u86 86),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u30 Z1294 30),(R Z5292 u86 86),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6002,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3117,(R Z7104 u111 111),Z3117,Z3117⟩⟩,⟨⟨(R Z545 u107 107),(R Z4406 u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1498 u94 94),Z5396,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2405,(R Z6224 u111 111),Z2405,Z2405⟩,⟨Z3384,(R Z7446 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),(R Z4777 u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1754 100),(R Z5548 u120 120),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2626,Z6468,Z2626,Z2626⟩,⟨Z3642,(R Z7762 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z5203 u86 86),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z1977,Z5830,Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R Z6844 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4259,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1366 u28 28),(R (R Z5308 u86 86) u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u43 Z2210 43),Z6052,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u126 Z3205 126),Z7208,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z574,(R Z4578 u120 120),Z574,Z574⟩,⟨(R u96 Z1585 96),(R (R Z5412 u117 117) u120 120),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6292,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3439,(R (R Z7528 u28 28) u111 111),Z3439,Z3439⟩⟩,⟨⟨Z758,(R Z4796 u120 120),Z758,Z758⟩,⟨(R u100 Z1848 100),Z5576,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2660,(R Z6554 u28 28),Z2660,Z2660⟩,⟨Z3679,Z7829,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3967,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1074 u69 69) u86 86) u117 117),(R Z5225 u86 86),(R (R (R Z1074 u69 69) u86 86) u117 117),(R (R (R Z1074 u69 69) u86 86) u117 117)⟩,⟨(R u71 Z2022 71),(R Z5849 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),Z6893,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4299 u117 117),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u96 Z1421 96),Z5329,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2281,(R Z6130 u28 28),Z2281,Z2281⟩,⟨(R u126 (R u96 Z3294 96) 126),Z7258,(R u126 (R u96 Z3294 96) 126),(R u126 (R u96 Z3294 96) 126)⟩⟩,⟨⟨Z596,Z4666,Z596,Z596⟩,⟨(R u1 Z1663 1),Z5459,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),Z6334,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3503,Z7619,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z819 1),Z4849,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u100 Z1865 100),(R Z5740 u120 120),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u100 Z2695 100),Z6604,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4034 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1244 57),(R Z5266 u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2089 57),(R (R Z5870 u117 117) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z6996 u28 28),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨Z490,Z4346,Z490,Z490⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z5370 u120 120),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R Z2342 u111 111),Z6182,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3335,(R Z7290 u111 111),Z3335,Z3335⟩⟩,⟨⟨Z641,Z4706,Z641,Z641⟩,⟨Z1720,Z5493,Z1720,Z1720⟩,⟨(R (R Z2582 u54 54) u58 58),Z6404,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3575,(R Z7742 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z884,(R Z4879 u117 117),Z884,Z884⟩,⟨(R Z1919 u69 69),(R Z5770 u117 117),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6688,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z952 84),(R Z4899 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1960,Z5818,Z1960,Z1960⟩,⟨(R (R Z2876 u87 87) u120 120),Z6762,(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4239 u86 86) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1336 u94 94),(R Z5296 u86 86),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2183,Z6014,Z2183,Z2183⟩,⟨Z3121,(R Z7135 u28 28),Z3121,Z3121⟩⟩,⟨⟨Z550,Z4415,Z550,Z550⟩,⟨Z1553,(R Z5400 u120 120),Z1553,Z1553⟩,⟨Z2411,Z6244,Z2411,Z2411⟩,⟨Z3390,(R (R Z7450 u28 28) u111 111),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4781 u86 86) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1763,(R Z5562 u117 117),Z1763,Z1763⟩,⟨Z2635,(R Z6484 u111 111),Z2635,Z2635⟩,⟨Z3649,(R (R Z7766 u28 28) u111 111),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5207 u86 86),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u7 Z1987 7),(R Z5834 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),(R Z6866 u111 111),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4275,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1378,(R Z5312 u86 86),Z1378,Z1378⟩,⟨(R u43 Z2243 43),Z6072,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3231,Z7223,Z3231,Z3231⟩⟩,⟨⟨Z578,Z4630,Z578,Z578⟩,⟨Z1598,(R Z5416 u120 120),Z1598,Z1598⟩,⟨Z2491,Z6300,Z2491,Z2491⟩,⟨Z3446,(R Z7588 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z4807,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u100 Z1852 100),(R (R Z5581 u117 117) u120 120),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2664,(R Z6562 u28 28),Z2664,Z2664⟩,⟨Z3696,(R Z7834 u111 111),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3986,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u30 Z1084 30),(R Z5230 u86 86),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2045,Z5855,Z2045,Z2045⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6897,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z472 78),Z4306,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5334,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u100 Z2285 100),Z6144,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3317,Z7265,Z3317,Z3317⟩⟩,⟨⟨Z612,(R Z4679 u117 117),Z612,Z612⟩,⟨(R u65 Z1689 65),(R Z5470 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2521 57),Z6348,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3519,(R Z7631 u111 111),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z827 1),(R Z4856 u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1869 100),(R Z5748 u117 117),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6636,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,Z3739⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4046,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u121 Z1265 121),(R Z5271 u86 86),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2100 57),Z5962,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3055 121),Z7023,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z499,Z4362,Z499,Z499⟩,⟨Z1447,Z5375,Z1447,Z1447⟩,⟨(R u126 Z2377 126),(R Z6196 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3351,(R Z7310 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z683 78),(R Z4715 u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1734 u36 36),Z5498,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2605,Z6420,Z2605,Z2605⟩,⟨Z3596,(R Z7746 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z899,Z4883,Z899,Z899⟩,⟨(R (R Z1923 u69 69) u117 117),Z5774,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2825,(R Z6704 u111 111),Z2825,Z2825⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3801,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z915 u86 86),Z4888,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1937,(R Z5779 u117 117),Z1937,Z1937⟩,⟨Z2830,Z6733,Z2830,Z2830⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),(R Z4209 u86 86),(R (R (R Z296 u69 69) u72 72) u86 86),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨(R u121 Z1276 121),(R Z5285 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),Z5978,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7049,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z522,Z4390,Z522,Z522⟩,⟨Z1464,Z5381,Z1464,Z1464⟩,⟨(R u126 Z2388 126),Z6206,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3359,Z7384,Z3359,Z3359⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4730,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u100 Z1741 100),(R Z5504 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2612,(R Z6440 u111 111),Z2612,Z2612⟩,⟨Z3613,(R Z7753 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3840,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z999 84),(R Z5193 u86 86),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1969,Z5823,Z1969,Z1969⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),(R Z6808 u28 28),(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4247 u86 86),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1352,(R Z5301 u86 86),Z1352,Z1352⟩,⟨(R u43 Z2194 43),Z6028,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u126 Z3195 126),Z7186,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z559,Z4558,Z559,Z559⟩,⟨(R Z1574 u32 32),(R Z5405 u120 120),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2425,Z6264,Z2425,Z2425⟩,⟨Z3422,(R Z7483 u111 111),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z733 71),Z4788,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1792 100),(R Z5568 u117 117),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2651,(R Z6538 u28 28),Z2651,Z2651⟩,⟨Z3666,(R Z7812 u111 111),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1038,(R Z5215 u86 86),Z1038,Z1038⟩,⟨(R u7 Z1996 7),(R Z5840 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),Z6885,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4287,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1387,Z5320,Z1387,Z1387⟩,⟨(R u43 Z2252 43),Z6100,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3255,(R Z7250 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z587,Z4646,Z587,Z587⟩,⟨(R u96 (R u88 Z1640 88) 96),Z5425,(R u96 (R u88 Z1640 88) 96),(R u96 (R u88 Z1640 88) 96)⟩,⟨(R Z2502 u111 111),Z6316,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3471,(R Z7593 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4816,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u100 Z1857 100),Z5709,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2671,Z6576,Z2671,Z2671⟩,Z3713⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4010,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1146 7),(R Z5258 u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2057 100),(R Z5861 u120 120),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6910,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u78 Z479 78),Z4314,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1430,Z5339,Z1430,Z1430⟩,⟨Z2295,Z6168,Z2295,Z2295⟩,⟨Z3322,(R Z7275 u111 111),Z3322,Z3322⟩⟩,⟨⟨(R Z623 u14 14),Z4691,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u65 Z1700 65),(R Z5484 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),Z6376,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3533,Z7674,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z849 65),Z4863,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,Z5763,Z1893,Z1893⟩,⟨Z2731,Z6660,Z2731,Z2731⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3808,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z938 u20 20),Z4892,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5783 u117 117) u120 120),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2842,Z6749,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z309 7),(R Z4226 u86 86),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1282,(R (R Z5289 u86 86) u120 120),Z1282,Z1282⟩,⟨Z2151,(R Z5992 u28 28),Z2151,Z2151⟩,⟨Z3105,(R Z7079 u111 111),Z3105,Z3105⟩⟩,⟨⟨(R Z541 u107 107),Z4399,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1495 u94 94),(R Z5393 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6214,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3376,(R Z7420 u111 111),Z3376,Z3376⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4773 u86 86),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u100 Z1750 100),Z5535,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2620,(R Z6456 u28 28),Z2620,Z2620⟩,⟨Z3635,(R Z7759 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1004 84),(R Z5200 u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1974,Z5827,Z1974,Z1974⟩,⟨(R u57 Z2941 57),(R Z6840 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4254,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),(R Z5305 u86 86),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u43 Z2202 43),Z6036,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨(R u126 Z3201 126),(R Z7199 u111 111),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z570 u28 28),Z4571,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u96 Z1580 96),(R Z5409 u120 120),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2463,(R Z6284 u111 111),Z2463,Z2463⟩,⟨Z3428,(R Z7523 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z745 71),Z4793,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1845 100),(R Z5573 u117 117),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2657,(R Z6548 u28 28),Z2657,Z2657⟩,⟨Z3674,Z7822,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3919,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1070 u69 69) u86 86) u87 87),(R Z5220 u86 86),(R (R (R Z1070 u69 69) u86 86) u87 87),(R (R (R Z1070 u69 69) u86 86) u87 87)⟩,⟨(R u71 Z2013 71),Z5845,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2960 121),Z6889,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z450,Z4295,Z450,Z450⟩,⟨Z1391,(R Z5324 u120 120),Z1391,Z1391⟩,⟨Z2261,Z6112,Z2261,Z2261⟩,⟨(R Z3261 u111 111),(R (R Z7254 u28 28) u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z593,(R Z4658 u117 117),Z593,Z593⟩,⟨(R u96 (R u88 Z1652 88) 96),Z5430,(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨Z2506,Z6328,Z2506,Z2506⟩,⟨Z3498,(R Z7609 u111 111),Z3498,Z3498⟩⟩,⟨⟨Z811,(R Z4822 u117 117),Z811,Z811⟩,⟨(R u100 Z1861 100),Z5731,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6592 u111 111),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3722⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4026,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1235,(R Z5263 u86 86),Z1235,Z1235⟩,⟨(R (R Z2080 u72 72) u120 120),(R Z5867 u120 120),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u57 Z3031 57),(R Z6961 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u78 Z484 78),Z4331,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u84 Z1434 84),Z5367,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6176,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3327,Z7285,Z3327,Z3327⟩⟩,⟨⟨(R u78 Z631 78),(R Z4699 u120 120),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1706,Z5488,Z1706,Z1706⟩,⟨Z2560,Z6394,Z2560,Z2560⟩,⟨Z3568,(R Z7737 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z864,Z4867,Z864,Z864⟩,⟨Z1899,Z5767,Z1899,Z1899⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6678 u111 111),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,Z4896,Z943,Z943⟩,⟨Z1954,(R Z5787 u120 120),Z1954,Z1954⟩,⟨(R (R (R Z2873 u87 87) u117 117) u120 120),Z6759,(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R (R Z2873 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4235 u86 86),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u30 Z1305 30),(R Z5293 u86 86),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2166,Z6004,Z2166,Z2166⟩,⟨Z3118,(R Z7132 u28 28),Z3118,Z3118⟩⟩,⟨⟨Z546,(R Z4407 u117 117),Z546,Z546⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5397,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u43 Z2406 43),Z6226,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3385,(R Z7447 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z713 7),(R Z4778 u86 86),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1755,Z5559,Z1755,Z1755⟩,⟨Z2629,Z6472,Z2629,Z2629⟩,⟨Z3644,(R (R Z7763 u28 28) u111 111),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1012 84),(R (R Z5204 u86 86) u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1981 7),Z5831,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6845 u28 28) u111 111),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z402 1),Z4269,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1372,(R (R Z5309 u86 86) u117 117),Z1372,Z1372⟩,⟨(R u43 Z2212 43),Z6056,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z3207 126),(R Z7217 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z575,Z4582,Z575,Z575⟩,⟨(R u96 Z1586 96),(R Z5413 u117 117),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6294,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3441,(R Z7529 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z776,Z4797,Z776,Z776⟩,⟨(R u100 Z1849 100),(R Z5577 u117 117),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2661,(R Z6556 u28 28),Z2661,Z2661⟩,⟨Z3689,(R Z7830 u111 111),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3982 u86 86),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5227 u86 86),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R Z2024 u111 111),(R Z5850 u120 120),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2964 121),Z6894,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4302 u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u84 Z1422 84),Z5330,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u100 Z2282 100),(R Z6132 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 Z3302 126),Z7261,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z597,Z4670,Z597,Z597⟩,⟨(R u1 Z1666 1),Z5462,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2515 57),(R Z6338 u111 111),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3505,(R Z7624 u111 111),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z821 1),Z4851,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u100 Z1866 100),Z5741,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u84 Z2696 84),(R Z6620 u111 111),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4035 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5267 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z5871 u117 117),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u121 Z3045 121),(R Z6997 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z493,Z4350,Z493,Z493⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5371,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R Z2344 u111 111),Z6184,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3337,(R Z7291 u111 111),Z3337,Z3337⟩⟩,⟨⟨(R Z651 u69 69),Z4707,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1729,Z5494,Z1729,Z1729⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6410 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3578,(R Z7743 u28 28),Z3578,Z3578⟩⟩,⟨⟨(R Z888 u20 20),(R Z4880 u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5771 u120 120),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R Z2745 u61 61),(R Z6692 u111 111),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z958,(R Z4900 u117 117),Z958,Z958⟩,⟨Z1961,(R Z5819 u117 117),Z1961,Z1961⟩,⟨(R (R Z2877 u87 87) u117 117),(R Z6783 u28 28),(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87),(R (R Z4242 u86 86) u120 120),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87)⟩,⟨(R Z1337 u94 94),(R Z5297 u86 86),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2185,Z6016,Z2185,Z2185⟩,⟨Z3123,(R Z7155 u111 111),Z3123,Z3123⟩⟩,⟨⟨Z551,Z4418,Z551,Z551⟩,⟨Z1564,Z5401,Z1564,Z1564⟩,⟨(R u43 Z2412 43),Z6248,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3412,(R Z7451 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z720 7),(R Z4782 u86 86),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,(R Z5563 u120 120),Z1765,Z1765⟩,⟨Z2640,Z6488,Z2640,Z2640⟩,⟨Z3651,(R (R Z7767 u28 28) u111 111),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1020 84),(R Z5208 u86 86),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1990 7),(R Z5835 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),Z6868,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4281,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1379,Z5313,Z1379,Z1379⟩,⟨(R u43 Z2245 43),Z6076,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7224 u111 111),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z579,Z4631,Z579,Z579⟩,⟨(R Z1605 u87 87),Z5417,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2497,Z6304,Z2497,Z2497⟩,⟨Z3447,(R Z7589 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z783 u32 32),Z4808,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1853 100),(R Z5582 u117 117),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2665,(R Z6564 u28 28),Z2665,Z2665⟩,⟨Z3707,(R Z7847 u111 111),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3987,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1099 u24 24) u54 54),(R (R Z5231 u86 86) u117 117),(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨Z2050,(R (R Z5857 u117 117) u120 120),Z2050,Z2050⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6898 u111 111),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u78 Z473 78),Z4307,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u96 Z1426 96),Z5335,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u100 Z2286 100),Z6148,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3318,(R Z7269 u111 111),Z3318,Z3318⟩⟩,⟨⟨Z615,(R Z4682 u120 120),Z615,Z615⟩,⟨(R u65 Z1692 65),Z5471,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2524 57),Z6350,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3522,(R Z7648 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z840 65),Z4857,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1870 100),(R Z5750 u120 120),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u100 Z2706 100),(R Z6642 u111 111),(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3754⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z4190 u86 86),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u121 Z1268 121),(R (R Z5273 u86 86) u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2115 121),Z5964,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3057 121),Z7038,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u43 Z503 43),Z4366,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R u30 Z1449 30),Z5376,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u126 Z2380 126),Z6198,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3352,(R Z7322 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z685 78),(R Z4718 u117 117),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1735 u36 36),(R Z5499 u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2607,Z6424,Z2607,Z2607⟩,⟨Z3608,(R Z7749 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u84 Z904 84),Z4884,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1924,(R Z5775 u117 117),Z1924,Z1924⟩,⟨Z2826,(R Z6708 u111 111),Z2826,Z2826⟩,Z3793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36195 ok36195)
